/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.SourceFiring
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.SourcePath
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyCachePop
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.QueryEffects

/-!
# Source invariant for the inherited rate-only cache

Each pending tail retains a live memo lookup, the complete source key, its actual recorded
firing occurrence, and the materialized answer path. The invariant is proof-only and does
not require the trace to be good. Goodness is needed later to reconstruct the source key.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.Backtrack DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.Hyb0Hyb1

variable {StmtIn U Salt : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ} [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- The exact memo key supplied by a successful source scan. -/
def sourceMemoEntry
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (response : Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx)) :
    D2SAlgoMemoEntry StmtIn U δ Salt pSpec :=
  ⟨out.roundIdx, out.stmt, SaltCodec.encode out.salt, out.encodedProverMessages, response⟩

/-- A tail is tied to an actual successful source query and its answer path. -/
def CertifiedSourceTail
    (T_H T_P : Type) [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec)
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (state : CanonicalSpongeState U) (tail : RateOnlyTail (U := U)) : Prop :=
  ∃ out response start, source = sourceMemoEntry out response ∧
    RecordedSourceFiring T_H T_P out trace start ∧
    RateOnlyTailAtSource source trace start state tail

/-- A source answer whose full rate-block path has been materialized. This certificate
survives deletion of its terminal cache entry and can be retained by a history invariant. -/
def CompletedSourceResponse
    (T_H T_P : Type) [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec)
    (trace : QueryLog (duplexSpongeOracle StmtIn U)) : Prop :=
  ∃ out response start finish, source = sourceMemoEntry out response ∧
    RecordedSourceFiring T_H T_P out trace start ∧
    ∃ blocks : Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) source.roundIdx),
      blocks ∈ support (rateOnlyD2SVerifierMessageRateBlocks (U := U)
        (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec) source.response) ∧
      RateOnlySourcePath trace start blocks.toList finish

/-- Completed answer certificates are stable under subsequent trace extensions. -/
theorem CompletedSourceResponse.append
    {source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    (h : CompletedSourceResponse T_H T_P source trace)
    (later : QueryLog (duplexSpongeOracle StmtIn U)) :
    CompletedSourceResponse T_H T_P source (trace ++ later) := by
  obtain ⟨out, response, start, finish, he, hf, blocks, hb, hp⟩ := h
  exact ⟨out, response, start, finish, he, hf.append later, blocks, hb,
    hp.mono (List.subset_append_left _ _)⟩

/-- The terminal cache pop produces a persistent completed-answer certificate. -/
theorem CertifiedSourceTail.complete
    {source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {state : CanonicalSpongeState U} {tail : RateOnlyTail (U := U)}
    (h : CertifiedSourceTail T_H T_P source trace state tail)
    (hfinal : tail.advance? = none)
    (rest : List (RateOnlyCacheEntry (U := U))) (capacity : Vector U (SpongeSize.C U)) :
    CompletedSourceResponse T_H T_P source
      (trace ++ [⟨dsPermQuery state,
        (materializePoppedRateOnlyTail state tail rest capacity).1⟩]) := by
  obtain ⟨out, response, start, he, hf, hp⟩ := h
  obtain ⟨blocks, hb, hpath⟩ := hp.complete hfinal rest capacity
  exact ⟨out, response, start, _, he, hf.append _, blocks, hb, hpath⟩

/-- After the initial source answer, its answer is either complete or represented by
a certified live tail. In particular, one-block answers need no cache entry. -/
theorem sourceResponse_after_firstBlock
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (old : TraceNabla T_H T_P StmtIn U) (hsub : old.IsSubsetOfQueryLog trace)
    (hc : ForwardFirstCover trace old)
    (start answer : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (response : Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx))
    (hbt : backTrackFwd (δ := δ) (pSpec := pSpec) trace old hsub start
      (trace.length + 1) = .some out)
    (blocks : Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) out.roundIdx))
    (hb : blocks ∈ support (rateOnlyD2SVerifierMessageRateBlocks (U := U)
      (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec) response))
    (remaining : List (Vector U (SpongeSize.R U)))
    (he : blocks.toList = answer.rateSegment :: remaining) :
    CompletedSourceResponse T_H T_P (sourceMemoEntry (Salt := Salt) out response)
      (trace ++ [⟨dsPermQuery start, answer⟩]) ∨
    ∃ tail, RateOnlyTail.ofBlocks? remaining = some tail ∧
      CertifiedSourceTail T_H T_P (sourceMemoEntry (Salt := Salt) out response)
        (trace ++ [⟨dsPermQuery start, answer⟩]) answer tail := by
  have hf := RecordedSourceFiring.of_query trace old hsub hc start answer out hbt
  cases remaining with
  | nil =>
    refine Or.inl ⟨out, response, start, answer, rfl, hf, blocks, hb, ?_⟩
    change RateOnlySourcePath (trace ++ [⟨dsPermQuery start, answer⟩])
      start blocks.toList answer
    rw [he]
    exact (RateOnlySourcePath.nil (trace := trace) (start := start)).append_edge answer
  | cons rate rest =>
    refine Or.inr ⟨⟨rate, rest⟩, rfl, out, response, start, rfl, hf, ?_⟩
    exact RateOnlyTailAtSource.create (sourceMemoEntry (Salt := Salt) out response)
      trace start answer ⟨rate, rest⟩ blocks hb he

/-- Complete source provenance for every pending cache record. -/
def CacheSourceInvariant
    (T_H T_P : Type) [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (cache : List (RateOnlyCacheEntry (U := U))) : Prop :=
  ∀ entry ∈ cache, ∃ source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec,
    lookupD2SAlgoMemo memo source.roundIdx source.stmt source.salt source.encodedProverMessages =
      some source.response ∧ CertifiedSourceTail T_H T_P source trace entry.stateIn entry.tail

/-- Unrelated trace extensions preserve a source certificate. -/
theorem CertifiedSourceTail.append
    {source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {state : CanonicalSpongeState U} {tail : RateOnlyTail (U := U)}
    (h : CertifiedSourceTail T_H T_P source trace state tail)
    (later : QueryLog (duplexSpongeOracle StmtIn U)) :
    CertifiedSourceTail T_H T_P source (trace ++ later) state tail := by
  obtain ⟨out, response, start, he, hf, hp⟩ := h
  exact ⟨out, response, start, he, hf.append later, hp.mono (List.subset_append_left _ _)⟩

/-- Realizing the next block advances the source path but retains the original firing key. -/
theorem CertifiedSourceTail.materialize
    {source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {state : CanonicalSpongeState U} {tail next : RateOnlyTail (U := U)}
    (h : CertifiedSourceTail T_H T_P source trace state tail)
    (hnext : tail.advance? = some next)
    (rest : List (RateOnlyCacheEntry (U := U))) (capacity : Vector U (SpongeSize.C U)) :
    let out := (materializePoppedRateOnlyTail state tail rest capacity).1
    CertifiedSourceTail T_H T_P source (trace ++ [⟨dsPermQuery state, out⟩]) out next := by
  obtain ⟨out, response, start, he, hf, hp⟩ := h
  exact ⟨out, response, start, he, hf.append _, hp.materialize hnext rest capacity⟩

/-- A source remains available either as a completed trace path or as a live cache tail.
Unlike `CacheSourceInvariant`, this records coverage of a particular past source. -/
def SourceResponseCovered
    (T_H T_P : Type) [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec)
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (cache : List (RateOnlyCacheEntry (U := U))) : Prop :=
  CompletedSourceResponse T_H T_P source trace ∨
    ∃ entry ∈ cache, CertifiedSourceTail T_H T_P source trace entry.stateIn entry.tail

/-- Appending occurrences and retaining cache records preserves existing source coverage. -/
theorem SourceResponseCovered.frame
    {source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {cache cache' : List (RateOnlyCacheEntry (U := U))}
    (h : SourceResponseCovered T_H T_P source trace cache)
    (later : QueryLog (duplexSpongeOracle StmtIn U)) (hc : cache ⊆ cache') :
    SourceResponseCovered T_H T_P source (trace ++ later) cache' := by
  rcases h with h | ⟨entry, he, hs⟩
  · exact Or.inl (h.append later)
  · exact Or.inr ⟨entry, hc he, hs.append later⟩

/-- Materializing the selected tail never loses its source: it either completes the
answer or installs a certified successor at the newly materialized output state. -/
theorem CertifiedSourceTail.materialize_covered
    {source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {state : CanonicalSpongeState U} {tail : RateOnlyTail (U := U)}
    (h : CertifiedSourceTail T_H T_P source trace state tail)
    (rest : List (RateOnlyCacheEntry (U := U))) (capacity : Vector U (SpongeSize.C U)) :
    let result := materializePoppedRateOnlyTail state tail rest capacity
    SourceResponseCovered T_H T_P source (trace ++ [⟨dsPermQuery state, result.1⟩]) result.2 := by
  cases hn : tail.advance? with
  | none => exact Or.inl (h.complete hn rest capacity)
  | some next =>
    refine Or.inr ⟨⟨(materializePoppedRateOnlyTail state tail rest capacity).1, next⟩,
      ?_, h.materialize hn rest capacity⟩
    simp [materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry,
      materializeRateOnlyTail, hn]

omit [SpongeUnit U] in
private theorem mem_selected_or_rest_of_pop
    (cache : List (RateOnlyCacheEntry (U := U))) (state : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput cache state = some (tail, rest)) :
    ∀ entry ∈ cache, entry = ⟨state, tail⟩ ∨ entry ∈ rest := by
  induction cache generalizing rest with
  | nil => simp [popRateOnlyTailByInput] at hpop
  | cons head cache ih =>
    by_cases hs : head.stateIn = state
    · simp only [popRateOnlyTailByInput, hs, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hpop
      obtain ⟨ht, rfl⟩ := hpop
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · left
        cases entry
        simp_all
      · exact Or.inr he
    · cases hp : popRateOnlyTailByInput cache state with
      | none => simp [popRateOnlyTailByInput, hs, hp] at hpop
      | some pair =>
        simp only [popRateOnlyTailByInput, hs, ↓reduceIte, hp, Option.some.injEq,
          Prod.mk.injEq] at hpop
        obtain ⟨ht, rfl⟩ := hpop
        intro entry he
        rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr (List.mem_cons_self ..)
        · have hrest := ih pair.2 (hp.trans (congrArg some (Prod.ext ht rfl))) entry he
          exact hrest.imp_right (List.mem_cons_of_mem _)

/-- Consuming any cache entry preserves coverage of every past source, including those
whose witnesses lie in the unselected remainder. No unique-key premise is needed. -/
theorem SourceResponseCovered.materialize
    {source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {cache : List (RateOnlyCacheEntry (U := U))}
    (h : SourceResponseCovered T_H T_P source trace cache)
    (state : CanonicalSpongeState U) (tail : RateOnlyTail (U := U))
    (rest : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput cache state = some (tail, rest))
    (capacity : Vector U (SpongeSize.C U)) :
    let result := materializePoppedRateOnlyTail state tail rest capacity
    SourceResponseCovered T_H T_P source (trace ++ [⟨dsPermQuery state, result.1⟩]) result.2 := by
  rcases h with h | ⟨entry, he, hs⟩
  · exact Or.inl (h.append _)
  · rcases mem_selected_or_rest_of_pop cache state tail rest hpop entry he with rfl | hr
    · exact hs.materialize_covered rest capacity
    · refine Or.inr ⟨entry, ?_, hs.append _⟩
      cases hn : tail.advance? <;>
        simp [materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry,
          materializeRateOnlyTail, hn, hr]

/-- Empty initialization satisfies the full provenance invariant. -/
theorem CacheSourceInvariant.empty
    (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (trace : QueryLog (duplexSpongeOracle StmtIn U)) :
    CacheSourceInvariant T_H T_P memo trace [] := by
  intro entry he
  cases he

/-- A query that only extends the trace frames every pending source. -/
theorem CacheSourceInvariant.append
    {memo : D2SAlgoMemo StmtIn U δ Salt pSpec}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {cache : List (RateOnlyCacheEntry (U := U))}
    (h : CacheSourceInvariant T_H T_P memo trace cache)
    (later : QueryLog (duplexSpongeOracle StmtIn U)) :
    CacheSourceInvariant T_H T_P memo (trace ++ later) cache := by
  intro entry he
  obtain ⟨source, hm, hs⟩ := h entry he
  exact ⟨source, hm, hs.append later⟩

/-- Appending a memo record cannot shadow a pending source's existing first-hit lookup. -/
theorem CacheSourceInvariant.appendMemo
    {memo : D2SAlgoMemo StmtIn U δ Salt pSpec}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {cache : List (RateOnlyCacheEntry (U := U))}
    (h : CacheSourceInvariant T_H T_P memo trace cache)
    (newSource : D2SAlgoMemoEntry StmtIn U δ Salt pSpec) :
    CacheSourceInvariant T_H T_P (insertD2SAlgoMemo memo newSource) trace cache := by
  intro entry he
  obtain ⟨source, hm, hs⟩ := h entry he
  refine ⟨source, ?_, hs⟩
  rw [insertD2SAlgoMemo]
  unfold lookupD2SAlgoMemo at hm ⊢
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hm]
  rfl

/-- The concrete pop/remove/rekey operation preserves every source certificate, including
when the selected tail terminates or its new key collides with an unrelated cache key. -/
theorem CacheSourceInvariant.materialize
    {memo : D2SAlgoMemo StmtIn U δ Salt pSpec}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {cache : List (RateOnlyCacheEntry (U := U))}
    (h : CacheSourceInvariant T_H T_P memo trace cache)
    (state : CanonicalSpongeState U) (tail : RateOnlyTail (U := U))
    (rest : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput cache state = some (tail, rest))
    (capacity : Vector U (SpongeSize.C U)) :
    let out := (materializePoppedRateOnlyTail state tail rest capacity).1
    CacheSourceInvariant T_H T_P memo (trace ++ [⟨dsPermQuery state, out⟩])
      (materializePoppedRateOnlyTail state tail rest capacity).2 := by
  obtain ⟨entry, he, hstate, htail⟩ := popRateOnlyTailByInput_some_mem cache state tail rest hpop
  obtain ⟨source, hm, hs⟩ := h entry he
  have hselected : CertifiedSourceTail T_H T_P source trace state tail := by
    simpa [hstate, htail] using hs
  have hrest : CacheSourceInvariant T_H T_P memo trace rest := fun e he =>
    h e (popRateOnlyTailByInput_rest_subset cache state tail rest hpop e he)
  cases hn : tail.advance? with
  | none =>
    simpa [materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry,
      materializeRateOnlyTail, hn] using hrest.append [⟨dsPermQuery state,
        (materializePoppedRateOnlyTail state tail rest capacity).1⟩]
  | some next =>
    simp only [materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry,
      materializeRateOnlyTail, hn, Option.map_some]
    intro e he
    rcases List.mem_cons.mp he with he | he
    · subst e
      exact ⟨source, hm, hselected.materialize hn rest capacity⟩
    · exact hrest.append _ e he

/-- The source query installs a certified tail after its first materialized answer block.
The certificate records the actual answered occurrence, not merely an earlier scan result. -/
theorem CacheSourceInvariant.create
    {memo : D2SAlgoMemo StmtIn U δ Salt pSpec}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {cache : List (RateOnlyCacheEntry (U := U))}
    (h : CacheSourceInvariant T_H T_P memo trace cache)
    (old : TraceNabla T_H T_P StmtIn U) (hOld : old.IsSubsetOfQueryLog trace)
    (hc : ForwardFirstCover trace old)
    (start answer : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (response : Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx))
    (hb : backTrackFwd (δ := δ) (pSpec := pSpec) trace old hOld start
      (trace.length + 1) = .some out)
    (hmemo : lookupD2SAlgoMemo memo out.roundIdx out.stmt (SaltCodec.encode out.salt)
      out.encodedProverMessages = some response)
    (tail : RateOnlyTail (U := U))
    (blocks : Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) out.roundIdx))
    (hblocks : blocks ∈ support (rateOnlyD2SVerifierMessageRateBlocks (U := U)
      (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec) response))
    (hsplit : blocks.toList = answer.rateSegment :: tail.blocks) :
    CacheSourceInvariant T_H T_P memo (trace ++ [⟨dsPermQuery start, answer⟩])
      (cache ++ [⟨answer, tail⟩]) := by
  intro entry he
  rcases List.mem_append.mp he with he | he
  · exact h.append _ entry he
  · have heq := List.mem_singleton.mp he
    subst entry
    refine ⟨sourceMemoEntry out response, hmemo, out, response, start, rfl, ?_, ?_⟩
    · exact RecordedSourceFiring.of_query trace old hOld hc start answer out hb
    · exact RateOnlyTailAtSource.create (sourceMemoEntry out response) trace start answer tail
        blocks hblocks hsplit

section SourceEffects
variable [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
noncomputable local instance cacheSourceEffectsSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)
local notation "QS" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Memo" => D2SAlgoMemo StmtIn U δ Salt pSpec

omit [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- One callback can retain the memo or append a record, without shadowing live sources. -/
theorem CacheSourceInvariant.of_memo_growth
    {memo after : Memo} {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {cache : List (RateOnlyCacheEntry (U := U))}
    (h : CacheSourceInvariant T_H T_P memo trace cache)
    (growth : after = memo ∨ ∃ entry, after = insertD2SAlgoMemo memo entry) :
    CacheSourceInvariant T_H T_P after trace cache := by
  rcases growth with rfl | ⟨entry, rfl⟩
  · exact h
  · exact h.appendMemo entry

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- The shared query effects preserve every inherited source, including inverse calls,
terminal pops, and memo hits. Source creation uses the actual covering table. -/
theorem D2SQueryEffect.cache_sources
    {qs next : QS} {memo after : Memo}
    {dq : (duplexSpongeOracle StmtIn U).Domain}
    {answer : (duplexSpongeOracle StmtIn U).Range dq}
    (effect : D2SQueryEffect (D2SMemoQueryStep (Salt := Salt)) qs memo dq answer next after)
    (h : CacheSourceInvariant T_H T_P memo qs.trace qs.rateCacheP)
    (hc : Hyb0Hyb1.ForwardFirstCover qs.trace qs.trΔ) :
    CacheSourceInvariant T_H T_P after next.trace next.rateCacheP := by
  cases effect with
  | hashHit stmt cap hl => exact h.append _
  | hashMiss stmt cap last hl draw =>
    have hm := (QuerySourceRun.iid_memo_support (SpongeSize.C U)
      (by simpa only [d2sSampleCapacity_eq_d2sIidVector] using draw)).1
    subst after
    exact h.append _
  | cache state tail rest cap last hp draw =>
    have hm := (QuerySourceRun.iid_memo_support (SpongeSize.C U)
      (by simpa only [d2sSampleCapacity_eq_d2sIidVector] using draw)).1
    subst after
    exact h.materialize state tail rest hp cap
  | forwardHit state answer last hl callback =>
    rcases callback with he | ⟨out, rho, call⟩
    · subst after
      exact h.append _
    · exact (h.of_memo_growth (call.codec_memo_effect out).1).append _
  | forwardFresh state answer last hl hp hn draw =>
    have hm := (QuerySourceRun.iid_memo_support (SpongeSize.N U)
      (by simpa only [d2sSampleState_eq_d2sIidVector] using draw)).1
    subst after
    exact h.append _
  | source state out rho mid padded last blocks head rates cap hb hp hi hl call
      padding draw hsplit =>
    have hpad := padding.rateBlocks_memo_support rho
    have hm := (QuerySourceRun.iid_memo_support (SpongeSize.C U)
      (by simpa only [d2sSampleCapacity_eq_d2sIidVector] using draw)).1
    have hmid := hpad.1
    subst padded
    subst after
    have hcall := call.codec_memo_effect out
    have h := h.of_memo_growth hcall.1
    cases ht : RateOnlyTail.ofBlocks? (U := U) rates with
    | none =>
      simpa only [ht, qsAfterPermForwardFresh] using
        h.append [⟨dsPermQuery state, d2sSynthesisState head cap⟩]
    | some tail =>
      simp only [qsAfterPermRateOnlyTailCreate]
      apply h.create qs.trΔ qs.h_inv hc state _ out rho hb hcall.2 tail blocks hpad.2
      rw [RateOnlyTail.blocks_eq_of_ofBlocks?_eq_some rates tail ht]
      simpa only [d2sSynthesisState_rateSegment] using hsplit
  | inverseHit state answer hl => exact h.append _
  | inverseFresh state answer last hl draw =>
    have hm := (QuerySourceRun.iid_memo_support (SpongeSize.N U)
      (by simpa only [d2sSampleState_eq_d2sIidVector] using draw)).1
    subst after
    exact h.append _
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A new source is complete or has a live certified tail. Its memo response, padding,
and materialized answer come from the same native source execution. -/
theorem D2SQueryEffect.source_coverage
    {qs next : QS} {memo after : Memo} {state answer : CanonicalSpongeState U}
    (effect : D2SQueryEffect (D2SMemoQueryStep (Salt := Salt))
      qs memo (dsPermQuery state) answer next after)
    (hc : Hyb0Hyb1.ForwardFirstCover qs.trace qs.trΔ)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (scan : backTrackFwd qs.trace qs.trΔ qs.h_inv state (qs.trace.length + 1) = .some out)
    (pop : popRateOnlyTailByInput qs.rateCacheP state = none)
    (image : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (lookup : TraceTableOps.inlu qs.trΔ.p state = none) :
    ∃ rho, lookupD2SAlgoMemo after out.roundIdx out.stmt (SaltCodec.encode out.salt)
      out.encodedProverMessages = some rho ∧
      SourceResponseCovered T_H T_P (sourceMemoEntry (Salt := Salt) out rho)
        next.trace next.rateCacheP := by
  cases effect with
  | cache state tail rest cap last hp draw => simp [pop] at hp
  | forwardHit state result last hl callback => simp [lookup] at hl
  | forwardFresh state result last hl hp hn draw =>
    rcases hn with hn | ⟨other, hs, hi⟩
    · simp [scan] at hn
    · rw [scan] at hs
      cases hs
      simp [image] at hi
  | source state actual rho mid padded last blocks head rates cap hb hp hi hl call
      padding draw hsplit =>
    rw [scan] at hb
    have hout := ExperimentOutput.some.inj hb
    subst actual
    have hpad := padding.rateBlocks_memo_support rho
    have hm := (QuerySourceRun.iid_memo_support (SpongeSize.C U)
      (by simpa only [d2sSampleCapacity_eq_d2sIidVector] using draw)).1
    have hmid := hpad.1
    subst padded
    subst after
    have hcall := call.codec_memo_effect out
    refine ⟨rho, hcall.2, ?_⟩
    have covered := sourceResponse_after_firstBlock qs.trace qs.trΔ qs.h_inv hc state
      (d2sSynthesisState head cap) out rho scan blocks hpad.2 rates
      (by simpa only [d2sSynthesisState_rateSegment] using hsplit)
    cases ht : RateOnlyTail.ofBlocks? (U := U) rates with
    | none =>
      rcases covered with covered | ⟨tail, he, _⟩
      · exact Or.inl covered
      · simp [ht] at he
    | some tail =>
      rcases covered with covered | ⟨other, he, covered⟩
      · exact Or.inl covered
      · have heq : other = tail := Option.some.inj (he.symm.trans ht)
        subst other
        exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), covered⟩

end SourceEffects
end DuplexSpongeFS.KeyLemma

/-! # Persistent coverage through raw D2S steps

Every successful raw query preserves coverage of every previously established source.
-/

open OracleComp OracleSpec ProtocolSpec OracleReduction

namespace DuplexSpongeFS.KeyLemma

open DuplexSpongeFS.Backtrack DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [codec : Codec pSpec U]
  {δ : Nat}
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {κ : Type} {verifierMessageSpec : OracleSpec κ} {M : Type}

local notation "QState" => ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "D2SOracles" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
  (δ := δ)

section StepCoverage

variable {Salt : Type} [SaltCodec U δ Salt]
  {source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec}

omit [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible U] in
/-- Raw successful queries preserve coverage of every previously established source. -/
theorem d2sQueryStep_preserves_sourceCoverage (dq : (duplexSpongeOracle StmtIn U).Domain)
    (qs : QState) (hCovered : SourceResponseCovered T_H T_P source qs.trace qs.rateCacheP) :
    ∀ z ∈ support (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U) dq).run qs).run),
      ∀ a st', z = some (a, st') →
        SourceResponseCovered T_H T_P source st'.trace st'.rateCacheP := by
  rcases dq with stmt | sIn | sOut
  all_goals
    simp only [d2sQueryStep, d2sHandleHashQuery, d2sHandleInversePermQuery,
      d2sHandleForwardPermQuery, d2sHandleBacktrackNoResult, d2sHandleBacktrackSome,
      d2sHandleBacktrackAfterG, StateT.run_bind, StateT.run_get, pure_bind]
    repeat' first
      | solve | simp [OptionT.run_bind, Option.elimM]
      | split
    all_goals aesop (add simp [OptionT.run_bind, Option.elimM], unsafe apply [
      SourceResponseCovered.frame, SourceResponseCovered.materialize])

end StepCoverage

end DuplexSpongeFS.KeyLemma
