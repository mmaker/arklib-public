/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.CacheOrder
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.BacktrackCorrect
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostChainInvCap
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.HonestChain
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.SourcePath
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.CacheInvariant
public import
ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.VMsgReadback
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.SchedulePins

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostHistory

/-!
# Locating inherited answer sources in a verifier chain

A materialized cache path extends its source's certified scan. Uniqueness of the current
forward-first scan identifies this extension with the verifier's scan, including the full
input-state prefix. These are deterministic statements; no conditioned sampling law is used.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

open DuplexSpongeFS.Backtrack DuplexSpongeFS.DSTraceStorage
  _root_.DuplexSpongeFS.KeyLemma.Hyb0Hyb1
open DuplexSpongeFS.Hyb0Hyb1

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {trace : QueryLog (duplexSpongeOracle StmtIn U)}
  {trΔ : TraceNabla T_H T_P StmtIn U}

/-- A recorded hash answer anchors the forward-first scan on a good trace, regardless of
the surrounding prover history. Recording the hash occurrence is enough; no separate
anchor-stability invariant is required. -/
theorem honestScanPrefix_of_recorded_hash
    (hsub : trΔ.IsSubsetOfQueryLog trace) (hc : ForwardFirstCover trace trΔ)
    (hgood : ¬ BadEventDS.E trace) {stmt : StmtIn} {state : CanonicalSpongeState U}
    (hh : (⟨dsHashQuery stmt, state.capacitySegment⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ trace) :
    HonestScanPrefix (forwardIndexNabla trace trΔ) stmt [] state := by
  refine .anchor ?_ ?_
  · refine List.eq_nil_iff_forall_not_mem.mpr fun pair hpair => ?_
    obtain ⟨hff, hcap⟩ := (mem_predecessorEntries_forwardIndex_iff_cover hc _ pair).mp hpair
    exact (BadEventDS.answerCap_inj trace (BadEventDS.not_E_dup_of_not_E _ hgood)
      (mem_getBaseTrace_of_permutationForwardFirst hff)
      (hash_mem_getBaseTrace_of_mem hh) (by rintro ⟨⟩)) hcap
  · change hashAnchorStmts (T_P := T_P) trΔ state.capacitySegment = [stmt]
    have hmem := (mem_hashAnchorStmts_iff_cover hc _ stmt).mpr hh
    have hlen := hashAnchorStmts_length_le_one_of_not_E trace trΔ hgood hsub state.capacitySegment
    generalize hashAnchorStmts (T_P := T_P) trΔ state.capacitySegment = entries at hmem hlen ⊢
    cases entries with
    | nil => simp at hmem
    | cons a rest =>
      cases rest with
      | nil => simpa using (List.mem_singleton.mp hmem).symm
      | cons b rest => simp at hlen

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- Equal-length forward paths from the same full state have identical rates and endpoint
on a good trace. This permits readback after the source cache entry has been consumed. -/
theorem RateOnlySourcePath.unique_of_length_eq
    (hE : ¬ BadEventDS.E trace)
    {start state state' : CanonicalSpongeState U}
    {rates rates' : List (Vector U (SpongeSize.R U))}
    (hp : RateOnlySourcePath trace start rates state)
    (hq : RateOnlySourcePath trace start rates' state')
    (hlen : rates.length = rates'.length) : rates = rates' ∧ state = state' := by
  induction hp generalizing rates' state' with
  | nil =>
    cases hq with
    | nil => exact ⟨rfl, rfl⟩
    | snoc hq he => simp at hlen
  | @snoc rates state out hp he ih =>
    cases hq with
    | nil => simp at hlen
    | @snoc rates' state' out' hq he' =>
      have hl : rates.length = rates'.length := by simpa using hlen
      obtain ⟨rfl, rfl⟩ := ih hq hl
      have ho := hasPermEdge_output_unique_of_not_E trace hE (Or.inl he) (Or.inl he')
      cases ho
      exact ⟨rfl, rfl⟩

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- The endpoint of a shorter path has an outgoing edge whenever a longer path from the
same start is recorded. Functionality identifies the two paths up to the shorter endpoint. -/
theorem RateOnlySourcePath.edge_of_longer
    (hE : ¬ BadEventDS.E trace)
    {start state finish : CanonicalSpongeState U}
    {rates full : List (Vector U (SpongeSize.R U))}
    (hp : RateOnlySourcePath trace start rates state)
    (hq : RateOnlySourcePath trace start full finish)
    (hlen : rates.length < full.length) :
    ∃ next, HasPermEdge trace state next := by
  induction hq with
  | nil => simp at hlen
  | @snoc full previous next hq he ih =>
    by_cases hl : rates.length < full.length
    · exact ih hl
    · have hl' : rates.length = full.length := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      obtain ⟨_, hs⟩ := hp.unique_of_length_eq hE hq hl'
      exact ⟨next, hs ▸ Or.inl he⟩

/-- Every state with a reconstructed forward-first scan has a capacity anchor in the raw
trace. This remains true after absorption changes only the state's rate segment. -/
theorem honestScanPrefix_capAnchored
    (hc : ForwardFirstCover trace trΔ)
    {stmt : StmtIn} {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {state : CanonicalSpongeState U}
    (hs : HonestScanPrefix (forwardIndexNabla trace trΔ) stmt rem state) :
    Hyb0Hyb1.CapAnchored trace state.capacitySegment := by
  cases hs with
  | anchor hpred hhash =>
    apply Hyb0Hyb1.capAnchored_of_hash
    apply (mem_hashAnchorStmts_iff_cover hc _ stmt).mp
    change hashAnchorStmts trΔ state.capacitySegment = [stmt] at hhash
    rw [hhash]
    simp
  | @step cur input output rest hpred hloop hrest =>
    have hm : (input, output) ∈
        predecessorEntries (forwardIndexNabla trace trΔ) state.capacitySegment := by
      rw [hpred]
      simp
    obtain ⟨hff, hcap⟩ := (mem_predecessorEntries_forwardIndex_iff_cover hc _ _).mp hm
    have ha := Hyb0Hyb1.capAnchored_of_permutationForwardFirst hff
    rwa [hcap] at ha

/-- A linked verifier chain made of recorded forward occurrences reconstructs its exact
scan on a good trace. Absorption changes only rate units; inherited table hits are allowed. -/
theorem ChainLinked.forwardScan_of_recorded
    (hc : ForwardFirstCover trace trΔ) (hgood : ¬ BadEventDS.E trace)
    {base prev : CanonicalSpongeState U} {ch : List (ChainLink U)} {stmt : StmtIn}
    (hlink : ChainLinked base ch prev)
    (hbase : HonestScanPrefix (forwardIndexNabla trace trΔ) stmt [] base)
    (hrecorded : ∀ t ∈ ch, (⟨.inr (.inl t.1), t.2.1⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ trace)
    (hsize : ∀ t ∈ ch, t.2.2.length ≤ (SpongeSize.R U)) :
    HonestScanPrefix (forwardIndexNabla trace trΔ) stmt (chainRem ch) prev := by
  induction hlink with
  | nil => simpa only [chainRem_nil] using hbase
  | @cons ch prev hlink block out ih =>
    have hs := ih (fun t ht => hrecorded t (List.mem_cons_of_mem _ ht))
      (fun t ht => hsize t (List.mem_cons_of_mem _ ht))
    have hb : block.length ≤ (SpongeSize.R U) := hsize _ (List.mem_cons_self ..)
    have hcap : (writeUnits prev 0 block).capacitySegment = prev.capacitySegment :=
      capacitySegment_writeUnits prev 0 block (by simpa using hb)
    have hs' : HonestScanPrefix (forwardIndexNabla trace trΔ) stmt (chainRem ch)
        (writeUnits prev 0 block) := by
      generalize chainRem ch = rem at hs ⊢
      cases hs with
      | anchor hp hh => exact .anchor (hcap ▸ hp) (hcap ▸ hh)
      | step hp hl hr => exact .step (hcap ▸ hp) hl hr
    rw [chainRem_cons]
    exact honestScanPrefixFwd_extend hgood hc hs'
      (Hyb0Hyb1.permutationForwardFirst_of_capAnchored hgood
        (honestScanPrefix_capAnchored hc hs') (Or.inl (hrecorded _ (List.mem_cons_self ..))))

/-- The pending absorb block changes only the rate: the reconstructed predecessor scan
therefore applies to the actual permutation state, not just the last permutation output. -/
theorem LayoutInv.forwardScan_of_recorded
    (hc : ForwardFirstCover trace trΔ) (hgood : ¬ BadEventDS.E trace)
    {base prev : CanonicalSpongeState U} {ch : List (ChainLink U)} {stmt : StmtIn}
    {sponge : CanonicalDuplexSponge U} {pend : List U}
    (hlayout : LayoutInv sponge prev pend) (hlink : ChainLinked base ch prev)
    (hbase : HonestScanPrefix (forwardIndexNabla trace trΔ) stmt [] base)
    (hrecorded : ∀ t ∈ ch, (⟨.inr (.inl t.1), t.2.1⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ trace)
    (hsize : ∀ t ∈ ch, t.2.2.length ≤ (SpongeSize.R U)) :
    HonestScanPrefix (forwardIndexNabla trace trΔ) stmt (chainRem ch) sponge.state := by
  have hs := hlink.forwardScan_of_recorded hc hgood hbase hrecorded hsize
  have hcap : sponge.state.capacitySegment = prev.capacitySegment := by
    rw [hlayout.state]
    exact capacitySegment_writeUnits prev 0 pend (by simpa using hlayout.pend_length_le)
  generalize chainRem ch = rem at hs ⊢
  cases hs with
  | anchor hp hh => exact .anchor (hcap ▸ hp) (hcap ▸ hh)
  | step hp hl hr => exact .step (hcap ▸ hp) hl hr

/-- Appending the actual forward answer extends a certified scan on every good successor
trace. The argument is independent of whether the answer was fresh, a table hit, or a cache hit. -/
theorem honestScanPrefix_append_forward
    (hc : ForwardFirstCover trace trΔ)
    {stmt : StmtIn} {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {state answer : CanonicalSpongeState U}
    (hs : HonestScanPrefix (forwardIndexNabla trace trΔ) stmt rem state)
    (next : TraceNabla T_H T_P StmtIn U)
    (hMirror : next.MirrorsQueryLog (trace ++ [⟨dsPermQuery state, answer⟩]))
    (hE : ¬ BadEventDS.E (trace ++ [⟨dsPermQuery state, answer⟩])) :
    HonestScanPrefix (forwardIndexNabla (trace ++ [⟨dsPermQuery state, answer⟩]) next)
      stmt ((state, answer) :: rem) answer := by
  have hc' := ForwardFirstCover.of_mirrorsQueryLog hMirror
  have hs' := Hyb0Hyb1.honestScanPrefix_mono_step hE
    (isSubsetOfQueryLog_of_mirrorsQueryLog _ _ hMirror) hc hc' hs
  apply honestScanPrefixFwd_extend hE hc' hs'
  apply Hyb0Hyb1.permutationForwardFirst_of_capAnchored hE
    (honestScanPrefix_capAnchored hc' hs')
  exact Or.inl (List.mem_append_right _ (by simp))

section CertifiedCache

variable {Salt : Type} {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U]
  {δ : ℕ} [SaltCodec U δ Salt]

/-- A recorded partial answer path lies strictly inside the source squeeze window.
This remains true after its cache entry has been consumed: only recorded edges are needed. -/
theorem RecordedSourceFiring.backTrackFwd_noResult_of_partial_path
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    {start state : CanonicalSpongeState U} {rates : List (Vector U (SpongeSize.R U))}
    (hf : RecordedSourceFiring T_H T_P out trace start)
    (hp : RateOnlySourcePath trace start rates state)
    (hnd : NondegenerateRounds pSpec) (hE : ¬ BadEventDS.E trace)
    (hsub : trΔ.IsSubsetOfQueryLog trace) (hc : ForwardFirstCover trace trΔ)
    (hpositive : 0 < rates.length) (hpartial : rates.length < pSpec.Lᵥᵢ (U := U) out.roundIdx) :
    backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ hsub state
      (trace.length + 1) = .noResult := by
  have hbt := hf.reconstruct trΔ hsub hc hE
  rw [backTrackFwd] at hbt
  obtain ⟨rem, pre, post, hs, hlen, hfresh, hnodup, hfit, hrest⟩ :=
    backTrack_some_certificate hbt
  have hmid := hasMidSqueezeChain_of_squeezeWalk hnd hE hc hs hfit.symm
    (hp.squeezeWalk hE hf.capAnchored).1 hpositive
    (by simpa only [roundSqueezeCalls_eq_Lvi hnd] using hpartial)
  exact backTrackFwd_eq_noResult_of_hasMidSqueezeChain hnd hE hsub hmid (by omega)

/-- A live inherited tail is strictly inside its source verifier message's squeeze window, so
BackTrack cannot reinterpret that key as a new verifier message boundary on a good trace. -/
theorem CertifiedSourceTail.backTrackFwd_noResult
    {source : ProverTransform.D2SAlgoMemoEntry StmtIn U δ Salt pSpec}
    {state : CanonicalSpongeState U} {tail : ProverTransform.RateOnlyTail (U := U)}
    (h : CertifiedSourceTail T_H T_P source trace state tail)
    (hnd : NondegenerateRounds pSpec) (hE : ¬ BadEventDS.E trace)
    (hsub : trΔ.IsSubsetOfQueryLog trace) (hc : ForwardFirstCover trace trΔ) :
    backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ hsub state
      (trace.length + 1) = .noResult := by
  obtain ⟨out, response, start, rfl, hf, blocks, hb, rates, hn, hr, hp⟩ := h
  have hlength := congrArg List.length hr
  simp only [Vector.length_toList, List.length_append,
    ProverTransform.RateOnlyTail.blocks, List.length_cons] at hlength
  exact hf.backTrackFwd_noResult_of_partial_path hp hnd hE hsub hc
    (List.length_pos_iff.mpr hn) (by simp only [sourceMemoEntry] at hlength; omega)

/-- A recognized verifier message boundary cannot be intercepted by any inherited live tail.
Only the queried key is absent; unrelated pending tails are retained. -/
theorem CacheSourceInvariant.pop_none_of_backTrackFwd_some
    {memo : ProverTransform.D2SAlgoMemo StmtIn U δ Salt pSpec}
    {cache : List (ProverTransform.RateOnlyCacheEntry (U := U))}
    (h : CacheSourceInvariant T_H T_P memo trace cache)
    (hnd : NondegenerateRounds pSpec) (hE : ¬ BadEventDS.E trace)
    (hsub : trΔ.IsSubsetOfQueryLog trace) (hc : ForwardFirstCover trace trΔ)
    {state : CanonicalSpongeState U}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (hbt : backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ hsub state
      (trace.length + 1) = .some out) :
    ProverTransform.popRateOnlyTailByInput cache state = none := by
  cases hpop : ProverTransform.popRateOnlyTailByInput cache state with
  | none => rfl
  | some pair =>
    obtain ⟨entry, he, hstate, htail⟩ :=
      ProverTransform.popRateOnlyTailByInput_some_mem cache state pair.1 pair.2 hpop
    obtain ⟨source, hlookup, hs⟩ := h entry he
    have hn := hs.backTrackFwd_noResult hnd hE hsub hc
    rw [hstate, hbt] at hn
    cases hn

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] [SpongeSize U] in
/-- A memo-source equality identifies the complete BackTrack output, since salt encoding
has a left inverse. This avoids treating equality of round indices as equality of source keys. -/
theorem sourceMemoEntry_output_eq
    {out expected : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    {response : Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx)}
    {response' : Vector U (verifierMessageSize (pSpec := pSpec) expected.roundIdx)}
    (h : sourceMemoEntry (Salt := Salt) out response = sourceMemoEntry expected response') :
    out = expected := by
  have he := congrArg (fun e : ProverTransform.D2SAlgoMemoEntry StmtIn U δ Salt pSpec =>
    (⟨e.roundIdx, e.stmt, SaltCodec.decode e.salt, e.encodedProverMessages⟩ :
      BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))) h
  simpa only [sourceMemoEntry, SaltCodec.decode_encode] using he

/-- A live answer with the expected source key starts at the exact verifier boundary,
by the already-proved BackTrack key-determinacy theorem. -/
theorem CertifiedSourceTail.path_from_boundary
    {expected : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    {response : Vector U (verifierMessageSize (pSpec := pSpec) expected.roundIdx)}
    {boundary state : CanonicalSpongeState U} {tail : ProverTransform.RateOnlyTail (U := U)}
    (h : CertifiedSourceTail T_H T_P (sourceMemoEntry (Salt := Salt) expected response)
      trace state tail)
    (hnd : NondegenerateRounds pSpec) (hE : ¬ BadEventDS.E trace)
    (hh : HashLogFunctional trace)
    (hsub : trΔ.IsSubsetOfQueryLog trace) (hc : ForwardFirstCover trace trΔ)
    (hbt : backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ hsub boundary
      (trace.length + 1) = .some expected) :
    RateOnlyTailAtSource (sourceMemoEntry (Salt := Salt) expected response)
      trace boundary state tail := by
  obtain ⟨out, rho, start, he, hf, hp⟩ := h
  have hout := sourceMemoEntry_output_eq he
  subst out
  have hs := backTrackFwd_some_state_unique' hnd hE hh
    (hf.reconstruct trΔ hsub hc hE) hbt
  simpa only [hs] using hp

/-- A completed answer is read back from the verifier's actual boundary, not merely
from an existential historical start with the same source key. -/
theorem CompletedSourceResponse.readback_at_boundary
    {expected : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    {response : Vector U (verifierMessageSize (pSpec := pSpec) expected.roundIdx)}
    {boundary finish : CanonicalSpongeState U} {rates : List (Vector U (SpongeSize.R U))}
    (h : CompletedSourceResponse T_H T_P
      (sourceMemoEntry (Salt := Salt) expected response) trace)
    (hnd : NondegenerateRounds pSpec) (hE : ¬ BadEventDS.E trace)
    (hh : HashLogFunctional trace)
    (hsub : trΔ.IsSubsetOfQueryLog trace) (hc : ForwardFirstCover trace trΔ)
    (hbt : backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ hsub boundary
      (trace.length + 1) = .some expected)
    (hpath : RateOnlySourcePath trace boundary rates finish)
    (hlen : rates.length = pSpec.Lᵥᵢ (U := U) expected.roundIdx) :
    (rates.map Vector.toList).flatten.take (verifierMessageSize (pSpec := pSpec) expected.roundIdx)
      = response.toList := by
  obtain ⟨out, rho, start, endpoint, he, hf, blocks, hb, hp⟩ := h
  have hout := sourceMemoEntry_output_eq he
  subst out
  have hs := backTrackFwd_some_state_unique' hnd hE hh
    (hf.reconstruct trΔ hsub hc hE) hbt
  subst start
  obtain ⟨hr, _⟩ := hp.unique_of_length_eq hE hpath (blocks.length_toList.trans hlen.symm)
  rw [← hr]
  exact rateOnly_take_flatten_of_mem_support_rateBlocksFromVerifierMessage response blocks hb

end CertifiedCache

end DuplexSpongeFS.KeyLemma
