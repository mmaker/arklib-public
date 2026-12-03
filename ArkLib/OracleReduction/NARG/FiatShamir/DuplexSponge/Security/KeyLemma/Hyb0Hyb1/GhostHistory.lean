/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostHandler
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.SourceFiring
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.SourcePath
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.SchedulePins
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ScanMonotone

/-!
# Reachable ghost histories

Folds of supported ghost transitions, including aborts and phase changes, recording source
births, delivered frontiers and normalized tables.
-/

@[expose] public section

open OracleComp OracleSpec
namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.GhostHistory
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Hyb0Hyb1 DuplexSpongeFS.BadEventDS

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
local notation "State" => CanonicalSpongeState U
local notation "Trace" => QueryLog (duplexSpongeOracle StmtIn U)
local notation "Entry" => Sigma (duplexSpongeOracle StmtIn U)

/-- Pending frontiers have actual forward origins and no recorded outgoing edge. -/
structure PendingFrontiers (trace : Trace) (points : List State) : Prop where
  distinct : points.Nodup
  origin : ∀ p ∈ points, ∃ src, PermutationForwardFirst trace src p
  unseen : ∀ p ∈ points, ∀ out, ¬ HasPermEdge trace p out

/-- The frontier certificate ignores list order while retaining distinct keys. -/
lemma PendingFrontiers.perm {trace : Trace} {points other : List State}
    (h : PendingFrontiers trace points) (hp : points.Perm other) :
    PendingFrontiers trace other := by
  refine ⟨h.distinct.perm hp, ?_, ?_⟩
  · intro p hm
    exact h.origin p (hp.mem_iff.mpr hm)
  · intro p hm out
    exact h.unseen p (hp.mem_iff.mpr hm) out

/-- A pending frontier has no table successor when the table mirrors the actual raw trace. -/
lemma PendingFrontiers.lookup_none {T_H T_P : Type}
    [DecidableEq StmtIn] [DecidableEq U]
    [LawfulTraceNablaImpl T_H T_P StmtIn U] {trace : Trace} {points : List State}
    (h : PendingFrontiers trace points) (table : TraceNabla T_H T_P StmtIn U)
    (mirror : table.MirrorsQueryLog trace) {point : State} (hp : point ∈ points) :
    TraceTableOps.inlu table.p point = none := by
  cases hl : TraceTableOps.inlu table.p point with
  | none => rfl
  | some output =>
    exact (h.unseen point hp output
      ((mirror.2 point output).mpr (TraceTableOps.mem_entries_of_inlu_eq_some hl))).elim

omit [SpongeUnit U] in
lemma edge_append {trace : Trace} {entry : Entry} {a b : State} :
    HasPermEdge (trace ++ [entry]) a b ↔ HasPermEdge trace a b ∨
      ((⟨dsPermQuery a, b⟩ : Entry) = entry ∨ (⟨dsPermInvQuery b, a⟩ : Entry) = entry) := by
  simp only [HasPermEdge, List.mem_append, List.mem_singleton]
  tauto

-- Normalized permutation pairs record either a forward or an inverse occurrence.
lemma edge_of_normalized_pair {trace : Trace} {a b : State}
    (h : (a, b) ∈ normalizedPermutationPairs (StmtIn := StmtIn) trace) : HasPermEdge trace a b := by
  obtain ⟨⟨query, response⟩, hmem, heq⟩ := List.mem_filterMap.mp h
  rcases query with stmt | state | state
  · simp [normalizedPermutationPair?] at heq
  · simp only [normalizedPermutationPair?, Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact Or.inl hmem
  · simp only [normalizedPermutationPair?, Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact Or.inr hmem

omit [SpongeUnit U] in
/-- A forward occurrence at a state with no recorded edge is non-redundant. -/
lemma fresh_forward {trace : Trace} {a b : State} (h : ¬ HasPermEdge trace a b) :
    ¬ isRedundantEntryOfPrefix (getBaseTrace trace) (⟨dsPermQuery a, b⟩ : Entry) := by
  rw [isRedundantEntryOfPrefix_iff]
  rintro (hf | hi)
  · exact h (Or.inl ((getBaseTrace_sublist trace).subset hf))
  · exact h (Or.inr ((getBaseTrace_sublist trace).subset hi))

omit [SpongeUnit U] in
/-- An inverse occurrence answering a state with no recorded edge is non-redundant. -/
lemma fresh_inverse {trace : Trace} {a b : State} (h : ¬ HasPermEdge trace a b) :
    ¬ isRedundantEntryOfPrefix (getBaseTrace trace) (⟨dsPermInvQuery b, a⟩ : Entry) := by
  rw [isRedundantEntryOfPrefix_iff]
  rintro (hi | hf)
  · exact h (Or.inr ((getBaseTrace_sublist trace).subset hi))
  · exact h (Or.inl ((getBaseTrace_sublist trace).subset hf))

lemma forward_origin {trace : Trace} {a b : State} (h : ¬ HasPermEdge trace a b) :
    PermutationForwardFirst (trace ++ [(⟨dsPermQuery a, b⟩ : Entry)]) a b :=
  ⟨trace, [], rfl, fun hp => h (edge_of_normalized_pair hp)⟩

lemma PendingFrontiers.hash {trace : Trace} {points : List State}
    (h : PendingFrontiers trace points) (stmt : StmtIn) (cap : Vector U (SpongeSize.C U)) :
    PendingFrontiers (trace ++ [(⟨dsHashQuery stmt, cap⟩ : Entry)]) points := by
  refine ⟨h.distinct, fun p hp => ?_, ?_⟩
  · obtain ⟨src, hs⟩ := h.origin p hp
    exact ⟨src, hs.append _⟩
  · intro p hp out he
    rcases edge_append.mp he with he | he | he
    · exact h.unseen p hp out he
    · have hq := congrArg Sigma.fst he
      simp [dsPermQuery, dsHashQuery] at hq
    · have hq := congrArg Sigma.fst he
      simp [dsPermInvQuery, dsHashQuery] at hq

/-- A fresh forward answer is disjoint from old forward origins and has no outgoing edge. -/
lemma fresh_forward_frontier {trace : Trace} {a b : State}
    (hnew : ¬ HasPermEdge trace a b)
    (hgood : ¬ E (trace ++ [(⟨dsPermQuery a, b⟩ : Entry)])) :
    (∀ src old, PermutationForwardFirst trace src old → b ≠ old) ∧
      (∀ out, ¬ HasPermEdge (trace ++ [(⟨dsPermQuery a, b⟩ : Entry)]) b out) := by
  have hbase := getBaseTrace_append_singleton_of_not_redundant trace _ (fresh_forward hnew)
  have hf := answerCap_append_singleton_fresh hbase (not_E_dup_of_not_E _ hgood)
  refine ⟨?_, ?_⟩
  · intro src old hor heq
    have hm := mem_getBaseTrace_of_permutationForwardFirst hor
    exact hf.1 _ hm
      (by simpa only [answerCap] using congrArg CanonicalSpongeState.capacitySegment heq)
  · intro out hedge
    rcases hasPermEdge_getBaseTrace hedge with hfwd | hinv
    · rw [hbase] at hfwd
      exact hf.2 _ hfwd _ rfl rfl
    · rw [hbase, List.mem_append, List.mem_singleton] at hinv
      rcases hinv with hinv | he
      · exact hf.1 _ hinv rfl
      · have hq := congrArg Sigma.fst he
        simp [dsPermInvQuery, dsPermQuery] at hq

/-- Old surviving frontiers remain valid after a forward query at a removed input. -/
lemma PendingFrontiers.forward_survivors {trace : Trace} {points survivors : List State}
    (h : PendingFrontiers trace points) (hsub : survivors.Sublist points)
    {a b : State} (hremoved : a ∉ survivors) :
    PendingFrontiers (trace ++ [(⟨dsPermQuery a, b⟩ : Entry)]) survivors := by
  refine ⟨h.distinct.sublist hsub, fun p hp => ?_, ?_⟩
  · obtain ⟨src, hs⟩ := h.origin p (hsub.subset hp)
    exact ⟨src, hs.append _⟩
  · intro p hp out he
    rcases edge_append.mp he with he | he | he
    · exact h.unseen p (hsub.subset hp) out he
    · have hq := congrArg Sigma.fst he
      have hpa : p = a := Sum.inl.inj (Sum.inr.inj hq)
      exact hremoved (hpa ▸ hp)
    · have hq := congrArg Sigma.fst he
      simp [dsPermInvQuery, dsPermQuery] at hq

/-- After a fresh forward query at a removed frontier, the survivors remain pending frontiers,
with or without the new answer. -/
lemma PendingFrontiers.forward {trace : Trace} {points survivors : List State}
    (h : PendingFrontiers trace points) (hsub : survivors.Sublist points)
    {a b : State} (hremoved : a ∉ survivors) (hnew : ¬ HasPermEdge trace a b)
    (hgood : ¬ E (trace ++ [(⟨dsPermQuery a, b⟩ : Entry)])) :
    PendingFrontiers (trace ++ [(⟨dsPermQuery a, b⟩ : Entry)]) survivors ∧
      PendingFrontiers (trace ++ [(⟨dsPermQuery a, b⟩ : Entry)]) (b :: survivors) := by
  have hold := h.forward_survivors (b := b) hsub hremoved
  have hf := fresh_forward_frontier hnew hgood
  refine ⟨hold, ?_⟩
  refine ⟨List.nodup_cons.mpr ⟨?_, hold.distinct⟩, ?_, ?_⟩
  · intro hb
    obtain ⟨src, hor⟩ := h.origin b (hsub.subset hb)
    exact hf.1 src b hor rfl
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨a, forward_origin hnew⟩
    · exact hold.origin p hp
  · intro p hp out
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hf.2 out
    · exact hold.unseen p hp out

/-- An inverse occurrence cannot introduce an outgoing edge at a pending frontier
on a clean trace. -/
lemma PendingFrontiers.inverse {trace : Trace} {points : List State}
    (h : PendingFrontiers trace points) (query answer : State)
    (hgood : ¬ E (trace ++ [(⟨dsPermInvQuery query, answer⟩ : Entry)])) :
    PendingFrontiers (trace ++ [(⟨dsPermInvQuery query, answer⟩ : Entry)]) points := by
  refine ⟨h.distinct, fun p hp => ?_, ?_⟩
  · obtain ⟨src, hs⟩ := h.origin p hp
    exact ⟨src, hs.append _⟩
  · intro p hp out he
    rcases edge_append.mp he with he | he | he
    · exact h.unseen p hp out he
    · have hq := congrArg Sigma.fst he
      simp [dsPermQuery, dsPermInvQuery] at hq
    · have hq := congrArg Sigma.fst he
      have hoq : out = query := Sum.inr.inj (Sum.inr.inj hq)
      subst out
      have hpa : p = answer := by
        cases he
        rfl
      subst answer
      have hbase := getBaseTrace_append_singleton_of_not_redundant trace _
        (fresh_inverse (h.unseen p hp query))
      have hf := answerCap_append_singleton_fresh hbase (not_E_dup_of_not_E _ hgood)
      obtain ⟨src, hor⟩ := h.origin p hp
      exact hf.1 _ (mem_getBaseTrace_of_permutationForwardFirst hor) rfl

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.GhostHistory
open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.Backtrack DuplexSpongeFS.Hyb0Hyb1
  _root_.DuplexSpongeFS.KeyLemma.Hyb0Hyb1
variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {trace : QueryLog (duplexSpongeOracle StmtIn U)}
omit [DecidableEq StmtIn] [DecidableEq U] in
/-- On a good trace, a materialized cache path from an anchored capacity consists of
forward-first edges. An earlier inverse origin would collide with that capacity anchor. -/
theorem RateOnlySourcePath.squeezeWalk
    (hE : ¬ BadEventDS.E trace)
    {start state : CanonicalSpongeState U} {rates : List (Vector U (SpongeSize.R U))}
    (hpath : RateOnlySourcePath trace start rates state)
    (hstart : Hyb0Hyb1.CapAnchored trace start.capacitySegment) :
    SqueezeWalk trace start rates.length state ∧
      Hyb0Hyb1.CapAnchored trace state.capacitySegment := by
  induction hpath with
  | nil => exact ⟨.refl _, hstart⟩
  | snoc path entry ih =>
    have hff := Hyb0Hyb1.permutationForwardFirst_of_capAnchored hE ih.2 (Or.inl entry)
    exact ⟨by simpa using ih.1.step hff,
      Hyb0Hyb1.capAnchored_of_permutationForwardFirst hff⟩

end DuplexSpongeFS.KeyLemma

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS DuplexSpongeFS.Hyb0Hyb1
noncomputable section
variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

/-- The pool's pending references start exactly after their drawn prefixes, and no two
references name the same key. -/
structure GhostPoolConsistent
    (pool : BlockPool StmtIn pSpec U δ)
    (st : GhostDS StmtIn pSpec U δ T_H T_P) : Prop where
  /-- A pending reference starts exactly where its key's drawn prefix ends. -/
  pendingUndrawn : ∀ e ∈ st.pendingP, (pool e.tail.key).length = e.tail.nextIdx
  /-- Distinct pending references name distinct keys (one synthesis per key). -/
  pendingKeysNodup : (st.pendingP.map (fun e => e.tail.key)).Nodup

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, Fintype (pSpec.Message i)]
  [VCVCompatible StmtIn] [VCVCompatible U] in
/-- Nothing drawn, nothing pending. -/
theorem ghostPoolConsistent_empty_default :
    GhostPoolConsistent (BlockPool.empty (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))
      (default : GhostDS StmtIn pSpec U δ T_H T_P) where
  pendingUndrawn := by intro e he; exact absurd he (by simp)
  pendingKeysNodup := by simp

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS DuplexSpongeFS.Hyb0Hyb1
noncomputable section
variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
omit [VCVCompatible StmtIn]

local notation "DS" => GhostDS StmtIn pSpec U δ T_H T_P
local notation "GS" => GhostState oSpec StmtIn pSpec U δ T_H T_P
local notation "Key" => GKey StmtIn pSpec U δ
local notation "Pool" => BlockPool StmtIn pSpec U δ
local notation "Entry" => GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)
local notation "Tail" => GhostTail StmtIn pSpec U δ
local notation "keyOf" => backtrackOutputGKey (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)

/-- The trace records the synthesis of key `κ`: a forward query at `start` that missed the
forward table and whose `BackTrack` output lies in the codec image with key `κ`. -/
def BirthRecorded (trace : QueryLog (duplexSpongeOracle StmtIn U)) (κ : Key) : Prop :=
  ∃ (old : DS) (start answer : CanonicalSpongeState U)
      (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      (later : QueryLog (duplexSpongeOracle StmtIn U)),
    trace = old.trace ++ (⟨dsPermQuery start, answer⟩ :: later) ∧
    old.trΔ.MirrorsQueryLog old.trace ∧
    backTrackFwd (δ := δ) (pSpec := pSpec) old.trace old.trΔ old.h_inv start
      (old.trace.length + 1) = .some out ∧
    d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true ∧
    TraceTableOps.inlu old.trΔ.p start = none ∧ keyOf out = κ

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [VCVCompatible StmtIn] [VCVCompatible U] in
lemma BirthRecorded.append {trace : QueryLog (duplexSpongeOracle StmtIn U)} {κ : Key}
    (h : BirthRecorded (T_H := T_H) (T_P := T_P) trace κ)
    (later : QueryLog (duplexSpongeOracle StmtIn U)) :
    BirthRecorded (T_H := T_H) (T_P := T_P) (trace ++ later) κ := by
  obtain ⟨old, start, answer, out, post, rfl, hm, hb, hi, hl, hk⟩ := h
  exact ⟨old, start, answer, out, post ++ later, by simp [List.append_assoc], hm, hb, hi, hl, hk⟩

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [VCVCompatible StmtIn] [VCVCompatible U] in
lemma BirthRecorded.source {trace : QueryLog (duplexSpongeOracle StmtIn U)} {κ : Key}
    (h : BirthRecorded (T_H := T_H) (T_P := T_P) trace κ) :
    ∃ start out, keyOf out = κ ∧ RecordedSourceFiring T_H T_P out trace start := by
  obtain ⟨old, start, answer, out, post, ht, hm, hb, -, -, hk⟩ := h
  exact ⟨start, out, hk, old.trace, answer, post, ht, old.trΔ, old.h_inv,
    ForwardFirstCover.of_mirrorsQueryLog hm, hb⟩

/-- `frontier` is reached from a recorded source firing of key `κ` by a rate-only path of `idx`
steps. -/
def BirthJourney (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (κ : Key) (idx : ℕ) (frontier : CanonicalSpongeState U) : Prop :=
  ∃ (start : CanonicalSpongeState U)
      (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      (rates : List (Vector U (SpongeSize.R U))),
    keyOf out = κ ∧ RecordedSourceFiring T_H T_P out trace start ∧
      RateOnlySourcePath trace start rates frontier ∧ rates.length = idx

omit [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [VCVCompatible StmtIn] [VCVCompatible U] in
lemma BirthJourney.append {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {κ : Key} {idx : ℕ} {frontier : CanonicalSpongeState U}
    (h : BirthJourney (T_H := T_H) (T_P := T_P) trace κ idx frontier)
    (post : QueryLog (duplexSpongeOracle StmtIn U)) :
    BirthJourney (T_H := T_H) (T_P := T_P) (trace ++ post) κ idx frontier := by
  obtain ⟨start, out, rates, hk, hb, hp, hn⟩ := h
  exact ⟨start, out, rates, hk, hb.append post,
    hp.mono (List.subset_append_left _ _), hn⟩

omit [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [VCVCompatible StmtIn] [VCVCompatible U] in
lemma BirthJourney.advance {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {κ : Key} {idx : ℕ} {frontier : CanonicalSpongeState U}
    (h : BirthJourney (T_H := T_H) (T_P := T_P) trace κ idx frontier)
    (answer : CanonicalSpongeState U) :
    BirthJourney (T_H := T_H) (T_P := T_P)
      (trace ++ [⟨dsPermQuery frontier, answer⟩]) κ (idx + 1) answer := by
  obtain ⟨start, out, rates, hk, hb, hp, hn⟩ := h
  exact ⟨start, out, rates ++ [answer.rateSegment], hk, hb.append _, hp.append_edge _,
    by simp only [List.length_append, List.length_singleton, hn]⟩

/-- The birth/delivery ledger: every drawn key has a recorded birth, and every pending reference
has a drawn key, a positive index, the exact remaining budget and a journey to its frontier. -/
def BirthDeliveryLedger (pool : Pool) (st : DS) : Prop :=
  (∀ κ, pool κ ≠ [] → BirthRecorded (T_H := T_H) (T_P := T_P) st.trace κ) ∧
    ∀ e ∈ st.pendingP,
      pool e.tail.key ≠ [] ∧ 0 < e.tail.nextIdx ∧
      e.tail.nextIdx + e.tail.remaining + 1 = blockCount (U := U) (δ := δ) e.tail.key ∧
      BirthJourney (T_H := T_H) (T_P := T_P) st.trace e.tail.key e.tail.nextIdx e.stateIn

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [VCVCompatible StmtIn] [VCVCompatible U] in
lemma BirthDeliveryLedger.init :
    BirthDeliveryLedger (T_H := T_H) (T_P := T_P) (BlockPool.empty : Pool) (default : DS) := by
  constructor
  · intro κ h; exact (h rfl).elim
  · intro e h; exact (List.not_mem_nil h).elim

omit [VCVCompatible StmtIn] [∀ i, Fintype (pSpec.Message i)]
  [∀ i, DecidableEq (pSpec.Message i)] [DecidableEq StmtIn] [DecidableEq U] in
/-- On the support of a block draw, every key's prefix is extended, only `κ` changes, and `κ`
becomes nonempty. -/
lemma draw_support {κ : Key} {j : ℕ} {pool : Pool}
    {bp : Vector U (SpongeSize.R U) × Pool} (h : bp ∈ support ((BlockPool.draw κ j).run pool)) :
    (∀ k, pool k <+: bp.2 k) ∧ bp.2 κ ≠ [] ∧
      (∀ k, k ≠ κ → bp.2 k = pool k) := by
  rw [BlockPool.draw_eq, StateT.run_bind] at h
  obtain ⟨p, hp, h⟩ := (mem_support_bind_iff _ _ _).mp h
  have heq := (mem_support_pure_iff _ _).mp h
  subst heq
  refine ⟨fun k => BlockPool.extend_run_isPrefix hp k, ?_,
    fun k hk => BlockPool.extend_run_apply_of_ne hp hk⟩
  intro hnil
  have hlen := BlockPool.extend_run_length hp
  rw [BlockPool.extend_run_apply_self hp] at hnil
  rw [hnil] at hlen
  simp only [List.length_nil] at hlen
  omega

/-- The pool and pending-cache effect of one ghost step needed by the ledger: no delivery, a
pending-tail pop, or a synthesis. -/
def DeliveryFace (st : DS) (s : GS)
    (event : Sigma (duplexSpongeOracle StmtIn U)) (next : DS) (pool : Pool) : Prop :=
  (next.pendingP = st.pendingP ∧ pool = s.pool ∧
    ∀ input output, event = ⟨dsPermQuery input, output⟩ →
      popGhostTailByInput st.pendingP input = none) ∨
  (∃ (input output : CanonicalSpongeState U) (tail : Tail) (rest : List Entry)
      (bp : Vector U (SpongeSize.R U) × Pool),
    event = ⟨dsPermQuery input, output⟩ ∧
      popGhostTailByInput st.pendingP input = some (tail, rest) ∧
      bp ∈ support ((BlockPool.draw tail.key tail.nextIdx).run s.pool) ∧
      pool = bp.2 ∧ output.rateSegment = bp.1 ∧
      next.pendingP = match tail.advance? with
        | none => rest
        | some successor => GhostCacheEntry.mk output successor :: rest) ∨
  (∃ (input output : CanonicalSpongeState U)
      (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      (bp : Vector U (SpongeSize.R U) × Pool),
    event = ⟨dsPermQuery input, output⟩ ∧
      popGhostTailByInput st.pendingP input = none ∧
      backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv input
        (st.trace.length + 1) = .some out ∧
      d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true ∧
      TraceTableOps.inlu st.trΔ.p input = none ∧
      0 < blockCount (U := U) (δ := δ) (keyOf out) ∧
      bp ∈ support ((BlockPool.draw (keyOf out) 0).run s.pool) ∧
      pool = bp.2 ∧ output.rateSegment = bp.1 ∧
      next.pendingP = match ghostTailOfCount? (keyOf out) 1
          (blockCount (U := U) (δ := δ) (keyOf out) - 1) with
        | none => st.pendingP
        | some tail => st.pendingP ++ [GhostCacheEntry.mk output tail])

omit [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
lemma DeliveryFace.pop (sIn : CanonicalSpongeState U) (tail : Tail) (rest : List Entry)
    (st : DS) (s : GS) (hp : popGhostTailByInput st.pendingP sIn = some (tail, rest))
    {z : CanonicalSpongeState U × GS} (hz : z ∈ support (ghostPop sIn tail rest st s))
    {next : DS} (hn : z.2.ds = some next) :
    next.trace = st.trace ++ [⟨dsPermQuery sIn, z.1⟩] ∧
      DeliveryFace st s ⟨dsPermQuery sIn, z.1⟩ next z.2.pool := by
  rw [ghostPop] at hz
  obtain ⟨bp, hbp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨cap, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have heq := (mem_support_pure_iff _ _).mp hz
  subst heq
  cases Option.some.inj hn
  refine ⟨rfl, Or.inr (Or.inl ⟨sIn, _, tail, rest, bp, rfl, hp, hbp, rfl,
    d2sSynthesisState_rateSegment _ _, ?_⟩)⟩
  rfl

omit [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
lemma DeliveryFace.synthesis (sIn : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (st : DS) (s : GS)
    (hb : backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv sIn
      (st.trace.length + 1) = .some out)
    (hi : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (hl : TraceTableOps.inlu st.trΔ.p sIn = none)
    (hpop : popGhostTailByInput st.pendingP sIn = none)
    {z : CanonicalSpongeState U × GS}
    (hz : z ∈ support (ghostSynthesis sIn (keyOf out) st (s.logKey (keyOf out))))
    {next : DS} (hn : z.2.ds = some next) :
    next.trace = st.trace ++ [⟨dsPermQuery sIn, z.1⟩] ∧
      DeliveryFace st s ⟨dsPermQuery sIn, z.1⟩ next z.2.pool := by
  rw [ghostSynthesis] at hz
  split at hz
  · have heq := (mem_support_pure_iff _ _).mp hz
    subst heq
    simp [GhostState.abort] at hn
  · rename_i hcount
    obtain ⟨bp, hbp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨cap, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have heq := (mem_support_pure_iff _ _).mp hz
    subst heq
    cases Option.some.inj hn
    exact ⟨rfl, Or.inr (Or.inr ⟨sIn, _, out, bp, rfl, hpop, hb, hi, hl,
      Nat.pos_of_ne_zero hcount, hbp, rfl, d2sSynthesisState_rateSegment _ _, rfl⟩)⟩

omit [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
lemma DeliveryFace.static (st next : DS) (s : GS) (pool : Pool)
    (event : Sigma (duplexSpongeOracle StmtIn U))
    (hp : next.pendingP = st.pendingP) (hpool : pool = s.pool)
    (hpop : ∀ input output, event = ⟨dsPermQuery input, output⟩ →
      popGhostTailByInput st.pendingP input = none) :
    DeliveryFace st s event next pool := Or.inl ⟨hp, hpool, hpop⟩

omit [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
lemma DeliveryFace.static_hash (st next : DS) (s : GS) (pool : Pool)
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U))
    (hp : next.pendingP = st.pendingP) (hpool : pool = s.pool) :
    DeliveryFace st s ⟨dsHashQuery stmt, cap⟩ next pool := by
  apply DeliveryFace.static st next s pool _ hp hpool
  intro input output heq
  have hq := congrArg Sigma.fst heq
  simp [dsHashQuery, dsPermQuery] at hq

omit [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
lemma DeliveryFace.static_inverse (st next : DS) (s : GS) (pool : Pool)
    (query answer : CanonicalSpongeState U)
    (hp : next.pendingP = st.pendingP) (hpool : pool = s.pool) :
    DeliveryFace st s ⟨dsPermInvQuery query, answer⟩ next pool := by
  apply DeliveryFace.static st next s pool _ hp hpool
  intro input output heq
  have hq := congrArg Sigma.fst heq
  simp [dsPermInvQuery, dsPermQuery] at hq

omit [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
lemma DeliveryFace.static_forward (st next : DS) (s : GS) (pool : Pool)
    (query answer : CanonicalSpongeState U)
    (hp : next.pendingP = st.pendingP) (hpool : pool = s.pool)
    (hnopop : popGhostTailByInput st.pendingP query = none) :
    DeliveryFace st s ⟨dsPermQuery query, answer⟩ next pool := by
  apply DeliveryFace.static st next s pool _ hp hpool
  intro input output heq
  have hq := congrArg Sigma.fst heq
  have hi : query = input := Sum.inl.inj (Sum.inr.inj hq)
  simpa only [← hi] using hnopop

omit [∀ i, DecidableEq (pSpec.Message i)] in
lemma deliveryFace_of_support (impl : QueryImpl oSpec ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain) (st : DS) (s : GS)
    (hds : s.ds = some st) {z : (duplexSpongeOracle StmtIn U).Range q × GS}
    (hz : z ∈ support ((ghostImpl impl (.inr q)).run s)) {next : DS}
    (hn : z.2.ds = some next) :
    next.trace = st.trace ++ [⟨q, z.1⟩] ∧ DeliveryFace st s ⟨q, z.1⟩ next z.2.pool := by
  classical
  rw [ghostImpl_dsSlot impl st s q hds] at hz
  rcases q with x | input | output
  · simp only [ghostDSStep, ghostHash] at hz
    split at hz
    all_goals
      simp at hz
      aesop (add simp [GhostState.setDS]) (add safe apply DeliveryFace.static_hash)
  · simp only [ghostDSStep] at hz
    cases hp : popGhostTailByInput st.pendingP input with
    | some selected =>
      obtain ⟨tail, rest⟩ := selected
      rw [ghostForward, hp, ghostNoResult, hp] at hz
      exact DeliveryFace.pop input tail rest st s hp hz hn
    | none =>
      rw [ghostForward, hp] at hz
      cases hb : backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv input
          (st.trace.length + 1) with
      | err =>
        rw [hb] at hz
        simp only [mem_support_pure_iff] at hz
        subst hz
        simp [GhostState.abort] at hn
      | noResult =>
        rw [hb, ghostNoResult, hp] at hz
        split at hz
        all_goals
          simp at hz
          aesop (add simp [GhostState.setDS]) (add safe apply DeliveryFace.static_forward)
      | some out =>
        simp only [hb, ghostBacktrackSome] at hz
        split at hz
        · rename_i hi
          cases hl : TraceTableOps.inlu st.trΔ.p input with
          | none =>
            rw [hl] at hz
            exact DeliveryFace.synthesis input out st s hb hi hl hp hz hn
          | some answer =>
            rw [hl] at hz
            simp only [mem_support_pure_iff] at hz
            aesop (add simp [GhostState.setDS, GhostState.logKey])
              (add safe apply DeliveryFace.static_forward)
        · split at hz
          all_goals
            simp at hz
            aesop (add simp [GhostState.setDS]) (add safe apply DeliveryFace.static_forward)
  · simp only [ghostDSStep, ghostPermInv] at hz
    split at hz
    all_goals
      simp at hz
      aesop (add simp [GhostState.setDS]) (add safe apply DeliveryFace.static_inverse)

omit [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
lemma BirthDeliveryLedger.of_face (st next : DS) (s : GS) (pool : Pool)
    (event : Sigma (duplexSpongeOracle StmtIn U))
    (h : BirthDeliveryLedger (T_H := T_H) (T_P := T_P) s.pool st)
    (hm : st.trΔ.MirrorsQueryLog st.trace)
    (ht : next.trace = st.trace ++ [event]) (hf : DeliveryFace st s event next pool) :
    BirthDeliveryLedger (T_H := T_H) (T_P := T_P) pool next := by
  have transport : ∀ (κ : Key), BirthRecorded (T_H := T_H) (T_P := T_P) st.trace κ →
      BirthRecorded (T_H := T_H) (T_P := T_P) next.trace κ := by
    intro κ hb; rw [ht]; exact hb.append [event]
  have journey : ∀ (κ : Key) (idx : ℕ) (frontier : CanonicalSpongeState U),
      BirthJourney (T_H := T_H) (T_P := T_P) st.trace κ idx frontier →
      BirthJourney (T_H := T_H) (T_P := T_P) next.trace κ idx frontier := by
    intro κ idx frontier hj; rw [ht]; exact hj.append [event]
  rcases hf with ⟨hp, rfl, -⟩ | hpop | hsynth
  · refine ⟨fun κ hk => transport κ (h.1 κ hk), ?_⟩
    intro e he
    obtain ⟨hn, hi, hx, hj⟩ := h.2 e (hp ▸ he)
    exact ⟨hn, hi, hx, journey _ _ _ hj⟩
  · obtain ⟨input, output, tail, rest, bp, rfl, hpop, hbp, rfl, -, hp⟩ := hpop
    obtain ⟨entry, he, hinput, htail⟩ :=
      popGhostTailByInput_some_mem st.pendingP input tail rest hpop
    obtain ⟨hnon, hpos, hbudget, hj⟩ := h.2 entry he
    rw [htail] at hnon hpos hbudget hj
    rw [hinput] at hj
    have hb := h.1 tail.key hnon
    obtain ⟨hmono, hnon', hother⟩ := draw_support hbp
    refine ⟨?_, ?_⟩
    · intro κ hk
      by_cases hkey : κ = tail.key
      · subst κ; exact transport _ hb
      · exact transport _ (h.1 κ (by rwa [hother κ hkey] at hk))
    · rw [hp]
      apply forall_pending_advance
      · intro e he
        obtain ⟨hn, hi, hx, hj⟩ := h.2 e
          (popGhostTailByInput_rest_subset st.pendingP input tail rest hpop e he)
        refine ⟨?_, hi, hx, journey _ _ _ hj⟩
        intro hnil
        have hlen := (hmono e.tail.key).length_le
        have hpos := List.length_pos_of_ne_nil hn
        rw [hnil] at hlen
        simp only [List.length_nil] at hlen
        omega
      · intro successor ha
        obtain ⟨hk, hi, hr⟩ := GhostTail.advance?_spec ha
        change bp.2 successor.key ≠ [] ∧ 0 < successor.nextIdx ∧
          successor.nextIdx + successor.remaining + 1 = blockCount (U := U) (δ := δ) successor.key ∧
          BirthJourney (T_H := T_H) (T_P := T_P) next.trace successor.key successor.nextIdx output
        rw [hk, hi]
        refine ⟨hnon', by omega, by omega, ?_⟩
        rw [ht]
        exact hj.advance output
  · obtain ⟨input, output, out, bp, rfl, -, hb, himg, hl, -, hbp, rfl, -, hp⟩ := hsynth
    obtain ⟨hmono, hnon, hother⟩ := draw_support hbp
    have hborn : BirthRecorded (T_H := T_H) (T_P := T_P) next.trace (keyOf out) :=
      ⟨st, input, output, out, [], ht, hm, hb, himg, hl, rfl⟩
    refine ⟨?_, ?_⟩
    · intro κ hk
      by_cases hkey : κ = keyOf out
      · subst κ; exact hborn
      · exact transport _ (h.1 κ (by rwa [hother κ hkey] at hk))
    · rw [hp]
      apply forall_pending_counted
      · intro e he
        obtain ⟨hn, hi, hx, hj⟩ := h.2 e he
        refine ⟨?_, hi, hx, journey _ _ _ hj⟩
        intro hnil
        have hlen := (hmono e.tail.key).length_le
        have hpos := List.length_pos_of_ne_nil hn
        rw [hnil] at hlen
        simp only [List.length_nil] at hlen
        omega
      · intro tail ha
        obtain ⟨hk, hi, hr⟩ := ghostTailOfCount?_spec ha
        change bp.2 tail.key ≠ [] ∧ 0 < tail.nextIdx ∧
          tail.nextIdx + tail.remaining + 1 = blockCount (U := U) (δ := δ) tail.key ∧
          BirthJourney (T_H := T_H) (T_P := T_P) next.trace tail.key tail.nextIdx output
        rw [hk, hi]
        refine ⟨hnon, by omega, by omega, ?_⟩
        rw [ht]
        exact ⟨input, out, [output.rateSegment], rfl,
          RecordedSourceFiring.of_query st.trace st.trΔ st.h_inv
            (ForwardFirstCover.of_mirrorsQueryLog hm) input output out hb,
          RateOnlySourcePath.nil.append_edge output, rfl⟩

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [VCVCompatible StmtIn] [VCVCompatible U] in
/-- On a clean trace, a key about to be synthesized has no drawn blocks: no key is synthesized
twice. -/
lemma BirthDeliveryLedger.synthesis_empty (hnd : NondegenerateRounds pSpec)
    (pool : Pool) (st : DS) (h : BirthDeliveryLedger (T_H := T_H) (T_P := T_P) pool st)
    (hm : st.trΔ.MirrorsQueryLog st.trace) (hgood : ¬ E st.trace)
    (hhash : HashLogFunctional st.trace) (input : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hb : backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv input
      (st.trace.length + 1) = .some out)
    (hl : TraceTableOps.inlu st.trΔ.p input = none) : pool (keyOf out) = [] := by
  by_contra hnon
  obtain ⟨start, oldOut, hk, hs⟩ := (h.1 _ hnon).source
  have hout : oldOut = out := by
    rcases oldOut with ⟨i, stmt, salt, msgs⟩
    rcases out with ⟨i', stmt', salt', msgs'⟩
    simp only [backtrackOutputGKey, Sigma.mk.injEq] at hk
    obtain ⟨rfl, hrest⟩ := hk
    have heq : (stmt, salt, msgs) = (stmt', salt', msgs') := eq_of_heq hrest
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    rfl
  subst oldOut
  have hstart : start = input := backTrackFwd_some_state_unique' hnd hgood hhash
    (hs.reconstruct st.trΔ st.h_inv (ForwardFirstCover.of_mirrorsQueryLog hm) hgood) hb
  subst start
  obtain ⟨pre, answer, post, ht, -⟩ := hs
  have hmem : (⟨dsPermQuery input, answer⟩ : Sigma
      (duplexSpongeOracle StmtIn U)) ∈ st.trace := by rw [ht]; simp
  have hl' := inlu_p_eq_some_of_not_E st.trace st.trΔ hgood st.h_inv
    ((hm.2 input answer).mp (Or.inl hmem))
  rw [hl] at hl'
  contradiction

/-- **The `tr_∇` a ghost face installs** after answering `q` with `r`: the set-semantic insertion
of `q`'s normalized pair; both permutation directions feed the same `p` table. -/
def nablaAfter (trΔ : TraceNabla T_H T_P StmtIn U)
    (q : (duplexSpongeOracle StmtIn U).Domain) :
    (duplexSpongeOracle StmtIn U).Range q → TraceNabla T_H T_P StmtIn U :=
  match q with
  | dsHashQuery x => fun cap => { trΔ with h := TraceTableOps.insert trΔ.h x cap }
  | dsPermQuery sIn => fun sOut => { trΔ with p := TraceTableOps.insert trΔ.p sIn sOut }
  | dsPermInvQuery sOut => fun sIn => { trΔ with p := TraceTableOps.insert trΔ.p sIn sOut }

omit [VCVCompatible StmtIn] [VCVCompatible U] in
/-- At a hash hit the insertion is a no-op. -/
lemma nablaAfter_hash_of_inlu (trΔ : TraceNabla T_H T_P StmtIn U) (x : StmtIn)
    {cap : Vector U (SpongeSize.C U)} (h : TraceTableOps.inlu trΔ.h x = some cap) :
    nablaAfter (T_P := T_P) trΔ (dsHashQuery x) cap = trΔ := by
  change ({ trΔ with h := TraceTableOps.insert trΔ.h x cap } : TraceNabla T_H T_P StmtIn U) = trΔ
  rw [TraceTableOps.insert_eq_self_of_mem _ _ _ (TraceTableOps.mem_entries_of_inlu_eq_some h)]

omit [VCVCompatible StmtIn] [VCVCompatible U] in
/-- At a forward-table hit the insertion is a no-op. -/
lemma nablaAfter_perm_of_inlu (trΔ : TraceNabla T_H T_P StmtIn U)
    {sIn sOut : CanonicalSpongeState U} (h : TraceTableOps.inlu trΔ.p sIn = some sOut) :
    nablaAfter (T_H := T_H) trΔ (dsPermQuery sIn) sOut = trΔ := by
  change ({ trΔ with p := TraceTableOps.insert trΔ.p sIn sOut } : TraceNabla T_H T_P StmtIn U) = trΔ
  rw [TraceTableOps.insert_eq_self_of_mem _ _ _ (TraceTableOps.mem_entries_of_inlu_eq_some h)]

omit [VCVCompatible StmtIn] [VCVCompatible U] in
/-- At an inverse-table hit the insertion is a no-op. -/
lemma nablaAfter_permInv_of_outlu (trΔ : TraceNabla T_H T_P StmtIn U)
    {sIn sOut : CanonicalSpongeState U} (h : TraceTableOps.outlu trΔ.p sOut = some sIn) :
    nablaAfter (T_H := T_H) trΔ (dsPermInvQuery sOut) sIn = trΔ := by
  change ({ trΔ with p := TraceTableOps.insert trΔ.p sIn sOut } : TraceNabla T_H T_P StmtIn U) = trΔ
  rw [TraceTableOps.insert_eq_self_of_mem _ _ _ (TraceTableOps.mem_entries_of_outlu_eq_some h)]

omit [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
/-- The live native step appends its answered occurrence and inserts its normalized pair. -/
lemma tables_of_support (impl : QueryImpl oSpec ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain) (st : DS) (s : GS)
    (hds : s.ds = some st) {z : (duplexSpongeOracle StmtIn U).Range q × GS}
    (hz : z ∈ support ((ghostImpl impl (.inr q)).run s)) {next : DS}
    (hn : z.2.ds = some next) :
    next.trace = st.trace ++ [⟨q, z.1⟩] ∧ next.trΔ = nablaAfter st.trΔ q z.1 := by
  classical
  rw [ghostImpl_dsSlot impl st s q hds] at hz
  rcases q with x | sIn | sOut
  all_goals
    simp only [ghostDSStep, ghostHash, ghostPermInv, ghostForward, ghostNoResult,
      ghostBacktrackSome, ghostPop, ghostSynthesis] at hz
    repeat' first
      | solve | simp [GhostState.setDS, GhostState.abort] at hz hn ⊢
      | split at hz
    all_goals aesop (add simp [GhostState.setDS, GhostState.abort,
      nablaAfter_hash_of_inlu, nablaAfter_perm_of_inlu, nablaAfter_permInv_of_outlu])

omit [∀ i, DecidableEq (pSpec.Message i)] in
lemma mirror_of_support (impl : QueryImpl oSpec ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain) (st : DS) (s : GS)
    (hm : st.trΔ.MirrorsQueryLog st.trace) (hds : s.ds = some st)
    {z : (duplexSpongeOracle StmtIn U).Range q × GS}
    (hz : z ∈ support ((ghostImpl impl (.inr q)).run s)) {next : DS}
    (hn : z.2.ds = some next) : next.trΔ.MirrorsQueryLog next.trace := by
  obtain ⟨ht, hn⟩ := tables_of_support impl q st s hds hz hn
  rw [ht, hn]
  rcases q with x | input | output
  · exact TraceNabla.MirrorsQueryLog_append_hash_insert hm x z.1
  · exact TraceNabla.MirrorsQueryLog_append_perm_insert hm input z.1
  · exact TraceNabla.MirrorsQueryLog_append_perm_inv_insert hm z.1 output

/-- The ghost states reachable from `ghostInit` by supported `ghostImpl` steps (aborts included)
and phase changes. -/
inductive GhostReachable : GS → Prop
  | init : GhostReachable ghostInit
  | step {s : GS} (hs : GhostReachable s) (impl : QueryImpl oSpec ProbComp)
      (q : (oSpec + duplexSpongeOracle StmtIn U).Domain)
      (z : (oSpec + duplexSpongeOracle StmtIn U).Range q × GS)
      (hz : z ∈ support ((ghostImpl impl q).run s)) : GhostReachable z.2
  | phase {s : GS} (hs : GhostReachable s) (ph : SourceTag) : GhostReachable { s with phase := ph }

omit [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
/-- Induction over reachable states for an invariant of the `D2SQuery` state, pool and logged
keys: it suffices to check the initial state and live duplex-sponge steps. -/
lemma GhostReachable.observed_invariant
    (invariant : Option DS → Pool → List Key → Prop)
    (initial : invariant (some default) BlockPool.empty [])
    (closed : ∀ (impl : QueryImpl oSpec ProbComp) (st : DS) (s : GS),
      s.ds = some st → GhostReachable s → invariant s.ds s.pool s.loggedKeys →
      ∀ (q : (duplexSpongeOracle StmtIn U).Domain)
        (z : (duplexSpongeOracle StmtIn U).Range q × GS),
        z ∈ support ((ghostImpl impl (.inr q)).run s) →
          invariant z.2.ds z.2.pool z.2.loggedKeys)
    {s : GS} (history : GhostReachable s) : invariant s.ds s.pool s.loggedKeys := by
  induction history with
  | init => exact initial
  | phase hs ph ih => exact ih
  | @step s hs impl q z hz ih =>
    rcases q with qa | qd
    · rw [ghostImpl_ambient impl s qa] at hz
      obtain ⟨answer, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have heq := (mem_support_pure_iff _ _).mp hz
      subst heq
      split
      · simpa only [GhostState.loggedKeys, GhostState.logAmbient,
          List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          List.append_nil] using ih
      · exact ih
    · cases hds : s.ds with
      | none =>
        rw [ghostImpl_dsSlot_abort impl s qd hds] at hz
        have heq := (mem_support_pure_iff _ _).mp hz
        subst heq
        exact ih
      | some st => exact closed impl st s hds hs ih qd z hz

omit [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
/-- Induction over reachable states for an invariant of a live `D2SQuery` state and its pool: it
suffices to check the initial state and live duplex-sponge steps. -/
lemma GhostReachable.native_invariant
    (invariant : DS → Pool → Prop)
    (initial : invariant default BlockPool.empty)
    (closed : ∀ (impl : QueryImpl oSpec ProbComp) (st : DS) (s : GS),
      s.ds = some st → GhostReachable s → invariant st s.pool →
      ∀ (q : (duplexSpongeOracle StmtIn U).Domain)
        (z : (duplexSpongeOracle StmtIn U).Range q × GS),
        z ∈ support ((ghostImpl impl (.inr q)).run s) →
        ∀ next, z.2.ds = some next → invariant next z.2.pool)
    {s : GS} (history : GhostReachable s) :
    ∀ st, s.ds = some st → invariant st s.pool := by
  apply history.observed_invariant
    (fun ds pool _ => ∀ st, ds = some st → invariant st pool) ?_ ?_
  · intro st hst
    cases Option.some.inj hst
    exact initial
  · intro impl st s hds hs ih q z hz next hn
    exact closed impl st s hds hs (ih st hds) q z hz next hn

omit [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
lemma native_hash_compatible (impl : QueryImpl oSpec ProbComp)
    (st : DS) (s : GS) (hds : s.ds = some st) (stmt : StmtIn)
    {z : Vector U (SpongeSize.C U) × GS}
    (hz : z ∈ support ((ghostImpl impl (.inr (dsHashQuery stmt))).run s)) :
    ∀ cap, TraceTableOps.inlu st.trΔ.h stmt = some cap → z.1 = cap := by
  intro cap hcap
  rw [ghostImpl_hash_hit impl st s stmt cap hds hcap, mem_support_pure_iff] at hz
  cases hz
  rfl

omit [SpongeSize U] in
/-- Set-semantic insertion preserves duplicate-freeness of the public enumeration: either the
pair is present and the table is unchanged, or it is absent and becomes a new element. -/
lemma TraceTableOps.entries_insert_nodup {T K V : Type} [DecidableEq K] [DecidableEq V]
    [LawfulTraceTable T K V] (t : T) (k : K) (v : V)
    (h : (TraceTableOps.entries t).Nodup) :
    (TraceTableOps.entries (TraceTableOps.insert t k v)).Nodup := by
  classical
  by_cases hmem : (k, v) ∈ TraceTableOps.entries t
  · rw [TraceTableOps.insert_eq_self_of_mem t k v hmem]; exact h
  · rw [TraceTableOps.insert_eq_add_of_not_mem t k v hmem, TraceTableOps.entries_nodup_iff,
      LawfulTraceTable.toMultiSet_add, Multiset.nodup_cons]
    refine ⟨fun hc => hmem ?_, (TraceTableOps.entries_nodup_iff t).1 h⟩
    exact (TraceTableOps.mem_entries_iff_mem_toMultiSet t (k, v)).2 hc

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- On a reachable live state, `tr_∇` mirrors the trace as a normalized subindex and the hash log
is functional. -/
lemma GhostReachable.table_invariants {s : GS}
    (history : GhostReachable s) :
    ∀ st, s.ds = some st → st.trΔ.MirrorsQueryLog st.trace ∧
      st.trΔ.IsNormalizedSubindex st.trace ∧ HashLogFunctional st.trace := by
  apply history.native_invariant (fun st _ => st.trΔ.MirrorsQueryLog st.trace ∧
    st.trΔ.IsNormalizedSubindex st.trace ∧ HashLogFunctional st.trace)
  · exact ⟨TraceNabla.MirrorsQueryLog_empty_nil,
      ⟨TraceNabla.IsSubsetOfQueryLog_empty_nil, entries_empty_nodup, entries_empty_nodup⟩,
      by intro _ _ _ h; simp at h⟩
  · intro impl st s hds _ hi q z hz next hn
    obtain ⟨hmir, hnorm, hfun⟩ := hi
    obtain ⟨ht, hnabla⟩ := tables_of_support impl q st s hds hz hn
    refine ⟨mirror_of_support impl q st s hmir hds hz hn, ⟨next.h_inv, ?_, ?_⟩, ?_⟩
    · rw [hnabla]
      rcases q with stmt | input | output
      · exact TraceTableOps.entries_insert_nodup _ _ _ hnorm.hash_nodup
      · exact hnorm.hash_nodup
      · exact hnorm.hash_nodup
    · rw [hnabla]
      rcases q with stmt | input | output
      · exact hnorm.permutation_nodup
      · exact TraceTableOps.entries_insert_nodup _ _ _ hnorm.permutation_nodup
      · exact TraceTableOps.entries_insert_nodup _ _ _ hnorm.permutation_nodup
    · rw [ht]
      apply hfun.append_singleton
      intro stmt cap cap' hmem heq
      have hl : TraceTableOps.inlu st.trΔ.h stmt = some cap := by
        refine (LawfulTraceTable.inlu_eq_some _ _ _).mpr ⟨?_, ?_⟩
        · exact (TraceTableOps.mem_entries_iff_mem_toMultiSet st.trΔ.h (stmt, cap)).1
            ((hmir.1 stmt cap).1 hmem)
        · intro w hw
          exact hfun stmt w cap
            ((hmir.1 stmt w).2 ((TraceTableOps.mem_entries_iff_mem_toMultiSet _ _).2 hw)) hmem
      cases heq
      exact (native_hash_compatible impl st s hds stmt hz cap hl).symm

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- On a reachable live state, `tr_∇` mirrors the trace and the birth/delivery ledger holds. -/
lemma GhostReachable.ledger {s : GS} (hs : GhostReachable s) :
    ∀ st, s.ds = some st → st.trΔ.MirrorsQueryLog st.trace ∧
      BirthDeliveryLedger (T_H := T_H) (T_P := T_P) s.pool st := by
  apply hs.native_invariant (fun st pool => st.trΔ.MirrorsQueryLog st.trace ∧
    BirthDeliveryLedger (T_H := T_H) (T_P := T_P) pool st)
  · exact ⟨TraceNabla.MirrorsQueryLog_empty_nil, BirthDeliveryLedger.init⟩
  · intro impl st s hds _ hi q z hz next hn
    obtain ⟨hm, hledger⟩ := hi
    obtain ⟨ht, hf⟩ := deliveryFace_of_support impl q st s hds hz hn
    exact ⟨mirror_of_support impl q st s hm hds hz hn,
      hledger.of_face st next s z.2.pool ⟨q, z.1⟩ hm ht hf⟩

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **Key anchoring.**  On a clean reachable state, every drawn key is the `BackTrack` output
key at some input already in the forward table. -/
lemma GhostReachable.key_anchored {s : GS} (hs : GhostReachable s)
    (st : DS) (hds : s.ds = some st) (hgood : ¬ E st.trace) (κ : Key)
    (hnon : s.pool κ ≠ []) :
    ∃ (start : CanonicalSpongeState U) (depth : ℕ)
      (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)),
      backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv start depth = .some out ∧
      keyOf out = κ ∧ TraceTableOps.inlu st.trΔ.p start ≠ none := by
  obtain ⟨hm, hl⟩ := hs.ledger st hds
  obtain ⟨start, out, hk, hsource⟩ := (hl.1 κ hnon).source
  refine ⟨start, st.trace.length + 1, out,
    hsource.reconstruct st.trΔ st.h_inv (ForwardFirstCover.of_mirrorsQueryLog hm) hgood, hk, ?_⟩
  obtain ⟨pre, answer, post, ht, -⟩ := hsource
  have hmem : (⟨dsPermQuery start, answer⟩ : Sigma
      (duplexSpongeOracle StmtIn U)) ∈ st.trace := by rw [ht]; simp
  have hlookup := inlu_p_eq_some_of_not_E st.trace st.trΔ hgood st.h_inv
    ((hm.2 start answer).mp (Or.inl hmem))
  rw [hlookup]
  simp

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **Pending walk.**  On a clean reachable state, every pending reference's input is reached by
a squeeze walk of `nextIdx` steps from the end of an honest scan of exact-fit length. -/
lemma GhostReachable.pending_walk {s : GS} (hs : GhostReachable s)
    (st : DS) (hds : s.ds = some st) (hgood : ¬ E st.trace)
    (e : Entry) (he : e ∈ st.pendingP) :
    ∃ (stmt : StmtIn) (start : CanonicalSpongeState U)
      (rem : List (CanonicalSpongeState U × CanonicalSpongeState U)),
      HonestScanPrefix (forwardIndexNabla st.trace st.trΔ) stmt rem start ∧
      rem.length + 1 = exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) e.tail.key.1 ∧
      SqueezeWalk st.trace start e.tail.nextIdx e.stateIn := by
  obtain ⟨hm, hl⟩ := hs.ledger st hds
  obtain ⟨-, -, -, start, out, rates, hk, hb, hp, hn⟩ := hl.2 e he
  have hbt := hb.reconstruct st.trΔ st.h_inv (ForwardFirstCover.of_mirrorsQueryLog hm) hgood
  obtain ⟨stmt, rem, hscan, hfit⟩ :=
    exactFitBlocks_of_backTrackFwd_some hgood st.h_inv (Nat.lt_succ_self _) hbt
  have hround : out.roundIdx = e.tail.key.1 := congrArg Sigma.fst hk
  refine ⟨stmt, start, rem, hscan, ?_, ?_⟩
  · simpa only [hround] using hfit
  · simpa only [hn] using (hp.squeezeWalk hgood hb.capAnchored).1

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- On a clean reachable state, `BackTrack` at the input of a pending reference returns
`noResult`. -/
lemma GhostReachable.pending_noResult {s : GS} (hs : GhostReachable s)
    (st : DS) (hds : s.ds = some st) (hgood : ¬ E st.trace)
    (hnd : NondegenerateRounds pSpec) (input : CanonicalSpongeState U)
    (tail : Tail) (rest : List Entry)
    (hpop : popGhostTailByInput st.pendingP input = some (tail, rest)) :
    backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv input
      (st.trace.length + 1) = .noResult := by
  obtain ⟨hm, hl⟩ := hs.ledger st hds
  obtain ⟨e, he, hin, htail⟩ := popGhostTailByInput_some_mem st.pendingP input tail rest hpop
  obtain ⟨-, hpos, hbudget, -⟩ := hl.2 e he
  obtain ⟨stmt, start, rem, hscan, hfit, hwalk⟩ := hs.pending_walk st hds hgood e he
  have hbound : e.tail.nextIdx < blockCount (U := U) (δ := δ) e.tail.key := by omega
  have hmid := hasMidSqueezeChain_of_squeezeWalk hnd hgood
    (ForwardFirstCover.of_mirrorsQueryLog hm) hscan hfit hwalk hpos
    (squeezeCalls_of_blockCount hnd e.tail.key hbound)
  rw [hin] at hmid
  exact backTrackFwd_eq_noResult_of_hasMidSqueezeChain hnd hgood st.h_inv hmid (by omega)

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [VCVCompatible StmtIn] [VCVCompatible U] in
/-- On a clean trace, a firing at an input already queried in a prefix is a firing on that
prefix. -/
lemma firing_on_prefix
    {pre post : QueryLog (duplexSpongeOracle StmtIn U)}
    (hgood : ¬ E (pre ++ post)) {input answer : CanonicalSpongeState U}
    (hentry : (⟨dsPermQuery input, answer⟩ : Sigma
      (duplexSpongeOracle StmtIn U)) ∈ pre)
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (hf : IsFiring (T_H := T_H) (T_P := T_P) (pre ++ post) input out) :
    IsFiring (T_H := T_H) (T_P := T_P) pre input out := by
  have hpregood := not_E_prefix hgood
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hentry
  simp only [List.append_assoc, List.cons_append] at hgood hf
  have eqfull : backTrackFwdStd (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec)
      (before ++ (⟨dsPermQuery input, answer⟩ :: (after ++ post))) input =
      backTrackFwdStd (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) before input :=
    backTrackFwd_prefix_stable hgood (forwardFirstCover_ofQueryLogForwardOnly _)
      (forwardFirstCover_ofQueryLogForwardOnly _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  have eqpre : backTrackFwdStd (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec)
      (before ++ (⟨dsPermQuery input, answer⟩ :: after)) input =
      backTrackFwdStd (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) before input :=
    backTrackFwd_prefix_stable hpregood (forwardFirstCover_ofQueryLogForwardOnly _)
      (forwardFirstCover_ofQueryLogForwardOnly _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  exact ⟨⟨answer, hentry⟩, eqpre.trans (eqfull.symm.trans hf.2.1), hf.2.2⟩

omit [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
lemma DeliveryFace.pool_mono {st next : DS} {s : GS} {pool : Pool}
    {event : Sigma (duplexSpongeOracle StmtIn U)}
    (hf : DeliveryFace st s event next pool) (κ : Key) : s.pool κ <+: pool κ := by
  rcases hf with ⟨-, rfl, -⟩ | ⟨input, output, tail, rest, bp, -, -, hb, rfl, -, -⟩ |
      ⟨input, output, out, bp, -, -, -, -, -, -, hb, rfl, -, -⟩
  · rfl
  · exact (draw_support hb).1 κ
  · exact (draw_support hb).1 κ

omit [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
lemma synthesis_pool_nonempty (input : CanonicalSpongeState U) (κ : Key) (st : DS) (s : GS)
    {z : CanonicalSpongeState U × GS} (hz : z ∈ support (ghostSynthesis input κ st s))
    {next : DS} (hn : z.2.ds = some next) : z.2.pool κ ≠ [] := by
  rw [ghostSynthesis] at hz
  split at hz
  · have heq := (mem_support_pure_iff _ _).mp hz
    subst heq
    simp [GhostState.abort] at hn
  · obtain ⟨bp, hb, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨cap, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have heq := (mem_support_pure_iff _ _).mp hz
    subst heq
    exact (draw_support hb).2.1

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- On a clean reachable state, the key of every firing has drawn blocks. -/
lemma GhostReachable.firing_nonempty {s : GS} (hs : GhostReachable s)
    (hnd : NondegenerateRounds pSpec) :
    ∀ (st : DS), s.ds = some st → ¬ E st.trace →
      ∀ (input : CanonicalSpongeState U)
        (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)),
        IsFiring (T_H := T_H) (T_P := T_P) st.trace input out → s.pool (keyOf out) ≠ [] := by
  refine hs.native_invariant
    (fun st pool => ¬ E st.trace → ∀ input out,
      IsFiring (T_H := T_H) (T_P := T_P) st.trace input out → pool (keyOf out) ≠ []) ?_ ?_
  · intro hgood input out hf
    obtain ⟨answer, ha⟩ := hf.1
    exact (List.not_mem_nil ha).elim
  · intro impl st s hds hs ih qd z hz next hn hgood input out hf
    have hpreGood : ¬ E st.trace := by
      intro he
      exact hgood ((ghostBad_some_iff next z.2 hn).mp
        (ghostBad_mono impl s (.inr qd) ((ghostBad_some_iff st s hds).mpr he) z hz))
    obtain ⟨hm, hl⟩ := hs.ledger st hds
    obtain ⟨ht, hface⟩ := deliveryFace_of_support impl qd st s hds hz hn
    have hpre : ¬ E (st.trace ++ [⟨qd, z.1⟩]) := ht ▸ hgood
    have old (hentry : ∃ answer, (⟨dsPermQuery input, answer⟩ : Sigma
        (duplexSpongeOracle StmtIn U)) ∈ st.trace) : z.2.pool (keyOf out) ≠ [] := by
      obtain ⟨answer, hentry⟩ := hentry
      have hnold := ih hpreGood input out
        (firing_on_prefix hpre hentry (ht ▸ hf))
      intro hnil
      have hlen := (hface.pool_mono (keyOf out)).length_le
      have hpos := List.length_pos_of_ne_nil hnold
      rw [hnil] at hlen
      simp only [List.length_nil] at hlen
      omega
    by_cases ho : ∃ answer, (⟨dsPermQuery input, answer⟩ : Sigma
        (duplexSpongeOracle StmtIn U)) ∈ st.trace
    · exact old ho
    · obtain ⟨answer, hentry⟩ := hf.1
      rw [ht] at hentry
      rcases List.mem_append.mp hentry with hpast | hlast
      · exact (ho ⟨answer, hpast⟩).elim
      · have hquery : qd = dsPermQuery input :=
          (congrArg Sigma.fst (List.mem_singleton.mp hlast)).symm
        subst qd
        have hb : backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv input
            (st.trace.length + 1) = .some out := by
          exact (backTrackFwd_stdTrace_eq_of_mirrorsQueryLog (post := []) hpre hm
            (Nat.lt_succ_self _) (Nat.lt_succ_self _)).symm.trans (ht ▸ hf.2.1)
        cases hp : popGhostTailByInput st.pendingP input with
        | some selected =>
          obtain ⟨tail, rest⟩ := selected
          have hno := hs.pending_noResult st hds hpreGood hnd input tail rest hp
          rw [hno] at hb
          contradiction
        | none =>
          have hi : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out
              = true := by
            exact (stdTraceInCodecImage_iff_d2sInCodecImagePredicate out).mp hf.2.2
          cases hin : TraceTableOps.inlu st.trΔ.p input with
          | some value =>
            obtain ⟨pre, post, htrace, -⟩ := source_table_hit_origin st.trace st.trΔ
              st.h_inv hm hpreGood input value out hb hin
            exact (ho ⟨value, by rw [htrace]; simp⟩).elim
          | none =>
            rw [ghostImpl_perm_some_miss impl st s input out hds hp hb hi hin] at hz
            exact synthesis_pool_nonempty input (keyOf out) st (s.logKey (keyOf out)) hz hn

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
