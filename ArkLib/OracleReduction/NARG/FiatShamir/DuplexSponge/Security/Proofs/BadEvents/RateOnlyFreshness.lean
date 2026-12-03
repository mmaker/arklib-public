/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.EvalDist.EvalDistEq

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.Probability
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.CapacityMarginal
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.D2SRateOnlyCache
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Bounds
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyStackBase
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyCachePop

/-!
# Fresh-capacity atoms for the rate-only cache

This module proves only the probability fact used at a rate-only cache consumption:
once a prefix-fixed forbidden capacity set has at most `N` elements, the capacity materialized
with a cached rate block hits it with probability at most `N / |Σ|^c`.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal

namespace DuplexSpongeFS.BadEventDS

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

section UniformVector

variable {α : Type}

/-- The same bound after interpreting the private unit slots of the D2S bridge as independent
uniform field elements.  It is shared by fresh hash answers and lazy cache materializations. -/
lemma probEvent_simulateQ_rateOnlyVector_mem_le
    {κ : Type} [SpongeUnit α] [SpongeSize α] [VCVCompatible α]
    [SampleableType α]
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := α) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ α : ProbComp α))
    (m : ℕ) (S : Finset (Vector α m)) (N : ℕ) (hS : S.card ≤ N) :
    Pr{let z ← simulateQ impl
        (rateOnlyD2SVerifierMessageIidVector (U := α) verifierMessageSpec m)}[z ∈ S]
      ≤ (N : ℝ≥0∞) / ((Fintype.card α : ℝ≥0∞) ^ m) := by
  rw [(evalDistEq_iff_evalDist_eq.mpr
    (evalDist_simulateQ_rateOnlyD2SVerifierMessageIidVector (U := α)
      verifierMessageSpec impl hunit m)).prEvent_eq, prEvent_uniformSample_vector_mem]
  gcongr

end UniformVector

/-! ## Capacity marginal of a fresh full state

Ordinary forward and inverse D2S misses sample a full permutation state rather than a capacity
block.  Their Lemma 5.8 charge nevertheless concerns only the capacity suffix.  This transport
keeps that finite-fiber calculation in one reusable lemma; the rate-only cache-hit branch above
continues to use its simpler direct-capacity sampler. -/

section UniformState

variable {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]

/-- A full state drawn from the private D2S unit sampler has a capacity suffix that hits any
fixed finite target of cardinality at most `N` with probability at most `N / |Σ|^c`.

The underlying fiber-counting argument is reused here solely as the marginal law for the
ordinary fresh-state branches. -/
lemma probEvent_simulateQ_rateOnlyState_capacity_mem_le
    {κ : Type} [SampleableType U]
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (S : Finset (Vector U (SpongeSize.C U))) (N : ℕ) (hS : S.card ≤ N) :
    Pr{let state ← simulateQ impl
        (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec (SpongeSize.N U))}[
      CanonicalSpongeState.capacitySegment state ∈ S]
      ≤ (N : ℝ≥0∞) / ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) := by
  rw [(evalDistEq_iff_evalDist_eq.mpr
    (evalDist_simulateQ_rateOnlyD2SVerifierMessageIidVector (U := U)
      verifierMessageSpec impl hunit _)).prEvent_eq]
  exact prEvent_uniformSample_state_capacity_mem_le (U := U) S N hS

end UniformState

section MaterializedRateOnlyOutput

variable {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]

/-- The same cache-hit freshness budget at the actual private sampler used after the D2S bridge.
Only the interpretation of the private unit slot is assumed; verifier message answers are irrelevant
to this capacity-only sampler. -/
lemma probEvent_simulateQ_rateOnlyMaterializedOutput_mem_le
    {κ : Type}
    [SampleableType U]
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (S : Finset (Vector U (SpongeSize.C U)))
    (N : ℕ)
    (hS : S.card ≤ N) :
    Pr{let capacity ← simulateQ impl
        (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec (SpongeSize.C U))}[
      (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).1.capacitySegment ∈ S]
      ≤ (N : ℝ≥0∞) / ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) := by
  simp only [materializePoppedRateOnlyTail_fst_capacitySegment]
  exact probEvent_simulateQ_rateOnlyVector_mem_le verifierMessageSpec impl hunit
    (SpongeSize.C U) S N hS

end MaterializedRateOnlyOutput

/-! ## Prefix-fixed capacity targets

At a base-trace index `j`, a new forward output capacity can collide with an earlier answer
capacity, or with an input capacity at an earlier-or-current permutation entry.  This finite set
is determined entirely before the output capacity is sampled.  It is the trace-level target set
instantiated by the first-bad argument at a rate-only cache hit. -/

section PrefixTargets

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]

/-- Capacity values that make the output at base-trace position `j` a potential duplication.
Earlier answer capacities are strict predecessors; permutation-input capacities include `j`
itself, matching `BadEventDS.isDuplicatedPriorCapacity`. -/
def duplicateCapacityTargets
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U)) (j : ℕ) :
    Finset (Vector U (SpongeSize.C U)) :=
  ((baseTrace.take j).map BadEventDS.answerCap).toFinset ∪
    ((baseTrace.take (j + 1)).filterMap BadEventDS.queryCap).toFinset

omit [SpongeUnit U] in
/-- At the next base position, the target ledger gains exactly the current query capacity.
The newly sampled answer is excluded by the strict predecessor cutoff. -/
lemma duplicateCapacityTargets_append
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (entry : Sigma (duplexSpongeOracle StmtIn U)) :
    duplicateCapacityTargets (baseTrace ++ [entry]) baseTrace.length =
      duplicateCapacityTargets baseTrace baseTrace.length ∪
        (BadEventDS.queryCap entry).toFinset := by
  cases hcap : BadEventDS.queryCap entry <;>
    simp [duplicateCapacityTargets, List.take_append, hcap,
      List.take_of_length_le (Nat.le_succ baseTrace.length), Finset.union_assoc]

omit [SpongeUnit U] in
/-- Prefix lengths bound the two finite parts of the forbidden-capacity ledger. -/
lemma duplicateCapacityTargets_card_le_prefix_lengths
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U)) (j : ℕ) :
    (duplicateCapacityTargets baseTrace j).card ≤
      (baseTrace.take j).length + (baseTrace.take (j + 1)).length := by
  unfold duplicateCapacityTargets
  refine (Finset.card_union_le _ _).trans ?_
  apply add_le_add
  · exact (List.toFinset_card_le _).trans (by simp)
  · exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

omit [SpongeUnit U] in
/-- The terminal forbidden set of an already fixed base trace has at most two capacity values
per base entry: each old answer and each old permutation input. -/
lemma duplicateCapacityTargets_terminal_card_le
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U)) :
    (duplicateCapacityTargets baseTrace baseTrace.length).card ≤ 2 * baseTrace.length := by
  simpa [List.length_take, two_mul] using
    duplicateCapacityTargets_card_le_prefix_lengths baseTrace baseTrace.length

omit [SpongeUnit U] in
/-- The target set at position `j` has at most two capacity values per earlier base entry and
one additional current input capacity. -/
lemma duplicateCapacityTargets_card_le
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U)) (j : ℕ) :
    (duplicateCapacityTargets baseTrace j).card ≤ 2 * j + 1 := by
  refine (duplicateCapacityTargets_card_le_prefix_lengths baseTrace j).trans ?_
  simp only [List.length_take]
  omega

omit [SpongeUnit U] in
/-- Every witness used by the formal duplication predicate is contained in the finite target set
chosen before the current output capacity is sampled.  This is the deterministic half of the
rate-only cache-tail first-bad charge. -/
lemma mem_duplicateCapacityTargets_of_isDuplicatedPriorCapacity
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (j : Fin baseTrace.length) (c : Vector U (SpongeSize.C U))
    (hdup : BadEventDS.isDuplicatedPriorCapacity baseTrace j c) :
    c ∈ duplicateCapacityTargets baseTrace j.val := by
  simpa only [duplicateCapacityTargets, Finset.mem_union, List.mem_toFinset] using
    (isDuplicatedPriorCapacity_iff_prefix baseTrace j c).mp hdup

omit [SpongeUnit U] in
/-- A terminal duplicate remains in the prefix-fixed target ledger when only its answer
is replaced. The queried capacity is unchanged, and the new answer is never its own target. -/
private lemma mem_duplicateCapacityTargets_of_terminal_duplicate
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (answer reference : (duplexSpongeOracle StmtIn U).Range q)
    (hdup : isDuplicatedPriorCapacity (baseTrace ++ [⟨q, answer⟩])
      ⟨baseTrace.length, by simp⟩ (answerCap ⟨q, answer⟩)) :
    answerCap ⟨q, answer⟩ ∈
      duplicateCapacityTargets (baseTrace ++ [⟨q, reference⟩]) baseTrace.length := by
  have hmem := mem_duplicateCapacityTargets_of_isDuplicatedPriorCapacity
    (baseTrace ++ [⟨q, answer⟩]) ⟨baseTrace.length, by simp⟩ _ hdup
  have hq : queryCap ⟨q, answer⟩ = queryCap ⟨q, reference⟩ := by
    rcases q with stmt | sIn | sOut <;> rfl
  rw [duplicateCapacityTargets_append] at hmem ⊢
  rwa [hq] at hmem

omit [DecidableEq U] [SpongeUnit U] in
/-- Transport the canonical terminal event through its certified base-trace extension. -/
private lemma isDuplicatedPriorCapacity_of_terminal_E_cap
    (trace baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (entry : Sigma (duplexSpongeOracle StmtIn U))
    (hbase : getBaseTrace trace = baseTrace ++ [entry])
    (hcap : E_cap_at trace baseTrace.length) :
    isDuplicatedPriorCapacity (baseTrace ++ [entry])
      ⟨baseTrace.length, by simp⟩ (answerCap entry) := by
  have h := (E_cap_at_iff_E_cap_atOnBase trace baseTrace.length).mp hcap
  rw [hbase] at h
  simpa using (E_cap_atOnBase_iff_answerCap (baseTrace ++ [entry])
    ⟨baseTrace.length, by simp⟩).mp h

/-- The terminal bad-capacity predicate for one newly sampled hash answer.  Naming it keeps the
first-bad assembly from unfolding a dependent `Fin` witness at every use site. -/
def freshHashTerminalDuplicate
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U)) : Prop :=
  let postTrace : QueryLog (duplexSpongeOracle StmtIn U) :=
    baseTrace ++ [⟨dsHashQuery stmt, cap⟩]
  isDuplicatedPriorCapacity postTrace
    ⟨baseTrace.length, by simp [postTrace]⟩ cap

omit [DecidableEq U] in
/-- **Fresh-hash atom.**  At the next base-trace position, a freshly sampled hash capacity can
meet the duplicate-capacity predicate only by falling in the terminal forbidden set selected
from the preceding base trace.  The exact charge is `2j / |Σ|^c`. -/
lemma probEvent_simulateQ_freshHashTerminalDuplicate_le
    {κ : Type} [VCVCompatible U] [SampleableType U]
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (stmt : StmtIn) :
    Pr{let z ← simulateQ impl
        (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec (SpongeSize.C U))}[
      freshHashTerminalDuplicate baseTrace stmt z]
      ≤ ((2 * baseTrace.length : ℕ) : ℝ≥0∞) /
          ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) := by
  refine le_trans ?_ (probEvent_simulateQ_rateOnlyVector_mem_le
    verifierMessageSpec impl hunit (SpongeSize.C U)
    (duplicateCapacityTargets baseTrace baseTrace.length) (2 * baseTrace.length)
    (duplicateCapacityTargets_terminal_card_le baseTrace))
  apply prEvent_mono
  intro cap hdup
  have hmem := mem_duplicateCapacityTargets_of_terminal_duplicate
    baseTrace (dsHashQuery stmt) cap cap hdup
  simpa [duplicateCapacityTargets_append, queryCap, answerCap, dsHashQuery] using hmem

omit [DecidableEq U] in
/-- The canonical capacity event agrees with the hash-specific terminal predicate at a
certified fresh hash occurrence.  This is the `E_cap` version of the preceding bridge, used by
the shared first-bad induction. -/
lemma hashMiss_E_cap_at_implies_freshHashTerminalDuplicate
    {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type} {δ : Nat}
    {T_H : Type} {T_P : Type}
    [codec : Codec pSpec U]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    [∀ i, VCVCompatible (pSpec.Message i)]
    [DecidableEq StmtIn] [DecidableEq U]
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    [VCVCompatible U]
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hexact : D2SRateOnlyTableExact normal)
    (stmt : StmtIn)
    (hmiss : TraceTableOps.inlu normal.state.trΔ.h stmt = none)
    (cap : Vector U (SpongeSize.C U))
    (hcap : E_cap_at (qsAfterHashMiss normal.state stmt cap).trace
      (getBaseTrace normal.state.trace).length) :
    freshHashTerminalDuplicate (getBaseTrace normal.state.trace) stmt cap := by
  have hnr := hashEntry_not_redundant_of_inlu_eq_none normal hexact stmt cap hmiss
  exact isDuplicatedPriorCapacity_of_terminal_E_cap _ _ ⟨dsHashQuery stmt, cap⟩
    (qsAfterHashMiss_getBaseTrace normal stmt cap hnr) hcap

omit [DecidableEq U] in
/-- The raw hash-miss canonical-capacity atom has its exact paper `2j` bound. -/
lemma probEvent_simulateQ_hashMiss_E_cap_at_le
    {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type} {δ : Nat}
    {T_H : Type} {T_P : Type}
    [codec : Codec pSpec U]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    [∀ i, VCVCompatible (pSpec.Message i)]
    [DecidableEq StmtIn] [DecidableEq U]
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    {κ : Type}
    [VCVCompatible U] [SampleableType U]
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hexact : D2SRateOnlyTableExact normal)
    (stmt : StmtIn)
    (hmiss : TraceTableOps.inlu normal.state.trΔ.h stmt = none) :
    Pr{let cap ← simulateQ impl
        (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec (SpongeSize.C U))}[
      E_cap_at (qsAfterHashMiss normal.state stmt cap).trace
        (getBaseTrace normal.state.trace).length]
      ≤ ((2 * (getBaseTrace normal.state.trace).length : ℕ) : ℝ≥0∞) /
          ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) := by
  refine le_trans ?_ (probEvent_simulateQ_freshHashTerminalDuplicate_le
    verifierMessageSpec impl hunit (getBaseTrace normal.state.trace) stmt)
  apply prEvent_mono
  intro cap hcap
  exact hashMiss_E_cap_at_implies_freshHashTerminalDuplicate
    normal hexact stmt hmiss cap hcap

/-! ## Ordinary fresh permutation atoms

The two ordinary permutation misses sample a complete state.  Their rate coordinates are
irrelevant to a capacity collision, so the state-capacity marginal above gives the same local
`2j+1` charge as a rate-only cache materialization.  These predicates deliberately describe only
the final base entry; raw D2S transition lemmas below will connect them to the executable states.
-/

/-- The terminal duplicate-capacity condition for a newly sampled permutation output. -/
def freshPermTerminalDuplicate
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (sIn sOut : CanonicalSpongeState U) : Prop :=
  let postTrace : QueryLog (duplexSpongeOracle StmtIn U) :=
    baseTrace ++ [⟨dsPermQuery sIn, sOut⟩]
  isDuplicatedPriorCapacity postTrace
    ⟨baseTrace.length, by simp [postTrace]⟩ sOut.capacitySegment

/-- The terminal duplicate-capacity condition for a newly sampled inverse permutation answer. -/
def freshPermInvTerminalDuplicate
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (sOut sIn : CanonicalSpongeState U) : Prop :=
  let postTrace : QueryLog (duplexSpongeOracle StmtIn U) :=
    baseTrace ++ [⟨dsPermInvQuery sOut, sIn⟩]
  isDuplicatedPriorCapacity postTrace
    ⟨baseTrace.length, by simp [postTrace]⟩ sIn.capacitySegment

omit [DecidableEq U] in
/-- A fresh forward state has the exact terminal `2j+1` capacity-duplication charge. -/
lemma probEvent_simulateQ_freshPermTerminalDuplicate_le
    {κ : Type} [VCVCompatible U] [SampleableType U]
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (sIn : CanonicalSpongeState U) :
    Pr{let z ← simulateQ impl
        (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec (SpongeSize.N U))}[
      freshPermTerminalDuplicate baseTrace sIn z]
      ≤ ((2 * baseTrace.length + 1 : ℕ) : ℝ≥0∞) /
          ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) := by
  let skeleton : QueryLog (duplexSpongeOracle StmtIn U) :=
    baseTrace ++ [⟨dsPermQuery sIn, sIn⟩]
  refine le_trans ?_ (probEvent_simulateQ_rateOnlyState_capacity_mem_le
    verifierMessageSpec impl hunit
    (duplicateCapacityTargets skeleton baseTrace.length) (2 * baseTrace.length + 1)
    (by
      simpa [skeleton] using
        duplicateCapacityTargets_card_le skeleton baseTrace.length))
  apply prEvent_mono
  intro (sOut : CanonicalSpongeState U) hdup
  exact mem_duplicateCapacityTargets_of_terminal_duplicate
    baseTrace (dsPermQuery sIn) sOut sIn hdup

omit [DecidableEq U] in
/-- A fresh inverse state has the same terminal `2j+1` capacity-duplication charge. -/
lemma probEvent_simulateQ_freshPermInvTerminalDuplicate_le
    {κ : Type} [VCVCompatible U] [SampleableType U]
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (sOut : CanonicalSpongeState U) :
    Pr{let z ← simulateQ impl
        (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec (SpongeSize.N U))}[
      freshPermInvTerminalDuplicate baseTrace sOut z]
      ≤ ((2 * baseTrace.length + 1 : ℕ) : ℝ≥0∞) /
          ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) := by
  let skeleton : QueryLog (duplexSpongeOracle StmtIn U) :=
    baseTrace ++ [⟨dsPermInvQuery sOut, sOut⟩]
  refine le_trans ?_ (probEvent_simulateQ_rateOnlyState_capacity_mem_le
    verifierMessageSpec impl hunit
    (duplicateCapacityTargets skeleton baseTrace.length) (2 * baseTrace.length + 1)
    (by
      simpa [skeleton] using
        duplicateCapacityTargets_card_le skeleton baseTrace.length))
  apply prEvent_mono
  intro (sIn : CanonicalSpongeState U) hdup
  exact mem_duplicateCapacityTargets_of_terminal_duplicate
    baseTrace (dsPermInvQuery sOut) sIn sOut hdup

omit [DecidableEq U] in
/-- A certified raw forward-table miss exposes exactly the terminal forward predicate. -/
lemma permForwardMiss_E_cap_at_implies_freshPermTerminalDuplicate
    {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type} {δ : Nat}
    {T_H : Type} {T_P : Type}
    [codec : Codec pSpec U]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    [∀ i, VCVCompatible (pSpec.Message i)]
    [DecidableEq StmtIn] [DecidableEq U]
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    [VCVCompatible U]
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hexact : D2SRateOnlyTableExact normal)
    (sIn sOut : CanonicalSpongeState U)
    (hmiss : TraceTableOps.inlu normal.state.trΔ.p sIn = none)
    (hcap : E_cap_at (qsAfterPermForwardFresh normal.state sIn sOut).trace
      (getBaseTrace normal.state.trace).length) :
    freshPermTerminalDuplicate (getBaseTrace normal.state.trace) sIn sOut := by
  have hnr := permForwardEntry_not_redundant_of_inlu_eq_none normal hexact sIn sOut hmiss
  exact isDuplicatedPriorCapacity_of_terminal_E_cap _ _ ⟨dsPermQuery sIn, sOut⟩
    (qsAfterPermForwardFresh_getBaseTrace normal sIn sOut hnr) hcap

omit [DecidableEq U] in
/-- A certified raw inverse-table miss exposes exactly the terminal inverse predicate. -/
lemma permInverseMiss_E_cap_at_implies_freshPermInvTerminalDuplicate
    {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type} {δ : Nat}
    {T_H : Type} {T_P : Type}
    [codec : Codec pSpec U]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    [∀ i, VCVCompatible (pSpec.Message i)]
    [DecidableEq StmtIn] [DecidableEq U]
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    [VCVCompatible U]
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hexact : D2SRateOnlyTableExact normal)
    (sOut sIn : CanonicalSpongeState U)
    (hmiss : TraceTableOps.outlu normal.state.trΔ.p sOut = none)
    (hcap : E_cap_at (qsAfterPermInverseFresh normal.state sOut sIn).trace
      (getBaseTrace normal.state.trace).length) :
    freshPermInvTerminalDuplicate (getBaseTrace normal.state.trace) sOut sIn := by
  have hnr := permInverseEntry_not_redundant_of_outlu_eq_none normal hexact sOut sIn hmiss
  exact isDuplicatedPriorCapacity_of_terminal_E_cap _ _ ⟨dsPermInvQuery sOut, sIn⟩
    (qsAfterPermInverseFresh_getBaseTrace normal sOut sIn hnr) hcap

omit [DecidableEq U] in
/-- The raw forward-miss `E_cap` atom has the paper's `2j+1` bound. -/
lemma probEvent_simulateQ_permForwardMiss_E_cap_at_le
    {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type} {δ : Nat}
    {T_H : Type} {T_P : Type}
    [codec : Codec pSpec U]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    [∀ i, VCVCompatible (pSpec.Message i)]
    [DecidableEq StmtIn] [DecidableEq U]
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    {κ : Type}
    [VCVCompatible U] [SampleableType U]
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hexact : D2SRateOnlyTableExact normal)
    (sIn : CanonicalSpongeState U)
    (hmiss : TraceTableOps.inlu normal.state.trΔ.p sIn = none) :
    Pr{let sOut ← simulateQ impl
        (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec (SpongeSize.N U))}[
      E_cap_at (qsAfterPermForwardFresh normal.state sIn sOut).trace
        (getBaseTrace normal.state.trace).length]
      ≤ ((2 * (getBaseTrace normal.state.trace).length + 1 : ℕ) : ℝ≥0∞) /
          ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) := by
  refine le_trans ?_ (probEvent_simulateQ_freshPermTerminalDuplicate_le
    verifierMessageSpec impl hunit (getBaseTrace normal.state.trace) sIn)
  apply prEvent_mono
  intro sOut hcap
  exact permForwardMiss_E_cap_at_implies_freshPermTerminalDuplicate
    normal hexact sIn sOut hmiss hcap

omit [DecidableEq U] in
/-- A successful codec-image squeeze is a fresh forward occurrence whose *rate* is fixed by the
decoded verifier message and whose capacity is sampled now.  The extra lazy-tail field does not
affect the trace, so its terminal `E_cap` event has exactly the same base-trace interpretation as an
ordinary fresh forward miss. -/
lemma rateOnlyTailCreate_E_cap_at_implies_freshPermTerminalDuplicate
    {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type} {δ : Nat}
    {T_H : Type} {T_P : Type}
    [codec : Codec pSpec U]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    [∀ i, VCVCompatible (pSpec.Message i)]
    [DecidableEq StmtIn] [DecidableEq U]
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    [VCVCompatible U]
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hexact : D2SRateOnlyTableExact normal)
    (sIn : CanonicalSpongeState U)
    (firstRate : Vector U (SpongeSize.R U))
    (capacity : Vector U (SpongeSize.C U))
    (tail : RateOnlyTail (U := U))
    (hmiss : TraceTableOps.inlu normal.state.trΔ.p sIn = none)
    (hcap : E_cap_at
      (qsAfterPermRateOnlyTailCreate normal.state sIn
        (d2sSynthesisState (U := U) firstRate capacity) tail).trace
      (getBaseTrace normal.state.trace).length) :
    freshPermTerminalDuplicate (getBaseTrace normal.state.trace) sIn
      (d2sSynthesisState (U := U) firstRate capacity) := by
  apply permForwardMiss_E_cap_at_implies_freshPermTerminalDuplicate normal hexact
    sIn (d2sSynthesisState (U := U) firstRate capacity) hmiss
  simpa [qsAfterPermForwardFresh, qsAfterPermRateOnlyTailCreate] using hcap

omit [DecidableEq U] in
/-- The capacity sampled at the head of a successful codec-image squeeze has the usual
`2j+1` duplicate-capacity charge.  No capacity for the residual tail is sampled or mentioned
here. -/
lemma probEvent_simulateQ_rateOnlyTailCreate_E_cap_at_le
    {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type} {δ : Nat}
    {T_H : Type} {T_P : Type}
    [codec : Codec pSpec U]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    [∀ i, VCVCompatible (pSpec.Message i)]
    [DecidableEq StmtIn] [DecidableEq U]
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    {κ : Type}
    [VCVCompatible U] [SampleableType U]
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hexact : D2SRateOnlyTableExact normal)
    (sIn : CanonicalSpongeState U)
    (firstRate : Vector U (SpongeSize.R U))
    (tail : RateOnlyTail (U := U))
    (hmiss : TraceTableOps.inlu normal.state.trΔ.p sIn = none) :
    Pr{let capacity ← simulateQ impl
        (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec
          (SpongeSize.C U))}[E_cap_at
      (qsAfterPermRateOnlyTailCreate normal.state sIn
        (d2sSynthesisState (U := U) firstRate capacity) tail).trace
      (getBaseTrace normal.state.trace).length]
      ≤ ((2 * (getBaseTrace normal.state.trace).length + 1 : ℕ) : ℝ≥0∞) /
          ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) := by
  let baseTrace := getBaseTrace normal.state.trace
  let skeleton : QueryLog (duplexSpongeOracle StmtIn U) :=
    baseTrace ++ [⟨dsPermQuery sIn, sIn⟩]
  calc
    Pr{let capacity ← simulateQ impl
        (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec
          (SpongeSize.C U))}[E_cap_at
      (qsAfterPermRateOnlyTailCreate normal.state sIn
        (d2sSynthesisState (U := U) firstRate capacity) tail).trace
      baseTrace.length]
      ≤ Pr{let capacity ← simulateQ impl
               (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec (SpongeSize.C U))}[
          (d2sSynthesisState (U := U) firstRate capacity).capacitySegment ∈
          duplicateCapacityTargets skeleton baseTrace.length] := by
        apply prEvent_mono
        intro capacity hcap
        have hdup := rateOnlyTailCreate_E_cap_at_implies_freshPermTerminalDuplicate
          normal hexact sIn firstRate capacity tail hmiss (by simpa [baseTrace] using hcap)
        exact mem_duplicateCapacityTargets_of_terminal_duplicate baseTrace (dsPermQuery sIn)
          (d2sSynthesisState (U := U) firstRate capacity) sIn hdup
    _ = Pr{let capacity ← simulateQ impl
               (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec (SpongeSize.C U))}[
        capacity ∈ duplicateCapacityTargets skeleton baseTrace.length] := by
        simp only [d2sSynthesisState_capacitySegment]
    _ ≤ ((2 * baseTrace.length + 1 : ℕ) : ℝ≥0∞) /
          ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) :=
      probEvent_simulateQ_rateOnlyVector_mem_le
        verifierMessageSpec impl hunit (SpongeSize.C U)
        (duplicateCapacityTargets skeleton baseTrace.length) (2 * baseTrace.length + 1)
        (by simpa [skeleton] using
          duplicateCapacityTargets_card_le skeleton baseTrace.length)

omit [DecidableEq U] in
/-- The raw inverse-miss `E_cap` atom has the same paper `2j+1` bound. -/
lemma probEvent_simulateQ_permInverseMiss_E_cap_at_le
    {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type} {δ : Nat}
    {T_H : Type} {T_P : Type}
    [codec : Codec pSpec U]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    [∀ i, VCVCompatible (pSpec.Message i)]
    [DecidableEq StmtIn] [DecidableEq U]
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    {κ : Type}
    [VCVCompatible U] [SampleableType U]
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hexact : D2SRateOnlyTableExact normal)
    (sOut : CanonicalSpongeState U)
    (hmiss : TraceTableOps.outlu normal.state.trΔ.p sOut = none) :
    Pr{let sIn ← simulateQ impl
        (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec (SpongeSize.N U))}[
      E_cap_at (qsAfterPermInverseFresh normal.state sOut sIn).trace
        (getBaseTrace normal.state.trace).length]
      ≤ ((2 * (getBaseTrace normal.state.trace).length + 1 : ℕ) : ℝ≥0∞) /
          ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) := by
  refine le_trans ?_ (probEvent_simulateQ_freshPermInvTerminalDuplicate_le
    verifierMessageSpec impl hunit (getBaseTrace normal.state.trace) sOut)
  apply prEvent_mono
  intro sIn hcap
  exact permInverseMiss_E_cap_at_implies_freshPermInvTerminalDuplicate
    normal hexact sOut sIn hmiss hcap

omit [DecidableEq U] in
/-- **Terminal cache-tail atom.**  If a rate-only cache hit appends a new forward base entry,
the probability that its freshly materialized output capacity is a duplicate is at most the usual
`2j+1` budget for the terminal position `j = |baseTrace|`.  The target is fixed before the draw:
the current output is replaced by the dummy state `sIn` solely to name the same input-capacity
target set. -/
lemma probEvent_simulateQ_rateOnlyCache_terminalDuplicateCapacity_le
    {κ : Type}
    [VCVCompatible U] [SampleableType U]
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U))) :
    Pr{let capacity : Vector U (SpongeSize.C U) ← simulateQ impl
        (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec (SpongeSize.C U))}[
      let sOut := materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity |>.1
      let postTrace := baseTrace ++
        [(⟨.inr (.inl sIn), sOut⟩ : Sigma (duplexSpongeOracle StmtIn U))]
      BadEventDS.isDuplicatedPriorCapacity postTrace
        ⟨baseTrace.length, by simp [postTrace]⟩ sOut.capacitySegment]
      ≤ ((2 * baseTrace.length + 1 : ℕ) : ℝ≥0∞) /
          ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) := by
  let skeleton : QueryLog (duplexSpongeOracle StmtIn U) :=
    baseTrace ++ [⟨.inr (.inl sIn), sIn⟩]
  refine le_trans ?_ (probEvent_simulateQ_rateOnlyMaterializedOutput_mem_le
      verifierMessageSpec impl hunit sIn tail cacheTail
      (duplicateCapacityTargets skeleton baseTrace.length) (2 * baseTrace.length + 1)
    (by
        simpa [skeleton] using
          duplicateCapacityTargets_card_le skeleton baseTrace.length))
  apply prEvent_mono
  intro capacity hdup
  exact mem_duplicateCapacityTargets_of_terminal_duplicate baseTrace (dsPermQuery sIn)
    (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).1 sIn hdup

omit [DecidableEq U] in
/-- The raw D2S cache-hit post-state has the same terminal `E_cap` probability as the direct
lazy-capacity atom.  The observer certificate is used only to prove that this concrete raw
occurrence survives into the base trace; after that, the bound is the ordinary `2j+1` charge. -/
lemma probEvent_simulateQ_rateOnlyCacheHit_E_cap_at_le
    {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type} {δ : Nat}
    {T_H : Type} {T_P : Type}
    [codec : Codec pSpec U]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    [∀ i, VCVCompatible (pSpec.Message i)]
    [DecidableEq StmtIn] [DecidableEq U]
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    {κ : Type}
    [VCVCompatible U] [SampleableType U]
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput normal.state.rateCacheP sIn = some (tail, cacheTail)) :
    Pr{let capacity ← simulateQ impl
        (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec
          (SpongeSize.C U))}[E_cap_at
        (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
          normal.state sIn tail cacheTail capacity).trace
        (getBaseTrace normal.state.trace).length]
      ≤ ((2 * (getBaseTrace normal.state.trace).length + 1 : ℕ) : ℝ≥0∞) /
          ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) := by
  refine le_of_eq_of_le (prEvent_congr _ _ _ fun capacity => ?_)
    (probEvent_simulateQ_rateOnlyCache_terminalDuplicateCapacity_le
      verifierMessageSpec impl hunit (getBaseTrace normal.state.trace) sIn tail cacheTail)
  exact KeyLemma.rateOnlyCacheHit_E_cap_at_iff (T_H := T_H) (T_P := T_P)
    normal hcache sIn tail cacheTail hpop capacity

end PrefixTargets

end DuplexSpongeFS.BadEventDS
