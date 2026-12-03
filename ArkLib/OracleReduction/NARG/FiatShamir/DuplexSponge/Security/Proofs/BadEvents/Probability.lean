/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents

/-!
# Probabilistic analysis of the duplex-sponge bad event `E` [CO25, Lemma 5.8]

`BadEvents.lean` defines the trace-only bad event `E := capacitySegmentDup ∨ E_func` (Def 5.7;
`capacitySegmentDup` is the paper's `E_h ∨ E_p ∨ E_{p⁻¹}`), where each component is an
existential `∃ j : Fin (getBaseTrace tr).length, …` over the deduped base trace `tr̄`.  The hybrid
collision analysis refactors `E` into a **per-index** family and applies a union bound over
`Finset.range T`.

This file provides that scaffolding:

- **Per-index predicates** `E_h_at` / `E_p_at` / `E_pinv_at` / `E_func_at` / `E_at` — the body
  of the corresponding `BadEvents.lean` predicate with the outer `∃ j` stripped and `j : ℕ`
  carrying an explicit `j < length` proof.
- **Refactor lemmas** `E_h_iff_exists_at` … and `E_iff_exists_E_at` — `E tr ↔ ∃ j, E_at tr j`.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

open scoped ENNReal

namespace DuplexSpongeFS

namespace BadEventDS

open DuplexSpongeFS.DSTraceStorage

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U]

variable (trace : QueryLog (duplexSpongeOracle StmtIn U))

/-! ## Per-index bad-event predicates (outer `∃ j` stripped) -/

section PerIndexPredicates

/-- Per-index form of `E_h` (`capacitySegmentDupHash`) at base-trace position `j`. -/
def E_h_at (j : ℕ) : Prop :=
  let baseTrace := getBaseTrace trace
  ∃ hj : j < baseTrace.length, ∃ capSeg : Vector U (SpongeSize.C U),
    (∃ stmt : StmtIn, baseTrace[j] = ⟨.inl stmt, capSeg⟩) ∧
    isDuplicatedPriorCapacity baseTrace ⟨j, hj⟩ capSeg

/-- Base-trace form of `E_h_at`.  Keeping the base trace as an ordinary explicit argument makes
it possible to transport a first-bad hash classification through a base-trace equality without
rewriting a dependent `Fin` index in the surrounding D2S state. -/
def E_h_atOnBase
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U)) (j : ℕ) : Prop :=
  ∃ hj : j < baseTrace.length, ∃ capSeg : Vector U (SpongeSize.C U),
    (∃ stmt : StmtIn, baseTrace[j] = ⟨.inl stmt, capSeg⟩) ∧
    isDuplicatedPriorCapacity baseTrace ⟨j, hj⟩ capSeg

/-- Per-index form of `E_p` (`capacitySegmentDupPerm`) at base-trace position `j`. -/
def E_p_at (j : ℕ) : Prop :=
  let baseTrace := getBaseTrace trace
  ∃ hj : j < baseTrace.length, ∃ capSeg : Vector U (SpongeSize.C U),
    (∃ stateIn stateOut, baseTrace[j] = ⟨.inr <| .inl stateIn, stateOut⟩ ∧
      stateOut.capacitySegment = capSeg) ∧
    isDuplicatedPriorCapacity baseTrace ⟨j, hj⟩ capSeg

/-- Explicit-base-trace form of the permutation capacity event. -/
def E_p_atOnBase
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U)) (j : ℕ) : Prop :=
  ∃ hj : j < baseTrace.length, ∃ capSeg : Vector U (SpongeSize.C U),
    (∃ stateIn stateOut, baseTrace[j] = ⟨.inr <| .inl stateIn, stateOut⟩ ∧
      stateOut.capacitySegment = capSeg) ∧
    isDuplicatedPriorCapacity baseTrace ⟨j, hj⟩ capSeg

/-- Per-index form of `E_pinv` (`capacitySegmentDupPermInv`) at base-trace position `j`. -/
def E_pinv_at (j : ℕ) : Prop :=
  let baseTrace := getBaseTrace trace
  ∃ hj : j < baseTrace.length, ∃ capSeg : Vector U (SpongeSize.C U),
    (∃ stateOut stateIn, baseTrace[j] = ⟨.inr <| .inr stateOut, stateIn⟩ ∧
      stateIn.capacitySegment = capSeg) ∧
    isDuplicatedPriorCapacity baseTrace ⟨j, hj⟩ capSeg

/-- Explicit-base-trace form of the inverse-permutation capacity event. -/
def E_pinv_atOnBase
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U)) (j : ℕ) : Prop :=
  ∃ hj : j < baseTrace.length, ∃ capSeg : Vector U (SpongeSize.C U),
    (∃ stateOut stateIn, baseTrace[j] = ⟨.inr <| .inr stateOut, stateIn⟩ ∧
      stateIn.capacitySegment = capSeg) ∧
    isDuplicatedPriorCapacity baseTrace ⟨j, hj⟩ capSeg

/-- Per-index form of the revised specification's single capacity event.  This is exactly the
union of the three paper-facing query-kind classifications, not a new bad event. -/
def E_cap_at (j : ℕ) : Prop :=
  E_h_at trace j ∨ E_p_at trace j ∨ E_pinv_at trace j

/-- Explicit-base-trace form of the canonical capacity event.  It is the same three paper
classes, packaged so the first-bad argument can rewrite an entire base trace atomically. -/
def E_cap_atOnBase
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U)) (j : ℕ) : Prop :=
  E_h_atOnBase baseTrace j ∨ E_p_atOnBase baseTrace j ∨ E_pinv_atOnBase baseTrace j

omit [SpongeUnit U] in
/-- `E_cap_at` is definitionally its explicit-base-trace form. -/
lemma E_cap_at_iff_E_cap_atOnBase (j : ℕ) :
    E_cap_at trace j ↔ E_cap_atOnBase (getBaseTrace trace) j := Iff.rfl

omit [SpongeUnit U] in
/-- The three query-kind presentations of the capacity event all test the returned answer's
capacity. This characterization permits one classification argument for any base entry. -/
lemma E_cap_atOnBase_iff_answerCap
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (j : Fin baseTrace.length) :
    E_cap_atOnBase baseTrace j.val ↔
      isDuplicatedPriorCapacity baseTrace j (answerCap baseTrace[j]) := by
  constructor
  · rintro (⟨hj, cap, ⟨stmt, hentry⟩, hdup⟩ |
      ⟨hj, cap, ⟨sIn, sOut, hentry, hcap⟩, hdup⟩ |
      ⟨hj, cap, ⟨sOut, sIn, hentry, hcap⟩, hdup⟩)
    · change baseTrace[j] = _ at hentry
      simpa only [hentry, answerCap] using hdup
    · change baseTrace[j] = _ at hentry
      simpa only [hentry, answerCap, hcap] using hdup
    · change baseTrace[j] = _ at hentry
      simpa only [hentry, answerCap, hcap] using hdup
  · intro hdup
    generalize hentry : baseTrace[j] = entry at hdup
    rcases entry with ⟨stmt | state | state, answer⟩
    · exact Or.inl ⟨j.isLt, answer, ⟨stmt, hentry⟩, hdup⟩
    · exact Or.inr (Or.inl ⟨j.isLt, answer.capacitySegment,
        ⟨state, answer, hentry, rfl⟩, hdup⟩)
    · exact Or.inr (Or.inr ⟨j.isLt, answer.capacitySegment,
        ⟨state, answer, hentry, rfl⟩, hdup⟩)

omit [SpongeUnit U] in
/-- A forward base entry whose returned capacity meets the common duplicate-capacity predicate is
immediately a canonical `E_cap` witness at that entry.  This is the final deterministic bridge
from a materialized rate-only cache occurrence to the Lemma 5.8 event. -/
lemma E_cap_at_of_perm_at_isDuplicatedPriorCapacity
    {j : Fin (getBaseTrace trace).length}
    {sIn sOut : CanonicalSpongeState U}
    (hentry : (getBaseTrace trace)[j] = ⟨.inr (.inl sIn), sOut⟩)
    (hdup : isDuplicatedPriorCapacity (getBaseTrace trace) j sOut.capacitySegment) :
    E_cap_at trace j.val := by
  exact Or.inr (Or.inl ⟨j.isLt, sOut.capacitySegment, ⟨sIn, sOut, hentry, rfl⟩, hdup⟩)

omit [SpongeUnit U] in
/-- Conversely, at a position known to be a forward entry, the canonical capacity event can
only be its `E_p` alternative.  This extracts the common duplicate-capacity predicate used by
the rate-only cache-tail charge. -/
lemma isDuplicatedPriorCapacity_of_E_cap_at_perm
    {j : Fin (getBaseTrace trace).length}
    {sIn sOut : CanonicalSpongeState U}
    (hentry : (getBaseTrace trace)[j] = ⟨.inr (.inl sIn), sOut⟩)
    (hcap : E_cap_at trace j.val) :
    isDuplicatedPriorCapacity (getBaseTrace trace) j sOut.capacitySegment := by
  simpa only [hentry, answerCap] using
    (E_cap_atOnBase_iff_answerCap (getBaseTrace trace) j).mp hcap

/-- Per-index form of `E_func` at base-trace position `j`. -/
def E_func_at (j : ℕ) : Prop :=
  let baseTrace := getBaseTrace trace
  ∃ hj : j < baseTrace.length, ∃ stateIn stateOut : CanonicalSpongeState U,
    (baseTrace[j] = ⟨.inr <| .inl stateIn, stateOut⟩ ∧
      ∃ j' < (⟨j, hj⟩ : Fin baseTrace.length),
        (∃ stateOut1 : CanonicalSpongeState U,
          baseTrace[j'] = ⟨.inr <| .inl stateIn, stateOut1⟩ ∧ stateOut1 ≠ stateOut) ∨
        (∃ stateOut2 : CanonicalSpongeState U,
          baseTrace[j'] = ⟨.inr <| .inr stateOut2, stateIn⟩ ∧ stateOut2 ≠ stateOut)) ∨
    (baseTrace[j] = ⟨.inr <| .inr stateOut, stateIn⟩ ∧
      ∃ j' < (⟨j, hj⟩ : Fin baseTrace.length),
        (∃ stateIn1 : CanonicalSpongeState U,
          baseTrace[j'] = ⟨.inr <| .inr stateOut, stateIn1⟩ ∧ stateIn1 ≠ stateIn) ∨
        (∃ stateIn2 : CanonicalSpongeState U,
          baseTrace[j'] = ⟨.inr <| .inl stateIn2, stateOut⟩ ∧ stateIn2 ≠ stateIn))

/-- Per-index combined bad event: `E_h_at ∨ E_p_at ∨ E_pinv_at ∨ E_func_at` at position `j`. -/
def E_at (j : ℕ) : Prop :=
  E_h_at trace j ∨ E_p_at trace j ∨ E_pinv_at trace j ∨ E_func_at trace j

/-- No canonical bad-event component occurs at any strict earlier base index.  This is the
deferred-decision prefix condition used by first-bad probability arguments.  Keeping it named
separates the stable prefix information from the fresh event at index `j`, whose output capacity is
precisely what gets re-randomized in the sponge permutation proofs. -/
def NoPriorBadAt (j : ℕ) : Prop :=
  ∀ j' < j, ¬ E_at trace j'

/-- The earliest index at which any canonical bad-event component fires.  This is the
first-witness refinement needed for the bidirectional `E_func` analysis: a backward clause can
only appear after an earlier capacity-duplication witness in the sigma experiment. -/
def E_first_at (j : ℕ) : Prop :=
  E_at trace j ∧ NoPriorBadAt trace j

end PerIndexPredicates

/-! ## Refactor: `E ↔ ∃ j, E_at` -/

section TraceEventDecomposition

omit [SpongeUnit U] in
/-- A per-index bad event fires only at a valid base-trace index. -/
lemma E_at_lt_length {j : ℕ} (h : E_at trace j) : j < (getBaseTrace trace).length := by
  rcases h with h | h | h | h
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.1

omit [SpongeUnit U] in
lemma E_h_iff_exists_at : E_h trace ↔ ∃ j, E_h_at trace j := by
  unfold E_h capacitySegmentDupHash E_h_at
  rw [Fin.exists_iff]; simp only [Fin.getElem_fin]

omit [SpongeUnit U] in
lemma E_p_iff_exists_at : E_p trace ↔ ∃ j, E_p_at trace j := by
  unfold E_p capacitySegmentDupPerm E_p_at
  rw [Fin.exists_iff]; simp only [Fin.getElem_fin]

omit [SpongeUnit U] in
lemma E_pinv_iff_exists_at : E_pinv trace ↔ ∃ j, E_pinv_at trace j := by
  unfold E_pinv capacitySegmentDupPermInv E_pinv_at
  rw [Fin.exists_iff]; simp only [Fin.getElem_fin]

omit [SpongeUnit U] in
lemma E_func_iff_exists_at : E_func trace ↔ ∃ j, E_func_at trace j := by
  unfold E_func E_func_at
  rw [Fin.exists_iff]; simp only [Fin.getElem_fin]

omit [SpongeUnit U] in
/-- **Decomposition refactor.** The trace-only bad event `E` is the pointwise disjunction of the
per-index events over all base-trace positions. -/
lemma E_iff_exists_E_at : E trace ↔ ∃ j, E_at trace j := by
  change ((E_h trace ∨ E_p trace ∨ E_pinv trace) ∨ E_func trace) ↔ _
  simp only [E_h_iff_exists_at, E_p_iff_exists_at, E_pinv_iff_exists_at,
    E_func_iff_exists_at, E_at, exists_or, or_assoc]

omit [SpongeUnit U] in
/-- **First-witness decomposition.** `E` holds iff it has an earliest per-index witness. -/
lemma E_iff_exists_E_first_at : E trace ↔ ∃ j, E_first_at trace j := by
  classical
  constructor
  · intro hE
    obtain ⟨j, hj⟩ := (E_iff_exists_E_at trace).mp hE
    let hExists : ∃ i, E_at trace i := ⟨j, hj⟩
    refine ⟨Nat.find hExists, Nat.find_spec hExists, ?_⟩
    intro j' hj' hj'E
    exact (Nat.not_lt_of_ge (Nat.find_min' hExists hj'E)) hj'
  · rintro ⟨j, hj, _⟩
    exact (E_iff_exists_E_at trace).mpr ⟨j, hj⟩

end TraceEventDecomposition

/-! ## Union bound: `Pr[E] ≤ ∑_{j < T} Pr[E_at · j]`

Both stated generically over an experiment `exp : ProbComp α` and a base-trace extraction
`f : α → QueryLog (…)`.  For Lemma 5.8's combined trace `tr_P̃ ‖ tr_V` take
`f := fun tr => tr.1 ++ tr.2`. -/
section TraceEventUnionBound

variable {α : Type}

end TraceEventUnionBound

/-- `|Σ|^c` as an `ℝ≥0∞`, the common denominator of the collision bounds. -/
noncomputable abbrev capacitySpaceSize [Fintype U] : ℝ≥0∞ :=
  (Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)

end BadEventDS

end DuplexSpongeFS
