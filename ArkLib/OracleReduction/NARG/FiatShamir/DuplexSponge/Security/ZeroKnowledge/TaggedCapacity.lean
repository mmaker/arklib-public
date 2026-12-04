/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.ActualProgramming
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.MixedCapacityBounds
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.ProgrammedSqueeze

/-!
# Concrete capacity budget for the actual adaptive DSFS source

One passive capacity monitor covers the adversarial prefix, salt absorption, and every honest
round. It is the actual mixed hybrid oracle with an extra flag.
The only query-bound premise concerns the adversarial first stage. Honest calls are counted
from the actual prover by `TaggedGame.core_blocks_bound`.

This bounds capacity hits. Showing that every programming failure is either such a hit or a
salt-guessing event is the separate compiler-invariant obligation.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal

namespace DuplexSpongeFS.ZeroKnowledge.TaggedCapacity

open TaggedGame ActualProgramming ProgrammingEndpoints
open OracleComp.PermutationProgramming.KilledProgramming

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut Output U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/-- `VCVCompatible` no longer exposes `SampleableType` by instance search; supply the same
canonical unit sampler as `ProgrammedSqueeze` and `ActualProgramming`. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

omit [VCVCompatible U] [SpongeUnit U] in
/-- The capacity coordinate of the rate/capacity bijection is the actual sponge capacity. -/
theorem stateEquiv_capacity (state : CanonicalSpongeState U) :
    (ProgrammedSqueeze.stateEquiv.symm state).2 = CanonicalSpongeState.capacitySegment state :=
  by apply Vector.toArray_inj.mp; solve_by_elim

/-- Total permutation-call budget: adversarial prefix plus salt and protocol rate blocks. -/
def budget (prefixBudget δ : ℕ) : ℕ :=
  prefixBudget + (δ + (SpongeSize.R U) - 1) / (SpongeSize.R U) +
    TaggedBounds.blockPrefixCost (pSpec := pSpec) (U := U) (Fin.last n)

/-- Run the entire actual first stage and honest argument prover with a passive capacity-hit
flag. -/
def monitoredCore {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    OptionT ProbComp ((adversary.State × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) ×
      Tables (CanonicalSpongeState U) × Bool) :=
  (simulateQ (MixedCapacityBounds.monitoredWithAux CanonicalSpongeState.capacitySegment
    ⟨fun q => liftM (auxiliaryImpl hashTable q)⟩) (core δ P adversary)).run (emptyTables, false)

/-- The actual adaptive DSFS capacity-hit probability is bounded by a quadratic numerator
over the capacity space. Honest calls, salt calls, repeated queries and both directions count. -/
theorem prEvent_monitoredCore_le {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    {prefixBudget : ℕ}
    (hPrefix : IsQueryBoundP adversary.choose (fun q => publicPermutationQuery q = true)
      prefixBudget) :
    Pr{let z ← monitoredCore δ P adversary hashTable}[z.2.2 = true] ≤
      min 1 (((budget (pSpec := pSpec) (U := U) prefixBudget δ) ^ 2 : ℕ) /
        (Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) := by
  have hc : Nonempty (PermutationConditioning.Extensions
      (emptyTables (α := CanonicalSpongeState U)).original) :=
    ⟨⟨Equiv.refl _, by simp [emptyTables]⟩⟩
  have hb := MixedCapacityBounds.probEvent_monitoredWithAux_le
    ⟨fun q => liftM (auxiliaryImpl hashTable q)⟩ ProgrammedSqueeze.stateEquiv.symm
    (core δ P adversary) emptyTables hc
    (budget (pSpec := pSpec) (U := U) prefixBudget δ)
    (budget (pSpec := pSpec) (U := U) prefixBudget δ)
    (by
      have h := core_blocks_bound δ P adversary hPrefix
      apply (isQueryBoundP_congr_pred (fun q => by
        cases q <;> exact Iff.rfl)).mp h)
    (by simp [Tables.combined, emptyTables, budget])
  have hcap : (fun state : CanonicalSpongeState U =>
      (ProgrammedSqueeze.stateEquiv.symm state).2) = CanonicalSpongeState.capacitySegment :=
    funext stateEquiv_capacity
  rw [hcap] at hb
  have hcard : Fintype.card (Vector U (SpongeSize.C U)) = Fintype.card U ^ (SpongeSize.C U) := by
    rw [Fintype.card_congr Equiv.rootVectorEquivFin, Fintype.card_fun, Fintype.card_fin]
  exact le_min (prEvent_le_one _) (by
    simpa only [monitoredCore, hcard, Nat.cast_pow, two_mul, Nat.add_sub_cancel, pow_two] using hb)

end DuplexSpongeFS.ZeroKnowledge.TaggedCapacity
