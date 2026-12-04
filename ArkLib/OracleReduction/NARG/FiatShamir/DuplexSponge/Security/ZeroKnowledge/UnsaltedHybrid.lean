/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.HybridZeroOne
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.FirstMessageBound

/-!
# First-message entropy in the unsalted zero-knowledge hybrid

The first honest prover message replaces the independent salt in the replay bound. Its marginal
law is bounded before any later transcript is fixed. The existing capacity monitor still charges
all honest sponge calls.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge

variable {n : ℕ} {pSpec : ProtocolSpec (n + 1)} {StmtIn WitIn StmtOut WitOut Output U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/-- Unsalted first-transition error from first-message maximum probability and honest calls. -/
def unsaltedHyb0Hyb1Error (μ : NNReal) (t : ℕ) : ℝ :=
  min 1 ((t : ℝ) * μ +
    ((TaggedCapacity.budget (pSpec := pSpec) (U := U) t 0) ^ 2 : ℕ) /
      (Fintype.card U : ℝ) ^ (SpongeSize.C U))

omit [SpongeUnit U] in
/-- Convert the finite probability estimate to the real-valued statistical-distance bound. -/
theorem unsaltedHyb0Hyb1Error_eq_toReal (μ : NNReal) (t : ℕ) :
    unsaltedHyb0Hyb1Error (pSpec := pSpec) (U := U) μ t =
      (min 1 ((t : ENNReal) * μ +
        ((TaggedCapacity.budget (pSpec := pSpec) (U := U) t 0) ^ 2 : ℕ) /
          (Fintype.card U : ENNReal) ^ (SpongeSize.C U))).toReal := by
  have hc : (Fintype.card U : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : (t : ENNReal) * μ ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
  have hp : (((TaggedCapacity.budget (pSpec := pSpec) (U := U) t 0) ^ 2 : ℕ) : ENNReal) /
      (Fintype.card U : ENNReal) ^ (SpongeSize.C U) ≠ ⊤ :=
    ENNReal.div_ne_top (by exact ENNReal.natCast_ne_top _) (pow_ne_zero _ hc)
  rw [ENNReal.toReal_min (by simp) (ENNReal.add_ne_top.mpr ⟨hs, hp⟩),
    ENNReal.toReal_add hs hp]
  simp [unsaltedHyb0Hyb1Error, ENNReal.toReal_div, ENNReal.toReal_pow]

omit [SpongeUnit U] in
/-- Matching first-message entropy gives a first-transition error no larger than explicit salt. -/
theorem unsaltedHyb0Hyb1Error_le_hyb0Hyb1Error (μ : NNReal) (δ t : ℕ)
    (hμ : (μ : ℝ) ≤ 1 / (Fintype.card U : ℝ) ^ δ) :
    unsaltedHyb0Hyb1Error (pSpec := pSpec) (U := U) μ t ≤
      hyb0Hyb1Error (pSpec := pSpec) (U := U) δ t := by
  unfold unsaltedHyb0Hyb1Error
  apply min_le_min le_rfl
  apply add_le_add
  · simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg t)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.pow_le_pow_left (by
      unfold TaggedCapacity.budget
      have := Nat.div_le_div_right (c := (SpongeSize.R U))
        (show 0 + (SpongeSize.R U) - 1 ≤ δ + (SpongeSize.R U) - 1 by omega)
      omega) 2

namespace UnsaltedHybrid

open PermutationConditioning ProgrammingEndpoints MixedCapacityBounds
open OracleComp.PermutationProgramming.KilledProgramming
open HybridBadProbability

noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

@[reducible] noncomputable local instance sampleableSpongePerm :
    SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  (SampleableType.ofFintype _)

variable [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]

/-- The existing capacity failure and first-message replay events cover every bad table. -/
theorem prEvent_eager_bad_le {admissible : StmtIn → WitIn → Prop}
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) 0) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (hnd : NondegenerateRounds pSpec) (hFirst : pSpec.StartsWithProverMessage) (μ : NNReal)
    (hMessage : Prover.FirstMessageProbabilityBound P hFirst {xw | admissible xw.1 xw.2} μ)
    {prefixBudget : ℕ} (hPrefix : IsQueryBoundP adversary.choose
      (fun q => TaggedGame.publicPermutationQuery q = true) prefixBudget) :
    Pr{let z ← eagerHybridWithAux (TaggedGame.auxiliaryImpl hashTable)
        (TaggedGame.core 0 P adversary)}[¬OracleComp.PermutationProgramming.KilledMass.Good z.1.2] ≤
      min 1 ((prefixBudget : ENNReal) * μ +
        ((TaggedCapacity.budget (pSpec := pSpec) (U := U) prefixBudget 0) ^ 2 : ℕ) /
          (Fintype.card U : ENNReal) ^ (SpongeSize.C U)) := by
  apply prEvent_eager_bad_le_of_conditional_replay id 0 P adversary hashTable hPrefix
    ((prefixBudget : ENNReal) * μ) _
    (prEvent_splitCoreWithFlag_id_capacity_le 0 P adversary hashTable hPrefix)
  intro j _ snap hsnap hfalse p
  have hi : 0 < j.1.castSucc.val := by
    by_contra h
    have heq : j.1 = 0 := Fin.ext (by simpa using Nat.eq_zero_of_not_pos h)
    have hdir := j.2
    rw [heq, hFirst] at hdir
    contradiction
  have hforest := monitoredPrefix_support_forest hashTable adversary.choose snap hsnap hfalse
  have hlength := (monitoredPrefix_support hashTable adversary.choose hPrefix snap hsnap).2.2
  exact (FirstMessageProbability.prEvent_tagged_prover_outputSaltHit_le snap.2.1.original hforest
    (hashTable snap.1.1.1.1) hFirst j.1.castSucc hi P
    (duplexSpongeOracleQueryImpl (hashTable, p.1)) snap.1.1.1.1 snap.1.1.1.2 hnd μ
    (hMessage _ _ snap.1.1.2)).trans (by gcongr)

end UnsaltedHybrid

/-- The actual unsalted first hybrid transition follows from honest first-message min-entropy.
The adversary is bounded only in its first-stage permutation queries; later interaction is covered
by installing the full permutation. -/
theorem unsalted_discreteTVDist_real_programmed_le [VCVCompatible StmtIn]
    [∀ i, VCVCompatible (pSpec.Challenge i)] {admissible : StmtIn → WitIn → Prop}
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) 0) Output admissible)
    (hnd : NondegenerateRounds pSpec) (hFirst : pSpec.StartsWithProverMessage) (μ : NNReal)
    (hMessage : Prover.FirstMessageProbabilityBound P hFirst {xw | admissible xw.1 xw.2} μ)
    {t : ℕ} (hPrefix : IsQueryBoundP adversary.choose
      (fun q => TaggedGame.publicPermutationQuery q = true) t) :
    discreteTVDist
      (hyb0Exp 0 (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl  P
        adversary)
      (hyb1Exp 0 (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl
        dsfsProgrammedQueryImpl
        (QueryImpl.id' unifSpec) P adversary) ≤
      unsaltedHyb0Hyb1Error (pSpec := pSpec) (U := U) μ t := by
  have heq : discreteTVDist
      (hyb0Exp 0 (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl  P
        adversary)
      (hyb1Exp 0 (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl
        dsfsProgrammedQueryImpl
        (QueryImpl.id' unifSpec) P adversary) =
      discreteTVDist (ActualProgramming.eagerHybridExperiment 0 P adversary)
        (ActualProgramming.eagerRealExperiment 0 P adversary) := by
    rw [discreteTVDist.comm]
    exact discreteTVDist.congr_evalDistEq
      (evalDistEq_iff_evalDist_eq.mpr
        (ActualHybrid.eagerHybridExperiment_eq_hyb1 0 P adversary hnd).symm)
      (evalDistEq_iff_evalDist_eq.mpr
        (by rw [ActualProgramming.evalDist_eagerRealExperiment_eq_hyb0]))
  rw [heq]
  apply ActualProgramming.tvDist_experiments_le_of_bad 0 P adversary
    (unsaltedHyb0Hyb1Error (pSpec := pSpec) (U := U) μ t)
  intro hashTable
  rw [unsaltedHyb0Hyb1Error_eq_toReal]
  apply ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top))
  exact UnsaltedHybrid.prEvent_eager_bad_le P adversary hashTable hnd hFirst μ hMessage hPrefix

end DuplexSpongeFS.ZeroKnowledge
