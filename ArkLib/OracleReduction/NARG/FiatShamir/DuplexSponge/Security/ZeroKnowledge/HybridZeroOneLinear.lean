/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.HybridZeroOne
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.HonestPhase

/-!
# A first-transition estimate linear in the adversarial query budget

Monitor only honest calls after the adversarial prefix. This gives a capacity loss
at most `H * (2 * t + H) / |Σ|^c`, with `H` the honest rate-block budget. Counting the first
salt-containing block uses `min δ r` salt symbols. Taking the minimum with the full-salt
bound preserves its stronger salt term when that gives a better estimate.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut Output U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U] [VCVCompatible StmtIn]

/-- Honest-only collision charging with first-block salt entropy. -/
def hyb0Hyb1LinearError (δ t : ℕ) : ℝ :=
  min 1 ((t : ℝ) / (Fintype.card U : ℝ) ^ min δ (SpongeSize.R U) +
    (TaggedCapacity.budget (pSpec := pSpec) (U := U) 0 δ *
      (2 * t + TaggedCapacity.budget (pSpec := pSpec) (U := U) 0 δ) : ℕ) /
      (Fintype.card U : ℝ) ^ (SpongeSize.C U))

/-- **[CO25, Claim 7.6]** The bound `F(t)`: the smaller of the two proved first-transition
estimates. -/
def hyb0Hyb1MinError (δ t : ℕ) : ℝ :=
  min (hyb0Hyb1Error (pSpec := pSpec) (U := U) δ t)
    (hyb0Hyb1LinearError (pSpec := pSpec) (U := U) δ t)

omit [SpongeUnit U] in
/-- For a one-block salt, the honest-only estimate is no worse than the full-salt estimate. -/
theorem hyb0Hyb1LinearError_le_of_salt_le_rate (δ t : ℕ) (hδ : δ ≤ (SpongeSize.R U)) :
    hyb0Hyb1LinearError (pSpec := pSpec) (U := U) δ t ≤
      hyb0Hyb1Error (pSpec := pSpec) (U := U) δ t := by
  have hbudget : TaggedCapacity.budget (pSpec := pSpec) (U := U) t δ =
      t + TaggedCapacity.budget (pSpec := pSpec) (U := U) 0 δ := by
    unfold TaggedCapacity.budget
    omega
  have hnum : TaggedCapacity.budget (pSpec := pSpec) (U := U) 0 δ *
      (2 * t + TaggedCapacity.budget (pSpec := pSpec) (U := U) 0 δ) ≤
      TaggedCapacity.budget (pSpec := pSpec) (U := U) t δ ^ 2 := by
    nlinarith
  unfold hyb0Hyb1LinearError hyb0Hyb1Error
  rw [min_eq_left hδ]
  apply min_le_min_left
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hnum

omit [SpongeUnit U] in
/-- For salts no longer than a rate block, the minimum selects the linear estimate. -/
theorem hyb0Hyb1MinError_eq_linear_of_salt_le_rate (δ t : ℕ) (hδ : δ ≤ (SpongeSize.R U)) :
    hyb0Hyb1MinError (pSpec := pSpec) (U := U) δ t =
      hyb0Hyb1LinearError (pSpec := pSpec) (U := U) δ t :=
  min_eq_right (hyb0Hyb1LinearError_le_of_salt_le_rate δ t hδ)

omit [VCVCompatible StmtIn] [SpongeUnit U] in
/-- Normalize the honest-phase probability bound to a real statistical-distance bound. -/
theorem hyb0Hyb1LinearError_eq_toReal (δ t : ℕ) :
    hyb0Hyb1LinearError (pSpec := pSpec) (U := U) δ t =
      (min 1 ((t : ENNReal) / (Fintype.card U : ENNReal) ^ min δ (SpongeSize.R U) +
        (TaggedCapacity.budget (pSpec := pSpec) (U := U) 0 δ *
          (2 * t + TaggedCapacity.budget (pSpec := pSpec) (U := U) 0 δ) : ℕ) /
          (Fintype.card U : ENNReal) ^ (SpongeSize.C U))).toReal := by
  have hc : (Fintype.card U : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.toReal_min (by simp) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]
  simp [hyb0Hyb1LinearError]

noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

/-- The full adaptive first transition with honest-only collision charging. -/
theorem discreteTVDist_hyb0Exp_hyb1Exp_le_linear [∀ i, VCVCompatible (pSpec.Challenge i)]
    {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hnd : NondegenerateRounds pSpec) {t : ℕ}
    (hPrefix : IsQueryBoundP adversary.choose
      (fun q => TaggedGame.publicPermutationQuery q = true) t) :
    discreteTVDist
      (hyb0Exp δ (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl  P
        adversary)
      (hyb1Exp δ (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl
        dsfsProgrammedQueryImpl
        (QueryImpl.id' unifSpec) P adversary) ≤
      hyb0Hyb1LinearError (pSpec := pSpec) (U := U) δ t := by
  rw [discreteTVDist_hyb0Exp_hyb1Exp_eq_eagerExperiments δ P adversary hnd]
  apply ActualProgramming.tvDist_experiments_le_of_bad δ P adversary
    (hyb0Hyb1LinearError (pSpec := pSpec) (U := U) δ t)
  intro hashTable
  rw [hyb0Hyb1LinearError_eq_toReal]
  apply ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top))
  simpa only [HonestPhase.honestBudget] using
    HonestPhase.prEvent_eager_bad_le δ P adversary hashTable hnd hPrefix

/-- **[CO25, Claim 7.6]** `Δ(Hyb_0, Hyb_1) ≤ F(t)`: both first-transition estimates hold for the
same two distributions. -/
theorem discreteTVDist_hyb0Exp_hyb1Exp_le_min [∀ i, VCVCompatible (pSpec.Challenge i)]
    {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hnd : NondegenerateRounds pSpec) {t : ℕ}
    (hPrefix : IsQueryBoundP adversary.choose
      (fun q => TaggedGame.publicPermutationQuery q = true) t) :
    discreteTVDist
      (hyb0Exp δ (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl  P
        adversary)
      (hyb1Exp δ (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl
        dsfsProgrammedQueryImpl
        (QueryImpl.id' unifSpec) P adversary) ≤
      hyb0Hyb1MinError (pSpec := pSpec) (U := U) δ t := by
  exact le_min (discreteTVDist_hyb0Exp_hyb1Exp_le δ P adversary hnd hPrefix)
    (discreteTVDist_hyb0Exp_hyb1Exp_le_linear δ P adversary hnd hPrefix)

end DuplexSpongeFS.ZeroKnowledge
