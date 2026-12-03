/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.ActualHybrid
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedCapacity
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.SaltAvoidance
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.HybridBadProbability

/-!
# The actual first zero-knowledge transition

Both endpoints below are the existing complete adaptive hybrid experiments. The comparison
first bounds their distance by the actual unrestricted hybrid's bad-table mass, then bounds
that mass by salt-prefix guessing and a capacity monitor over all honest internal calls.
The numerical theorem assumes neither a bad-event bound nor an endpoint-equivalence premise.

## References

* [Chiesa, A. and Orrù, M., *A Fiat--Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut Output U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U] [VCVCompatible StmtIn]

/-- First-transition error with block-sensitive honest calls and capacity loss `K²`. -/
def hyb0Hyb1Error (δ t : ℕ) : ℝ :=
  min 1 ((t : ℝ) / (Fintype.card U : ℝ) ^ δ +
    ((TaggedCapacity.budget (pSpec := pSpec) (U := U) t δ) ^ 2 : ℕ) /
      (Fintype.card U : ℝ) ^ (SpongeSize.C U))

omit [VCVCompatible StmtIn] [SpongeUnit U] in
/-- Normalize the finite extended-nonnegative-real probability estimate to its real TV form. -/
theorem hyb0Hyb1Error_eq_toReal (δ t : ℕ) :
    hyb0Hyb1Error (pSpec := pSpec) (U := U) δ t =
      (min 1 ((t : ENNReal) / (Fintype.card U : ENNReal) ^ δ +
        ((TaggedCapacity.budget (pSpec := pSpec) (U := U) t δ) ^ 2 : ℕ) /
          (Fintype.card U : ENNReal) ^ (SpongeSize.C U))).toReal := by
  have hc : (Fintype.card U : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.toReal_min (by simp) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp [hyb0Hyb1Error, ENNReal.toReal_div, ENNReal.toReal_pow]

/- `VCVCompatible` no longer exposes `SampleableType` by instance search; install the same
canonical unit and permutation samplers as `ProgrammedSqueeze` and `ActualProgramming`. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

/-- Both complete Hybrid 0/1 experiments are the generic eager programming endpoints. -/
theorem discreteTVDist_hyb0Exp_hyb1Exp_eq_eagerExperiments [∀ i, VCVCompatible (pSpec.Challenge i)]
    {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hnd : NondegenerateRounds pSpec) :
    discreteTVDist
      (hyb0Exp δ (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl  P
        adversary)
      (hyb1Exp δ (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl
        dsfsProgrammedQueryImpl
        (QueryImpl.id' unifSpec) P adversary) =
      discreteTVDist (ActualProgramming.eagerHybridExperiment δ P adversary)
        (ActualProgramming.eagerRealExperiment δ P adversary) := by
  rw [discreteTVDist.comm]
  exact discreteTVDist.congr_evalDistEq
    (evalDistEq_iff_evalDist_eq.mpr
      (ActualHybrid.eagerHybridExperiment_eq_hyb1 δ P adversary hnd).symm)
    (evalDistEq_iff_evalDist_eq.mpr
      (by rw [ActualProgramming.evalDist_eagerRealExperiment_eq_hyb0]))

/-- Full-salt branch of **[CO25, Claim 7.6]**, for the actual complete adaptive experiments:
`Δ(Hyb_0, Hyb_1) ≤ hyb0Hyb1Error δ t = min 1 (t / |Σ|^δ + K² / |Σ|^c)`, with `K` a budget in
rate blocks.

The salt term counts first-stage permutation queries, in either direction. The capacity term
also counts every honest internal call, using the salt and protocol rate-block budget. The full
installed permutation is retained before the arbitrary second adversarial stage, so this
stage needs no separate query bound. Canonical private coins and separated verifier messages are
explicit, and neither a bad-event estimate nor the first-transition conclusion is assumed. -/
theorem discreteTVDist_hyb0Exp_hyb1Exp_le [∀ i, VCVCompatible (pSpec.Challenge i)]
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
      hyb0Hyb1Error (pSpec := pSpec) (U := U) δ t := by
  rw [discreteTVDist_hyb0Exp_hyb1Exp_eq_eagerExperiments δ P adversary hnd]
  apply ActualProgramming.tvDist_experiments_le_of_bad δ P adversary
    (hyb0Hyb1Error (pSpec := pSpec) (U := U) δ t)
  intro hashTable
  rw [hyb0Hyb1Error_eq_toReal]
  apply ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top))
  exact HybridBadProbability.prEvent_eager_bad_le δ P adversary hashTable hnd hPrefix

end DuplexSpongeFS.ZeroKnowledge
