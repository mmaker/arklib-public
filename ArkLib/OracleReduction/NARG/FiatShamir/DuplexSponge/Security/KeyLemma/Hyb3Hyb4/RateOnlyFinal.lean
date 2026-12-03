/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.GlobalWalkFailure
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GameNormalForms
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.LoggedRawBridge
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.Preliminaries

/-!
# [CO25, Claim 5.24] through the direct rate-only verifier walk

This proves Claim 5.24 in its global-bad form. The H3/H4 coupling retains inherited prover
state. Verifier disagreement is charged to the terminal
bad event of the combined execution, whose probability is bounded by the squared query
budget divided by the capacity-space size.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ENNReal

namespace DuplexSpongeFS.KeyLemma

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [codec : Codec pSpec U] {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U] {T_H T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- Combined-query budget version: the prover contributes at most `t` counted calls. -/
theorem hyb3_hyb4_indistinguishability_quadratic_total
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (t : Nat)
    (hBound : IsQueryBoundP maliciousProver
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t)
    (hRounds : DuplexSpongeFS.NondegenerateRounds pSpec) :
    discreteTVDist
      (hyb3 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
      (hyb4 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
        (d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
      ≤ quadraticHybridBound U 0 t 0
        (L_totalRateBlocks (U := U) δ pSpec) := by
  have : Nonempty U := ⟨0⟩
  have hk : 0 < (Fintype.card U : ℝ) ^ (SpongeSize.C U) := by
    exact pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  apply (ENNReal.ofReal_le_ofReal_iff (by
    unfold quadraticHybridBound
    positivity)).mp
  have hb := (ofReal_tvDist_hyb3_hyb4_le_globalWalkFailure
    (T_H := T_H) (T_P := T_P) (Salt := Salt) oSpecImpl V maliciousProver).trans
    (probEvent_globalWalkFailure_le_quadratic_total (T_H := T_H) (T_P := T_P)
      (Salt := Salt) oSpecImpl V maliciousProver hBound hRounds)
  unfold quadraticHybridBound
  rw [ENNReal.ofReal_div_of_pos hk, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  simpa only [Hyb0Hyb1.hybridQueryBudget, BadEventDS.capacitySpaceSize, Nat.cast_add,
    Nat.cast_one, Nat.cast_mul, pow_two, add_assoc, add_comm, add_left_comm] using hb

/-- **[CO25, Claim 5.24]** `Δ(Hyb₃, Hyb₄) ≤ quadraticHybridBound`, charging the combined
prover/verifier trace. The exact-marginal whole-game coupling and combined-execution bad-event
bound retain the prover's oracle-wrapper state. -/
theorem hyb3_hyb4_indistinguishability_quadratic
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (tₕ tₚ tₚᵢ : Nat)
    (hBound : IsProverQueryBound maliciousProver tₕ tₚ tₚᵢ)
    (hRounds : DuplexSpongeFS.NondegenerateRounds pSpec) :
    discreteTVDist
      (hyb3 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
      (hyb4 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
        (d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
      ≤ quadraticHybridBound U tₕ tₚ tₚᵢ
        (L_totalRateBlocks (U := U) δ pSpec) := by
  simpa only [quadraticHybridBound, Nat.cast_add, Nat.cast_zero, zero_add, add_zero,
    add_assoc, add_comm, add_left_comm] using
    hyb3_hyb4_indistinguishability_quadratic_total oSpecImpl V maliciousProver
      (tₕ + tₚ + tₚᵢ) (Hyb0Hyb1.isQueryBoundP_dsQuery_of_isProverQueryBound
        maliciousProver hBound) hRounds

/-- Compatibility export with the weaker bound `hyb3Hyb4GlobalBound`. -/
theorem hyb3_hyb4_indistinguishability_rate_only
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (tₕ tₚ tₚᵢ : Nat)
    (hBound : IsProverQueryBound maliciousProver tₕ tₚ tₚᵢ)
    (hRounds : DuplexSpongeFS.NondegenerateRounds pSpec) :
    discreteTVDist
      (hyb3 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
      (hyb4 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
        (d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
      ≤ hyb3Hyb4GlobalBound U tₕ tₚ tₚᵢ
        (L_totalRateBlocks (U := U) δ pSpec) := by
  apply (ENNReal.ofReal_le_ofReal_iff
    (Hyb0Hyb1.hyb0Hyb1Bound_nonneg (U := U) tₕ tₚ tₚᵢ (L_totalRateBlocks (U := U) δ pSpec))).mp
  have : Nonempty U := ⟨0⟩
  have hk : 0 < (Fintype.card U : ℝ) ^ (SpongeSize.C U) := by
    exact pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  refine (ENNReal.ofReal_le_ofReal (hyb3_hyb4_indistinguishability_quadratic
    (T_H := T_H) (T_P := T_P)
    (Salt := Salt) oSpecImpl V maliciousProver tₕ tₚ tₚᵢ hBound hRounds)).trans ?_
  unfold quadraticHybridBound
  rw [ENNReal.ofReal_div_of_pos hk, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  simpa only [hyb3Hyb4GlobalBound, Hyb0Hyb1.hybridQueryBudget,
    BadEventDS.capacitySpaceSize,
    Nat.cast_add, Nat.cast_one, Nat.cast_mul, pow_two, add_assoc, add_comm,
    add_left_comm, Nat.cast_zero, zero_mul, ENNReal.zero_div, add_zero, zero_add] using
    (Hyb0Hyb1.sq_add_sq_div_capacity_le_hyb0Hyb1Bound (U := U)
      tₕ tₚ tₚᵢ (L_totalRateBlocks (U := U) δ pSpec) 0 (Nat.zero_le _))

end DuplexSpongeFS.KeyLemma
