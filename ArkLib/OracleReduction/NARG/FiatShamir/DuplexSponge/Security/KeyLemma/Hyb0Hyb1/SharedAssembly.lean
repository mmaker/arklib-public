/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.CanonicalGame
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.CanonicalBad

/-!
# The bound of [CO25, Claim 5.21]

`Δ(Hyb₀, Hyb₁)` is at most the canonical observer's bad-event probability, which the first-bad
count bounds. This gives the claim's bound and its sharper quadratic and combined-budget forms.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleReduction
open OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.BadEventDS

noncomputable section

section SharedAssembly

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

variable (oSpecImpl : QueryImpl oSpec ProbComp)
  (V : Verifier oSpec StmtIn StmtOut pSpec)
  (P : MaliciousProver oSpec pSpec StmtIn U δ)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
private lemma hyb0_hyb1_le_of_canonical_bad (hnd : NondegenerateRounds pSpec)
    {B : ℝ} (hB : 0 ≤ B)
    (hbad : Pr{let r ← (CanonicalObserver.Native.observerGame
      (T_H := T_H) (T_P := T_P) oSpecImpl V P)}[CanonicalObserver.Native.canonicalBad r.2]
      ≤ ENNReal.ofReal B) :
    discreteTVDist
      (hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V P
        (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
      (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) (oSpec := oSpec)
        (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V P)
      ≤ B := by
  have htv := CanonicalObserver.Native.discreteTVDist_map_fst_canonicalGameFlagged_realRight_le
    (Salt := Salt) (T_H := T_H) (T_P := T_P) hnd oSpecImpl V P
  rw [CanonicalObserver.Native.canonicalGameFlagged_bad] at htv
  have hright := evalDist_realRight_eq_hyb0 (Salt := Salt) (T_H := T_H) (T_P := T_P)
    oSpecImpl V P
  have hleft := CanonicalObserver.Native.canonicalGameFlagged_hyb1
    (Salt := Salt) (T_H := T_H) (T_P := T_P) oSpecImpl V P
  rw [← discreteTVDist.congr_evalDistEq (evalDistEq_iff_evalDist_eq.mpr hright)
    (evalDistEq_iff_evalDist_eq.mpr hleft), discreteTVDist.comm]
  exact htv.trans (ENNReal.toReal_le_of_le_ofReal hB hbad)

/-- **[CO25, Claim 5.21]** `Δ(Hyb₀, Hyb₁) ≤ hyb0Hyb1Bound`. -/
theorem hyb0_hyb1_indistinguishability_shared (hnd : NondegenerateRounds pSpec)
    (tₕ tₚ tₚᵢ : ℕ) (hBound : IsProverQueryBound P tₕ tₚ tₚᵢ) :
    discreteTVDist
      (hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V P
        (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
      (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) (oSpec := oSpec)
        (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V P)
      ≤ hyb0Hyb1Bound U tₕ tₚ tₚᵢ (L_totalRateBlocks (U := U) δ pSpec) :=
  hyb0_hyb1_le_of_canonical_bad oSpecImpl V P hnd
    (hyb0Hyb1Bound_nonneg (U := U) tₕ tₚ tₚᵢ _)
    ((CanonicalObserver.Native.prEvent_observerBad_le_raw oSpecImpl V P hnd
      tₕ tₚ tₚᵢ hBound).trans
      (le_trans le_self_add (sq_add_sq_div_capacity_le_hyb0Hyb1Bound (U := U)
        tₕ tₚ tₚᵢ (L_totalRateBlocks (U := U) δ pSpec) 0 (Nat.zero_le _))))

/-- **[CO25, Claim 5.21]** `Δ(Hyb₀, Hyb₁) ≤ T²/|Σ|^c` with `T = hybridQueryBudget tₕ tₚ tₚᵢ L`. -/
theorem hyb0_hyb1_indistinguishability_shared_quadratic (hnd : NondegenerateRounds pSpec)
    (tₕ tₚ tₚᵢ : ℕ) (hBound : IsProverQueryBound P tₕ tₚ tₚᵢ) :
    discreteTVDist
      (hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V P
        (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
      (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) (oSpec := oSpec)
        (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V P)
      ≤ (hybridQueryBudget tₕ tₚ tₚᵢ (L_totalRateBlocks (U := U) δ pSpec) : ℝ) ^ 2
          / ((Fintype.card U : ℕ) : ℝ) ^ (SpongeSize.C U) :=
  hyb0_hyb1_le_of_canonical_bad oSpecImpl V P hnd (by positivity)
    (le_of_le_of_eq
      (CanonicalObserver.Native.prEvent_observerBad_le_raw oSpecImpl V P hnd
        tₕ tₚ tₚᵢ hBound)
      (sqDivCapacity_eq_ofReal (U := U) _))

/-- Combined-query budget version: the prover contributes at most `t` counted calls. -/
theorem hyb0_hyb1_indistinguishability_shared_quadratic_total (hnd : NondegenerateRounds pSpec)
    (t : ℕ) (hBound : IsQueryBoundP P
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t) :
    discreteTVDist
      (hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V P
        (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
      (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) (oSpec := oSpec)
        (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V P)
      ≤ (hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) : ℝ) ^ 2
          / ((Fintype.card U : ℕ) : ℝ) ^ (SpongeSize.C U) :=
  hyb0_hyb1_le_of_canonical_bad oSpecImpl V P hnd (by positivity)
    (le_of_le_of_eq
      (CanonicalObserver.Native.prEvent_observerBad_le_raw_total oSpecImpl V P hnd t hBound)
      (sqDivCapacity_eq_ofReal (U := U) _))

end SharedAssembly

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
