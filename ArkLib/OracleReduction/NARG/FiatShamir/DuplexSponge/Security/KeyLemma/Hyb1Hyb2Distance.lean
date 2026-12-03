/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

import all Init.Control.State
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GameNormalForms
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.Reduction
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.Bisimulation

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.FullCost

/-!
# Indistinguishability of hybrids 1 and 2

The public theorem is [CO25, Claim 5.22]: the minimum of the unit bound, total-query codec
charging, and per-round codec charging plus a global bad-event term. The bias-only bound
`hyb1Hyb2Bound` is available conditionally through
`hyb1_hyb2_indistinguishability_of_verifier_count`.
-/

@[expose] public section

section


/-!
## Verifier query bounds for [CO25, Claim 5.22]

Capacity-disciplined walks give a per-round bound when the oracle wrapper starts empty.
For the state-threaded hybrids, the public proof uses the total verifier message-query bound
in `InheritedBudget`; an arbitrary inherited state need not satisfy the per-round bound.
-/

open OracleComp OracleSpec ProtocolSpec
open OracleComp.UniformPreimage DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack

namespace DuplexSpongeFS.KeyLemma

noncomputable section

section InheritedBudget

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn U : Type} [VCVCompatible StmtIn] [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [Codec pSpec U] {δ : ℕ} [DecidableEq StmtIn] [DecidableEq U]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- From any inherited oracle-wrapper state, the compiled verifier makes at most `L`
verifier message requests in total. Unlike the per-round claim, this needs no clean-prefix
invariant. -/
theorem isQueryBoundP_inheritedVerifier_verifierMessage {StmtOut : Type}
    (V : Verifier oSpec StmtIn StmtOut pSpec) (stmt : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (state : D2SQueryState StmtIn pSpec U δ T_H T_P) :
    IsQueryBoundP
      ((d2fRawFrom (T_H := T_H) (T_P := T_P)
        (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
        (runForwardVerifierWide δ V stmt π) state PUnit.unit).run)
      (isVerifierMessageQuery (oSpec := oSpec) (U := U)
        (verifierMessageSpec := gSpec (U := U) StmtIn pSpec δ))
      (L_totalRateBlocks (U := U) δ pSpec) := by
  exact isQueryBoundP_verifierMessage_run_inherited _
    isQueryBoundP_verifierMessageNarrow_run_hyb1GImpl _
    (Hyb0Hyb1.isQueryBoundP_runForwardVerifierWide_perm V stmt π) state PUnit.unit

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- Logging and packaging the inherited verifier preserve its total verifier message budget. -/
theorem isQueryBoundP_hybridGameTailO_hyb1_total {StmtOut : Type}
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (x : HybProverOutcome (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
      (U := U) (T_H := T_H) (T_P := T_P) (δ := δ) (gSpec (U := U) StmtIn pSpec δ) PUnit) :
    IsQueryBoundP ((hybridGameTailO (T_H := T_H) (T_P := T_P)
        (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) V x).run)
      (isVerifierMessageQuery (oSpec := oSpec) (U := U)
        (verifierMessageSpec := gSpec (U := U) StmtIn pSpec δ))
      (L_totalRateBlocks (U := U) δ pSpec) := by
  rcases x with ⟨result, log⟩
  cases result with
  | none => simp [hybridGameTailO, Option.getM]
  | some pair =>
    rcases pair with ⟨⟨⟨stmt, π⟩, state⟩, memo⟩
    cases memo
    have hraw := isQueryBoundP_inheritedVerifier_verifierMessage V stmt π state
    have hlog := (isQueryBoundP_iff_of_map_eq
      (loggingOracle.fst_map_run_simulateQ
        ((d2fRawFrom (T_H := T_H) (T_P := T_P)
          (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
          (runForwardVerifierWide δ V stmt π) state PUnit.unit).run))).mpr hraw
    simp only [hybridGameTailO, Option.getM, pure_bind]
    rw [hybridGameTail, OracleComp.ProgramLogic.Relational.optionT_run_liftM_bind]
    simp only [OptionT.run_pure]
    apply isQueryBoundP_bind (m := 0) hlog
    intro result _
    exact isQueryBoundP_pure _ _ _

end InheritedBudget

end

end DuplexSpongeFS.KeyLemma

end


open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal
open OracleComp.UniformPreimage DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage

namespace DuplexSpongeFS.KeyLemma

noncomputable section

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]

omit [VCVCompatible Salt] in
/-- **[CO25, Claim 5.22]** Reduced to the verifier-phase query count (obligation (D) is
discharged by `evalDist_fiber_hybrid_eq_codec_hybrid`): the bias-only bound follows from the
combinatorial
statement that the `Hyb₁`-side verifier tail issues at most one verifier message-slot query per
verifier message round. -/
theorem hyb1_hyb2_indistinguishability_of_verifier_count
    (decoderBias : Codec.DecoderBias codec)
    {T_H : Type} {T_P : Type}
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (tₕ tₚ tₚᵢ : ℕ)
    (hBound : IsProverQueryBound maliciousProver tₕ tₚ tₚᵢ)
    (hcount : ∀ (x : HybProverOutcome (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
        (U := U) (T_H := T_H) (T_P := T_P) (δ := δ) (gSpec (U := U) StmtIn pSpec δ) PUnit)
      (i : pSpec.ChallengeIdx),
      IsQueryBoundP ((hybridGameTailO (T_H := T_H) (T_P := T_P)
          (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) V x).run)
        (isVerifierMessageQueryAt (oSpec := oSpec) (U := U) (StmtIn := StmtIn)
          (pSpec := pSpec) (δ := δ) i) 1) :
    discreteTVDist
      (hyb1 (δ := δ) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (Salt := Salt)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
      (hyb2 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
    ≤ hyb1Hyb2Bound (pSpec := pSpec) tₕ tₚ tₚᵢ (εcodec := decoderBias.bound) := by
  exact hyb1_hyb2_indistinguishability_of_verifier_bisim_budget
    (T_H := T_H) (T_P := T_P) decoderBias oSpecImpl V maliciousProver tₕ tₚ tₚᵢ hBound
    (Finset.sum_nonneg fun i _ => NNReal.zero_le_coe)
    (fun x c => hVer_of_perRoundQueryBound (U := U) decoderBias oSpecImpl
      (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) V
      (hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
        (pSpec := pSpec) (U := U)) hcount x c)
    (evalDist_fiber_hybrid_eq_codec_hybrid (T_H := T_H) (T_P := T_P) (Salt := Salt)
      oSpecImpl V maliciousProver)

omit [VCVCompatible Salt] in
/-- **[CO25, Claim 5.22]** Unconditional total-query bound for the state-threaded hybrids. -/
theorem hyb1_hyb2_indistinguishability_with_verifier_cost
    (decoderBias : Codec.DecoderBias codec)
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (oSpecImpl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) (th tp tpi : ℕ)
    (h : IsProverQueryBound P th tp tpi) :
    discreteTVDist
      (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) oSpecImpl V P)
      (hyb2 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) oSpecImpl V P) ≤
      ((tp + L_totalRateBlocks (U := U) δ pSpec : ℕ) : ℝ) * (⨆ i, (decoderBias.bound i : ℝ)) := by
  classical
  have hb := hyb1_hyb2_indistinguishability_of_verifier_bisim_budget (Salt := Salt)
    (T_H := T_H) (T_P := T_P) decoderBias oSpecImpl V P th tp tpi h
    (εV := (L_totalRateBlocks (U := U) δ pSpec : ℝ) * (⨆ i, (decoderBias.bound i : ℝ)))
    (mul_nonneg (Nat.cast_nonneg _) (Real.iSup_nonneg fun _ => NNReal.zero_le_coe))
    (fun x c => by
      rw [hyb3VerifierCont, hyb3VerifierCont]
      refine (discreteTVDist.bind_le _ _ _).trans ?_
      exact tvDist_run'_simulateQ_cacheImpl_fiberCacheImpl_le_total decoderBias oSpecImpl _
        (isQueryBoundP_hybridGameTailO_hyb1_total V x) c)
    (evalDist_fiber_hybrid_eq_codec_hybrid (T_H := T_H) (T_P := T_P) (Salt := Salt) oSpecImpl V P)
  simpa only [θStar, Nat.cast_add, add_mul] using hb

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible Salt] in
/-- Public eager-hybrid bound with per-round verifier charging and one global bad
event. The additional term is not claimed to be necessary or optimal. -/
theorem ofReal_hyb1_hyb2_indistinguishability_with_global_collision_bound
    (decoderBias : Codec.DecoderBias codec)
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {th tp tpi : ℕ}
    (h : IsProverQueryBound P th tp tpi) :
    ENNReal.ofReal (discreteTVDist
      (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P)
      (hyb2 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P)) ≤
      ENNReal.ofReal ((tp : ℝ) * (⨆ i, (decoderBias.bound i : ℝ))) +
      (∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) +
      ((Hyb0Hyb1.hybridQueryBudget th tp tpi (L_totalRateBlocks (U := U) δ pSpec) *
        Hyb0Hyb1.hybridQueryBudget th tp tpi (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞) /
          BadEventDS.capacitySpaceSize (U := U) := by
  have hb := ofReal_discreteTVDist_codec_lazy_games_le_global_bad (T_H := T_H) (T_P := T_P)
    decoderBias ambient hnd V P h
    (hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
  rw [discreteTVDist.congr_evalDistEq
    (evalDistEq_iff_evalDist_eq.mpr
      (evalDist_hyb1_eq_cacheImpl (U := U) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P))
    (evalDistEq_iff_evalDist_eq.mpr
      ((evalDist_hyb2_eq_cacheImpl (U := U) (Salt := Salt) (T_H := T_H) (T_P := T_P)
      ambient V P).trans
      (evalDist_fiber_hybrid_eq_codec_hybrid (T_H := T_H) (T_P := T_P) (Salt := Salt)
        ambient V P).symm))]
  exact hb

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible Salt] in
/-- Combined-query budget version: the prover contributes at most `t` counted calls. -/
theorem ofReal_hyb1_hyb2_indistinguishability_with_global_collision_bound_of_total_query_budget
    (decoderBias : Codec.DecoderBias codec)
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {t : ℕ}
    (h : IsQueryBoundP P
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t) :
    ENNReal.ofReal (discreteTVDist
      (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P)
      (hyb2 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P)) ≤
      ENNReal.ofReal ((t : ℝ) * (⨆ i, (decoderBias.bound i : ℝ))) +
      (∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) +
      ((Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) *
        Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞) /
          BadEventDS.capacitySpaceSize (U := U) := by
  have hb := ofReal_discreteTVDist_codec_lazy_games_le_global_bad_total (T_H := T_H) (T_P := T_P)
    decoderBias ambient hnd V P h
    (hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
  rw [discreteTVDist.congr_evalDistEq
    (evalDistEq_iff_evalDist_eq.mpr
      (evalDist_hyb1_eq_cacheImpl (U := U) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P))
    (evalDistEq_iff_evalDist_eq.mpr
      ((evalDist_hyb2_eq_cacheImpl (U := U) (Salt := Salt) (T_H := T_H) (T_P := T_P)
      ambient V P).trans
      (evalDist_fiber_hybrid_eq_codec_hybrid
        (T_H := T_H) (T_P := T_P) (Salt := Salt) ambient V P).symm))]
  exact hb

omit [VCVCompatible Salt] in
/-- Supporting lemma for **[CO25, Claim 5.22]**. Real-valued form of the global-bad estimate,
suitable for the four-hop sum. -/
theorem hyb1_hyb2_indistinguishability_with_global_collision_bound
    (decoderBias : Codec.DecoderBias codec)
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {th tp tpi : ℕ}
    (h : IsProverQueryBound P th tp tpi) :
    discreteTVDist
      (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P)
      (hyb2 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P) ≤
      hyb1Hyb2Bound th tp tpi decoderBias.bound +
        (Hyb0Hyb1.hybridQueryBudget th tp tpi (L_totalRateBlocks (U := U) δ pSpec) : ℝ) ^ 2 /
          (Fintype.card U : ℝ) ^ (SpongeSize.C U) := by
  have hp : 0 ≤ (tp : ℝ) * (⨆ i, (decoderBias.bound i : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.iSup_nonneg fun _ => NNReal.zero_le_coe)
  have hs : 0 ≤ ∑ i, (decoderBias.bound i : ℝ) := Finset.sum_nonneg fun _ _ => NNReal.zero_le_coe
  have : Nonempty U := ⟨0⟩
  have hk : 0 < (Fintype.card U : ℝ) ^ (SpongeSize.C U) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hq : 0 ≤ (Hyb0Hyb1.hybridQueryBudget th tp tpi (L_totalRateBlocks (U := U) δ pSpec) : ℝ) ^
    2 /
      (Fintype.card U : ℝ) ^ (SpongeSize.C U) := div_nonneg (sq_nonneg _) hk.le
  rw [hyb1Hyb2Bound, θStar]
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hp hs) hq)).mp
  rw [ENNReal.ofReal_add (add_nonneg hp hs) hq, ENNReal.ofReal_add hp hs,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => NNReal.zero_le_coe),
    ENNReal.ofReal_div_of_pos hk, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  simpa only [pow_two, Nat.cast_mul, BadEventDS.capacitySpaceSize] using
    ofReal_hyb1_hyb2_indistinguishability_with_global_collision_bound
      (T_H := T_H) (T_P := T_P) (Salt := Salt) decoderBias ambient hnd V P h

omit [VCVCompatible Salt] in
/-- Combined-query budget version: the prover contributes at most `t` counted calls. -/
theorem hyb1_hyb2_indistinguishability_with_global_collision_bound_of_total_query_budget
    (decoderBias : Codec.DecoderBias codec)
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {t : ℕ}
    (h : IsQueryBoundP P
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t) :
    discreteTVDist
      (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P)
      (hyb2 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P) ≤
      hyb1Hyb2Bound 0 t 0 decoderBias.bound +
        (Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) : ℝ) ^ 2 /
          (Fintype.card U : ℝ) ^ (SpongeSize.C U) := by
  have hp : 0 ≤ (t : ℝ) * (⨆ i, (decoderBias.bound i : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.iSup_nonneg fun _ => NNReal.zero_le_coe)
  have hs : 0 ≤ ∑ i, (decoderBias.bound i : ℝ) := Finset.sum_nonneg fun _ _ => NNReal.zero_le_coe
  have : Nonempty U := ⟨0⟩
  have hk : 0 < (Fintype.card U : ℝ) ^ (SpongeSize.C U) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hq : 0 ≤ (Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) : ℝ) ^ 2 /
      (Fintype.card U : ℝ) ^ (SpongeSize.C U) := div_nonneg (sq_nonneg _) hk.le
  rw [hyb1Hyb2Bound, θStar]
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hp hs) hq)).mp
  rw [ENNReal.ofReal_add (add_nonneg hp hs) hq, ENNReal.ofReal_add hp hs,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => NNReal.zero_le_coe),
    ENNReal.ofReal_div_of_pos hk, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  simpa only [pow_two, Nat.cast_mul, BadEventDS.capacitySpaceSize] using
    ofReal_hyb1_hyb2_indistinguishability_with_global_collision_bound_of_total_query_budget
      (T_H := T_H) (T_P := T_P) (Salt := Salt) decoderBias ambient hnd V P h

omit [VCVCompatible Salt] in
/-- **[CO25, Claim 5.22]** The strongest pointwise envelope of the currently proved Claim 5.22
estimates: the unit bound, total-query codec charging, and per-round charging plus global badness.
This is a best-known bound, not an optimality claim. -/
theorem ofReal_hyb1_hyb2_indistinguishability
    (decoderBias : Codec.DecoderBias codec)
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {th tp tpi : ℕ}
    (h : IsProverQueryBound P th tp tpi) :
    ENNReal.ofReal (discreteTVDist
      (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P)
      (hyb2 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P)) ≤
      min 1 (min
        (ENNReal.ofReal (((tp + L_totalRateBlocks (U := U) δ pSpec : ℕ) : ℝ) *
          (⨆ i, (decoderBias.bound i : ℝ))))
        (ENNReal.ofReal ((tp : ℝ) * (⨆ i, (decoderBias.bound i : ℝ))) +
          (∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) +
          ((Hyb0Hyb1.hybridQueryBudget th tp tpi (L_totalRateBlocks (U := U) δ pSpec) *
            Hyb0Hyb1.hybridQueryBudget th tp tpi (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞) /
              BadEventDS.capacitySpaceSize (U := U))) := by
  refine le_min ?_ (le_min ?_ ?_)
  · simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (discreteTVDist.le_one
        (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P)
        (hyb2 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P))
  · exact ENNReal.ofReal_le_ofReal
      (hyb1_hyb2_indistinguishability_with_verifier_cost (T_H := T_H) (T_P := T_P)
        decoderBias ambient V P th tp tpi h)
  · exact ofReal_hyb1_hyb2_indistinguishability_with_global_collision_bound
      decoderBias ambient hnd V P h

omit [VCVCompatible Salt] in
/-- **[CO25, Claim 5.22]** For the state-threaded implementation, `Δ(Hyb₁, Hyb₂)` is at most
`hyb1Hyb2Envelope`: the minimum of `1`, `(t_p + L) · max_i ε_i`, and `hyb1Hyb2Bound` plus a
`T² / |Σ|^c` bad-event term. -/
theorem hyb1_hyb2_indistinguishability
    (decoderBias : Codec.DecoderBias codec)
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (ambient : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) (th tp tpi : ℕ)
    (h : IsProverQueryBound P th tp tpi) (hnd : NondegenerateRounds pSpec) :
    discreteTVDist
      (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P)
      (hyb2 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) ambient V P) ≤
      hyb1Hyb2Envelope U th tp tpi (L_totalRateBlocks (U := U) δ pSpec) decoderBias.bound := by
  unfold hyb1Hyb2Envelope
  refine le_min (discreteTVDist.le_one _ _) (le_min ?_ ?_)
  · exact hyb1_hyb2_indistinguishability_with_verifier_cost
      decoderBias ambient V P th tp tpi h
  · simpa only [hyb1Hyb2GlobalBound, Hyb0Hyb1.hybridQueryBudget,
      Nat.cast_add, Nat.cast_one] using
      hyb1_hyb2_indistinguishability_with_global_collision_bound
        (T_H := T_H) (T_P := T_P) (Salt := Salt) decoderBias ambient hnd V P h

end

end DuplexSpongeFS.KeyLemma
