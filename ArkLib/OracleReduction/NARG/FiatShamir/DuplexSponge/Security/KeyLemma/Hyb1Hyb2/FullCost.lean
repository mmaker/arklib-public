/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.PublicCost
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.PhaseSplit

/-! # Complete lazy-game codec cost for Claim 5.22 -/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.TraceTransform

variable {StmtIn StmtOut U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [codec : Codec pSpec U] {δ : ℕ}
  [VCVCompatible StmtIn] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {ι : Type} {oSpec : OracleSpec ι}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "GSpec" => gSpec (U := U) StmtIn pSpec δ
local notation "Outcome" => HybProverOutcome (pSpec := pSpec) (oSpec := oSpec)
  (StmtIn := StmtIn) (U := U) (T_H := T_H) (T_P := T_P) (δ := δ) GSpec PUnit ×
  OracleSpec.QueryCache GSpec

noncomputable local instance fullCostSampleable : SampleableType U :=
  (SampleableType.ofFintype _)

-- Pin the game state and handler types when transporting the logged execution bound.
set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible Salt] in
/-- Full lazy-game distance: prover codec cost, verifier round costs, and one bad
event under the uniform complete execution. No good-prover-output hypothesis is used. -/
theorem ofReal_discreteTVDist_codec_lazy_games_le_cost_bad
    (decoderBias : Codec.DecoderBias codec)
    [DecidablePred (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))]
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {tp : ℕ}
    (hP : IsQueryBoundP P
      (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) tp)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) GSpec) :
    ENNReal.ofReal (discreteTVDist
      (hybridGameDist (T_H := T_H) (T_P := T_P) (init := pure ∅)
        (impl := verifierMessageCacheWideImpl false ambient) (hyb1GImpl (δ := δ)) V P traceMap)
      (hybridGameDist (T_H := T_H) (T_P := T_P) (init := pure ∅)
        (impl := verifierMessageCacheWideImpl true ambient) (hyb1GImpl (δ := δ)) V P traceMap)) ≤
      ENNReal.ofReal ((tp : ℝ) * (⨆ i, (decoderBias.bound i : ℝ))) +
      (∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) +
      Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
             (P >>= fun sp => runForwardVerifierWide δ V sp.1 sp.2) (default : QState)
             ∅}[BadEventDS.E r.1.2.1.trace] := by
  classical
  let mx := (simulateQ (verifierMessageCacheWideImpl false ambient)
    (hybProverPhase (T_H := T_H) (T_P := T_P) (hyb1GImpl (δ := δ)) P)).run ∅
  let my := (simulateQ (verifierMessageCacheWideImpl true ambient)
    (hybProverPhase (T_H := T_H) (T_P := T_P) (hyb1GImpl (δ := δ)) P)).run ∅
  let f := fun (p : Outcome) => hyb3VerifierCont (verifierMessageCacheWideImpl false ambient)
    (hyb1GImpl (δ := δ)) V traceMap p.1 p.2
  let g := fun (p : Outcome) => hyb3VerifierCont (verifierMessageCacheWideImpl true ambient)
    (hyb1GImpl (δ := δ)) V traceMap p.1 p.2
  rw [hybridGameDist_eq_bind, pure_bind, hybridGameDist_eq_bind, pure_bind,
    hybridGameBody_peel, hybridGameBody_peel]
  change ENNReal.ofReal (discreteTVDist (mx >>= f) (my >>= g)) ≤ _
  have hs : ENNReal.ofReal (discreteTVDist (mx >>= g) (my >>= g)) ≤
      ENNReal.ofReal ((tp : ℝ) * (⨆ i, (decoderBias.bound i : ℝ))) := by
    apply ENNReal.ofReal_le_ofReal
    exact (discreteTVDist.bind_le mx my g).trans
      (tvDist_proverPhase_cacheImpl_fiberCacheImpl_le decoderBias ambient (hyb1GImpl (δ := δ))
        (fun q m => isQueryBoundP_verifierMessageNarrow_run_hyb1GImpl q m) P hP)
  have hv := ofReal_discreteTVDist_codec_after_prover_le_cost_bad decoderBias ambient hnd V P
    traceMap
    (default : QState) ∅ (TraceNabla.MirrorsQueryLog_empty_nil)
  have hm := hyb1Stack_eq_rawLogged false ambient P (default : QState) PUnit.unit ∅
  change mx = _ at hm
  have hv' : ENNReal.ofReal (discreteTVDist (mx >>= f) (mx >>= g)) ≤
      (∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) +
      Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
             (P >>= fun sp => runForwardVerifierWide δ V sp.1 sp.2) (default : QState)
             ∅}[BadEventDS.E r.1.2.1.trace] := by
    rw [hm]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    simpa only [prEvent_norm] using hv
  have ht := ENNReal.ofReal_le_ofReal (discreteTVDist.triangle (mx >>= f) (mx >>= g) (my >>= g))
  rw [ENNReal.ofReal_add (discreteTVDist.nonneg _ _) (discreteTVDist.nonneg _ _)] at ht
  exact ht.trans ((add_le_add hv' hs).trans_eq (by ac_rfl))

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible Salt] in
/-- Quantitative lazy-game bound with no residual probability or coupling premises. -/
theorem ofReal_discreteTVDist_codec_lazy_games_le_global_bad
    (decoderBias : Codec.DecoderBias codec)
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {th tp tpi : ℕ}
    (h : IsProverQueryBound P th tp tpi)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) GSpec) :
    ENNReal.ofReal (discreteTVDist
      (hybridGameDist (T_H := T_H) (T_P := T_P) (init := pure ∅)
        (impl := verifierMessageCacheWideImpl false ambient) (hyb1GImpl (δ := δ)) V P traceMap)
      (hybridGameDist (T_H := T_H) (T_P := T_P) (init := pure ∅)
        (impl := verifierMessageCacheWideImpl true ambient) (hyb1GImpl (δ := δ)) V P traceMap)) ≤
      ENNReal.ofReal ((tp : ℝ) * (⨆ i, (decoderBias.bound i : ℝ))) +
      (∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) +
      ((Hyb0Hyb1.hybridQueryBudget th tp tpi (L_totalRateBlocks (U := U) δ pSpec) *
        Hyb0Hyb1.hybridQueryBudget th tp tpi (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞) /
          BadEventDS.capacitySpaceSize (U := U) := by
  classical
  let : DecidablePred
      (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :=
    fun _ => Classical.propDecidable _
  refine (ofReal_discreteTVDist_codec_lazy_games_le_cost_bad decoderBias
    ambient hnd V P h.2.1 traceMap).trans ?_
  exact add_le_add_right (probEvent_codec_full_execution_bad_le
    (T_H := T_H) (T_P := T_P) false ambient V P h) _

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible Salt] in
/-- Combined-query budget version: the prover contributes at most `t` counted calls. -/
theorem ofReal_discreteTVDist_codec_lazy_games_le_global_bad_total
    (decoderBias : Codec.DecoderBias codec)
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {t : ℕ}
    (h : IsQueryBoundP P
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) GSpec) :
    ENNReal.ofReal (discreteTVDist
      (hybridGameDist (T_H := T_H) (T_P := T_P) (init := pure ∅)
        (impl := verifierMessageCacheWideImpl false ambient) (hyb1GImpl (δ := δ)) V P traceMap)
      (hybridGameDist (T_H := T_H) (T_P := T_P) (init := pure ∅)
        (impl := verifierMessageCacheWideImpl true ambient) (hyb1GImpl (δ := δ)) V P traceMap)) ≤
      ENNReal.ofReal ((t : ℝ) * (⨆ i, (decoderBias.bound i : ℝ))) +
      (∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) +
      ((Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) *
        Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞) /
          BadEventDS.capacitySpaceSize (U := U) := by
  classical
  let : DecidablePred
      (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :=
    fun _ => Classical.propDecidable _
  refine (ofReal_discreteTVDist_codec_lazy_games_le_cost_bad decoderBias ambient hnd V P
    (OracleComp.IsQueryBoundP.of_imp (fun q hq => by
      rcases q with q | q <;> simp_all [isProverPermQuery,
        Hyb0Hyb1.isProverDSQuery]) h) traceMap).trans ?_
  exact add_le_add_right (probEvent_codec_full_execution_bad_le_total
    (T_H := T_H) (T_P := T_P) false ambient V P h) _

end DuplexSpongeFS.KeyLemma
