/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.InitialCost

/-!
# Public verifier continuation cost for Claim 5.22

The inherited-state estimate survives the actual hybrid's rejection convention,
tagged logs, and line-4 trace transformation by data processing.
-/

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
local notation "Wide" => oSpec + D2SVerifierMessagePlusUnitOracle (U := U) GSpec
local notation "Cache" => OracleSpec.QueryCache GSpec

noncomputable local instance publicVerifierCostSampleable : SampleableType U :=
  (SampleableType.ofFintype _)

/-- Post-processing of a complete logged verifier outcome, independent of its handler. -/
noncomputable def codecSwitchVerifierPost
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) GSpec)
    (stmt : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (log : QueryLog Wide)
    (r : (Option ((Option StmtOut × QState) × PUnit) × QueryLog Wide) × Cache) :=
  hybPostProcess (δ := δ) traceMap (some
    (stmt, (match r.1.1 with | none => none | some t => t.1.1), π,
      (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log).map
        (fun e => (SourceTag.prover, e)) ++
      (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) r.1.2).map
        (fun e => (SourceTag.verifier, e))))

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
-- Bound elaboration of the nested `simulateQ` and logging transformer normal form.
set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] in
/-- The actual successful-prover continuation is the full verifier stack followed
by a common post-processing kernel. Verifier abort is retained as rejection. -/
theorem codecSwitchVerifierCont_eq_stack_bind
    (impl : QueryImpl Wide (StateT Cache ProbComp))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) GSpec)
    (stmt : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (qs : QState) (u : PUnit) (log : QueryLog Wide) (cache : Cache) :
    hyb3VerifierCont impl (hyb1GImpl (δ := δ)) V traceMap
      (some (((stmt, π), qs), u), log) cache =
    hyb3Stack impl (hyb1GImpl (δ := δ)) (runForwardVerifierWide δ V stmt π) qs u cache >>=
      codecSwitchVerifierPost traceMap stmt π log := by
  rw [hyb3VerifierCont, hybridGameTailO_some]
  unfold hybridGameTail
  rw [ProgramLogic.Relational.optionT_run_liftM_bind, simulateQ_bind, StateT.run'_eq,
    StateT.run_bind, map_bind, bind_assoc]
  unfold hyb3Stack
  apply bind_congr
  rintro ⟨⟨vt, vlog⟩, cache'⟩
  cases vt with
  | none =>
    simp only [OptionT.run_pure, simulateQ_pure, StateT.run_pure, map_pure, pure_bind]
    rfl
  | some t =>
    rcases t with ⟨⟨out, next⟩, memo⟩
    simp only [OptionT.run_pure, simulateQ_pure, StateT.run_pure, map_pure, pure_bind]
    rfl

omit [VCVCompatible Salt] in
-- Keep the public-to-logged transport within the same elaboration budget.
set_option backward.isDefEq.respectTransparency false in
/-- The public verifier continuation costs the sum of round biases plus its single
terminal bad-event probability, from any inherited state that mirrors its trace. -/
theorem ofReal_discreteTVDist_codec_verifier_cont_le_cost_bad
    (decoderBias : Codec.DecoderBias codec)
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) GSpec)
    (stmt : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (qs : QState) (u : PUnit) (log : QueryLog Wide) (cache : Cache)
    (hm : qs.trΔ.MirrorsQueryLog qs.trace) :
    ENNReal.ofReal (discreteTVDist
      (hyb3VerifierCont (verifierMessageCacheWideImpl false ambient) (hyb1GImpl (δ := δ))
        V traceMap (some (((stmt, π), qs), u), log) cache)
      (hyb3VerifierCont (verifierMessageCacheWideImpl true ambient) (hyb1GImpl (δ := δ))
        V traceMap (some (((stmt, π), qs), u), log) cache)) ≤
    (∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) +
      Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
             (runForwardVerifierWide δ V stmt π) qs cache}[BadEventDS.E r.1.2.1.trace] := by
  rw [codecSwitchVerifierCont_eq_stack_bind, codecSwitchVerifierCont_eq_stack_bind]
  exact (ENNReal.ofReal_le_ofReal (discreteTVDist.bind_le _ _ _)).trans
    ((ENNReal.ofReal_le_ofReal (hyb1Stack_tvDist_le_rawLogged ambient
      (runForwardVerifierWide δ V stmt π) qs u cache)).trans
      (inheritedVerifier_logged_le decoderBias ambient hnd V stmt π qs cache hm))

omit [VCVCompatible StmtIn] in
/-- Combined-query budget version: the prover contributes at most `t` counted calls. -/
theorem probEvent_codec_full_execution_bad_le_total
    (fiber : Bool) (ambient : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {t : ℕ}
    (h : IsQueryBoundP P
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t) :
    Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl fiber ambient)
           (P >>= fun sp => runForwardVerifierWide δ V sp.1 sp.2)
           (D2SRateOnlyObserverState.initial (δ := δ) (T_H := T_H) (T_P := T_P)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U)).normal.state ∅}[BadEventDS.E r.1.2.1.trace]
           ≤
      ((Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) *
        Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞) /
          BadEventDS.capacitySpaceSize (U := U) := by
  classical
  have hb := probEvent_verifierMessageRawLogged_terminalBad_le fiber ambient
    (P >>= fun sp => runForwardVerifierWide δ V sp.1 sp.2)
    (p := Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
    (fun _ => trivial) (Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec))
    (D2SRateOnlyObserverState.initial (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) ∅ 0
    (D2SRateOnlyObserverState.initial_baseTrace_length
      (δ := δ) (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)).le
    (Hyb0Hyb1.isQueryBoundP_dsQuery_prover_bind_verifier_total P V h)
  simpa only [mul_zero, zero_add] using hb

omit [VCVCompatible StmtIn] in
/-- The single bad-event charge for the complete prover-verifier execution. The
observer retains a bad prefix even when a later oracle-wrapper query aborts. -/
theorem probEvent_codec_full_execution_bad_le
    (fiber : Bool) (ambient : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {th tp tpi : ℕ}
    (h : IsProverQueryBound P th tp tpi) :
    Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl fiber ambient)
           (P >>= fun sp => runForwardVerifierWide δ V sp.1 sp.2)
           (D2SRateOnlyObserverState.initial (δ := δ) (T_H := T_H) (T_P := T_P)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U)).normal.state ∅}[BadEventDS.E r.1.2.1.trace]
           ≤
      ((Hyb0Hyb1.hybridQueryBudget th tp tpi (L_totalRateBlocks (U := U) δ pSpec) *
        Hyb0Hyb1.hybridQueryBudget th tp tpi (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞) /
          BadEventDS.capacitySpaceSize (U := U) := by
  simpa only [Hyb0Hyb1.hybridQueryBudget, Nat.zero_add, Nat.add_zero, Nat.add_assoc,
    Nat.add_left_comm, Nat.add_comm] using
    probEvent_codec_full_execution_bad_le_total (T_H := T_H) (T_P := T_P)
      fiber ambient V P
      (Hyb0Hyb1.isQueryBoundP_dsQuery_of_isProverQueryBound P h)

omit [VCVCompatible StmtIn] in
/-- Averaging the verifier's bad probability over successful prover outcomes is
bounded by the bad probability of the combined run. Aborted prover runs contribute
zero on the left, but retain their trace on the right. -/
theorem expected_codec_verifier_bad_le_full_execution
    (fiber : Bool) (ambient : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (qs : QState) (cache : Cache) :
    (∑' r, Pr{let z ← statefulRawLoggedRun ambient
                  (verifierMessageCacheRawImpl fiber ambient) P qs cache}[z = r] *
      (match r.1.1 with
       | none => 0
       | some sp => Pr{let z ← statefulRawLoggedRun ambient
                           (verifierMessageCacheRawImpl fiber ambient)
                           (runForwardVerifierWide δ V sp.1 sp.2) r.1.2.1 r.1.2.2}[BadEventDS.E
                           z.1.2.1.trace])) ≤
    Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl fiber ambient)
           (P >>= fun sp => runForwardVerifierWide δ V sp.1 sp.2) qs cache}[BadEventDS.E
           r.1.2.1.trace] := by
  rw [statefulRawLoggedRun_bind, OracleComp.prEvent_bind_eq_tsum]
  apply tsum_le_tsum
  rintro ⟨⟨result, next, cache'⟩, log⟩
  apply mul_le_mul_right
  cases result with
  | none => exact zero_le
  | some sp => simp only [prEvent_map]; exact le_rfl

-- Specify the retained prover outcome explicitly to keep `simulateQ` elaboration bounded.
set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible Salt] in
/-- Under the uniform prover law, changing the verifier handler costs the round sum
and one unconditional bad-event probability for the combined execution. -/
theorem ofReal_discreteTVDist_codec_after_prover_le_cost_bad
    (decoderBias : Codec.DecoderBias codec)
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) GSpec)
    (qs : QState) (cache : Cache) (hm : qs.trΔ.MirrorsQueryLog qs.trace) :
    let mx := statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient) P qs cache
    let finish := fun (fiber : Bool)
      (r : (Option (StmtIn × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) × QState × Cache) ×
        QueryLog Wide) =>
      hyb3VerifierCont (verifierMessageCacheWideImpl fiber ambient) (hyb1GImpl (δ := δ)) V traceMap
        (r.1.1.map (fun sp => ((sp, r.1.2.1), PUnit.unit)), r.2) r.1.2.2
    ENNReal.ofReal (discreteTVDist (mx >>= finish false) (mx >>= finish true)) ≤
      (∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) +
      Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
             (P >>= fun sp => runForwardVerifierWide δ V sp.1 sp.2) qs cache}[BadEventDS.E
             r.1.2.1.trace] := by
  dsimp only
  let charge := fun
      (r : (Option (StmtIn × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) × QState × Cache) ×
        QueryLog Wide) =>
      match r.1.1 with
      | none => (0 : ℝ≥0∞)
      | some sp => Pr{let z ← statefulRawLoggedRun ambient
                          (verifierMessageCacheRawImpl false ambient)
                          (runForwardVerifierWide δ V sp.1 sp.2) r.1.2.1 r.1.2.2}[BadEventDS.E
                          z.1.2.1.trace]
  refine (ofReal_tvDist_bind_left_le_const_add_expected _ _ _
    (∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) charge ?_).trans ?_
  · rintro ⟨⟨result, next, cache'⟩, log⟩ hr
    have hs : (result, next, cache') ∈ support
        (statefulRawRun ambient (verifierMessageCacheRawImpl false ambient) P qs cache) := by
      rw [← statefulRawLoggedRun_fst, support_map]
      exact ⟨((result, next, cache'), log), hr, rfl⟩
    have hn := statefulRawRun_mirrors ambient (verifierMessageCacheRawImpl false ambient)
      P qs cache hm (result, next, cache') hs
    cases result with
    | none =>
      simp only [Option.map_none, hyb3VerifierCont_none, discreteTVDist.self, ENNReal.ofReal_zero]
      exact zero_le
    | some sp =>
      exact ofReal_discreteTVDist_codec_verifier_cont_le_cost_bad decoderBias ambient hnd V
        traceMap sp.1 sp.2
        next PUnit.unit log cache' hn
  · exact add_le_add_right
      (expected_codec_verifier_bad_le_full_execution false ambient V P qs cache) _

end DuplexSpongeFS.KeyLemma
