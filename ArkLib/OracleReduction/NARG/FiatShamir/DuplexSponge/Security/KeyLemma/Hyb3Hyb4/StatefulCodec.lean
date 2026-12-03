/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.CodecTotalization
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.StatefulBadStep

/-!
# Stateful probability interpretation of the guarded codec bridge

The private state consists of the codec memo and sampled verifier message carrier. Auxiliary
draws preserve both components, supplying the hypotheses of the stateful first-bad bound.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {StmtIn U Salt : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ} [SaltCodec U δ Salt]
  [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  {ι : Type} {oSpec : OracleSpec ι}

noncomputable local instance codecStatefulSampleable : SampleableType U :=
  (SampleableType.ofFintype _)
local notation "Memo" => D2SAlgoMemo StmtIn U δ Salt pSpec
local notation "RawSpec" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "Target" => D2SVerifierMessagePlusUnitOracle (U := U)
  (fsVerifierMessageOracle (StmtIn × Salt) pSpec)

/-- Run the total codec interpreter with its memo and the actual sampled oracle carrier. -/
noncomputable def codecStatefulImpl (ambient : QueryImpl oSpec ProbComp) :
    QueryImpl RawSpec
      (StateT (Memo × (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)) ProbComp) :=
  ⟨fun q state =>
    (fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ (hybVerifierMessageImplR (oSpec := oSpec) (U := U) ambient)
        ((totalRawCodecImpl (Salt := Salt) q).run state.1)).run state.2⟩

/-- Auxiliary answer distributions; the codec branch is unused by the auxiliary law. -/
noncomputable def codecAuxAnswers : QueryImpl RawSpec ProbComp := ⟨fun
  | .inl q => pure (Vector.replicate (verifierMessageSize (pSpec := pSpec) q.1) 0)
  | .inr (.inl _) => $ᵗ U
  | .inr (.inr k) => query (spec := unifSpec) k⟩

omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
private theorem totalRawCodecImpl_aux_run
    (aux : ((Unit →ₒ U) + unifSpec).Domain) (memo : Memo) :
    (totalRawCodecImpl (Salt := Salt) (Sum.inr aux)).run memo =
      (fun a => (a, memo)) <$> (query (spec := Target) (Sum.inr aux) : OracleComp Target _) := rfl

set_option backward.isDefEq.respectTransparency false in
omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Auxiliary draws leave both the memo and the sampled carrier unchanged. -/
theorem codecStatefulImpl_aux
    (ambient : QueryImpl oSpec ProbComp) (t : (RawSpec).Domain)
    (ht : ¬ isD2SCodecRequest t)
    (state : Memo × (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)) :
    (codecStatefulImpl ambient t).run state =
      (fun a => (a, state)) <$> codecAuxAnswers t := by
  rcases t with q | aux
  · exact False.elim (ht trivial)
  · change (fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ (hybVerifierMessageImplR (oSpec := oSpec) (U := U) ambient)
        ((totalRawCodecImpl (Salt := Salt) (Sum.inr aux)).run state.1)).run state.2 = _
    rw [totalRawCodecImpl_aux_run]
    simp only [simulateQ_map, HasQuery.instOfMonadLift_query, simulateQ_spec_query,
      StateT.run_map, Functor.map_map]
    rcases aux with u | k
    · rw [hybVerifierMessageImplR_unit_run (pSpec := pSpec) (Salt := Salt) (StmtIn := StmtIn)
        (U := U) (oSpec := oSpec) ambient u state.2]
      simp only [codecAuxAnswers, d2sUnitSampleImpl, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind]
      rfl
    · rw [hybVerifierMessageImplR_unif_run (pSpec := pSpec) (Salt := Salt) (StmtIn := StmtIn)
        (U := U) (oSpec := oSpec) ambient k state.2]
      simp only [codecAuxAnswers, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rfl

omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- The unit sampler has exactly the uniform distribution required by the first-bad engine. -/
theorem codecStatefulImpl_unit
    (ambient : QueryImpl oSpec ProbComp)
    (state : Memo × (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)) :
    (codecStatefulImpl ambient (Sum.inr (Sum.inl ()))).run state =
      (fun u => (u, state)) <$> ($ᵗ U : ProbComp U) :=
  codecStatefulImpl_aux ambient _ (by simp [isD2SCodecRequest]) state

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Instantiation of the quadratic bound with the concrete codec memo and carrier. -/
theorem probEvent_codecStatefulRawRun_terminalBad_le
    {T_H T_P α : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (ambient : QueryImpl oSpec ProbComp)
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    {p : (oSpec + duplexSpongeOracle StmtIn U).Domain → Prop} [DecidablePred p]
    (hp : ∀ q, p (.inr q)) (fuel : ℕ)
    (observer : D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (memo : Memo) (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) (j : ℕ)
    (hlen : (getBaseTrace observer.normal.state.trace).length ≤ j)
    (hbound : IsQueryBoundP P p fuel) :
    Pr{let result ← statefulRawRun ambient (codecStatefulImpl
            ambient) P observer.normal.state (memo, kc)}[BadEventDS.E result.2.1.trace] ≤
      ((fuel * (2 * j + fuel) : ℕ) : ℝ≥0∞) / BadEventDS.capacitySpaceSize (U := U) :=
  probEvent_statefulRawRun_terminalBad_le ambient (codecStatefulImpl ambient) codecAuxAnswers
    (codecStatefulImpl_aux ambient) (codecStatefulImpl_unit ambient)
    P hp fuel observer (memo, kc) j hlen hbound

set_option backward.isDefEq.respectTransparency false in
omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Combining memo and carrier into one state preserves the exact interpreted
computation, not merely its support or terminal event. -/
theorem simulateQ_codecStatefulImpl_run
    {α : Type} (ambient : QueryImpl oSpec ProbComp) (P : OracleComp RawSpec α)
    (memo : Memo) (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :
    (simulateQ (codecStatefulImpl ambient) P).run (memo, kc) =
      (fun r => (r.1.1, (r.1.2, r.2))) <$>
        (simulateQ (hybVerifierMessageImplR (oSpec := oSpec) (U := U) ambient)
          ((simulateQ (totalRawCodecImpl (Salt := Salt)) P).run memo)).run kc := by
  change (simulateQ ((hybVerifierMessageImplR (oSpec := oSpec) (U := U) ambient).mapStateTBase
    (totalRawCodecImpl (Salt := Salt))).flattenStateT P).run (memo, kc) = _
  rw [simulateQ_flattenStateT_run, ← QueryImpl.simulateQ_mapStateTBase_run,
    map_eq_bind_pure_comp]
  rfl

end DuplexSpongeFS.KeyLemma
