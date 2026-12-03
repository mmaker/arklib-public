/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Agreement
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.Joint
public import VCVio.EvalDist.ProbabilityBounds

/-!
# Global verifier-walk failure

The observer below samples the real prover phase and the inherited-state verifier walk.
Its Boolean records failure of `GoodWalkOutcome`, not yet the raw-log event `E`.
Proving their required containment is a separate obligation: these events are not identified
by definition. In particular, an aborted prover does not run the verifier or contribute a
disagreement. The sampled carrier and prover history are never conditioned on being good.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ENNReal

namespace DuplexSpongeFS.KeyLemma

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [codec : Codec pSpec U]
  {δ : ℕ} {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

noncomputable local instance globalWalkFailureSampleable : SampleableType U :=
  (SampleableType.ofFintype _)

/-- Observe the real inherited-state verifier walk; a prover abort has no verifier failure. -/
noncomputable def hyb34WalkFailure
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (p : HybProverOutcome (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
      (U := U) (T_H := T_H) (T_P := T_P) (δ := δ)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec) (D2SAlgoMemo StmtIn U δ Salt pSpec) ×
      (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)) :
    ProbComp Bool :=
  match p.1.1 with
  | none => pure false
  | some y =>
    (fun a => decide (¬ GoodWalkOutcome (oSpec := oSpec) p.2
      (d2sAlgoRepackage (Salt := Salt) y) a)) <$>
      hyb3Stack (T_H := T_H) (T_P := T_P) (saltedHybImpl (Salt := Salt) oSpecImpl)
        (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
        (hyb3WalkComp (oSpec := oSpec) (δ := δ) y.1.1.1 y.1.1.2) y.1.2 y.2 p.2

/-- The unconditional walk-failure distribution, with the complete prover phase retained. -/
noncomputable def hyb34GlobalWalkFailure
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) : ProbComp Bool := do
  let k ← D_IP_salted.sample (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec)
  let p ← (simulateQ
    (hybVerifierMessageImpl (oSpec := oSpec) (U := U) oSpecImpl)
    (hybProverPhase (T_H := T_H) (T_P := T_P)
      (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) P)).run k
  hyb34WalkFailure (Salt := Salt) oSpecImpl p

/-- The complete inherited prover outcome, raw log, and sampled carrier. -/
abbrev Hyb34InheritedState :=
  HybProverOutcome (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
    (U := U) (T_H := T_H) (T_P := T_P) (δ := δ)
    (fsVerifierMessageOracle (StmtIn × Salt) pSpec) (D2SAlgoMemo StmtIn U δ Salt pSpec) ×
    QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- At each inherited prover outcome, the native relational proof charges only failure of
that outcome's actual walk. A prover abort halts both continuations. -/
lemma ofReal_tvDist_hyb34Continuation_le_walkFailure (ambient : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (p : Hyb34InheritedState (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
      (δ := δ) (U := U) (Salt := Salt) (T_H := T_H) (T_P := T_P)) :
    ENNReal.ofReal (discreteTVDist
      (hyb3VerifierCont (saltedHybImpl (Salt := Salt) ambient)
        (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)) V
        (hyb3TraceTranslation (Salt := Salt) (oSpec := oSpec)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) p.1 p.2)
      (hyb4VerifierCont (saltedHybImpl (Salt := Salt) ambient) V
        (p.1.1.map (d2sAlgoRepackage (Salt := Salt)), p.1.2) p.2)) ≤
      Pr{let b ← hyb34WalkFailure (Salt := Salt) ambient p}[b = true] := by
  obtain ⟨⟨o, log⟩, kc⟩ := p
  cases o with
  | none =>
    simp only [Option.map_none, hyb3VerifierCont_none, hyb4VerifierCont_none,
      discreteTVDist.self, ENNReal.ofReal_zero]
    exact zero_le
  | some y =>
    have bound := OracleComp.MeasureRelational.ofReal_discreteTVDist_map_bind_le_bad
      (hyb3Stack (T_H := T_H) (T_P := T_P) (saltedHybImpl (Salt := Salt) ambient)
        (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt))
        (hyb3WalkComp (oSpec := oSpec) (δ := δ) y.1.1.1 y.1.1.2) y.1.2 y.2 kc)
      (hyb3Epilogue (saltedHybImpl (Salt := Salt) ambient) V y.1.1.1)
      (hyb4VerifierRun (U := U) (saltedHybImpl (Salt := Salt) ambient) V
        (d2sAlgoRepackage (Salt := Salt) y) kc)
      (GoodWalkOutcome (oSpec := oSpec) kc (d2sAlgoRepackage (Salt := Salt) y))
      (fun q => hyb3RunPost (δ := δ) (Salt := Salt) y.1.1.1 y.1.1.2 log q.1)
      (fun q => hyb4RunPost (U := U) (d2sAlgoRepackage (Salt := Salt) y) log q.1)
      (fun q hq => evalDistEq_iff_evalDist_eq.mpr <| by
        let : MeasurableSpace (Option (BasicFiatShamirGameOutput (oSpec := oSpec)
          (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := ⊤
        rw [hyb3Epilogue_of_good ambient V y.1.1.1 (d2sAlgoRepackage (Salt := Salt) y)
          rfl kc q hq, hyb4VerifierRun_eq_ambientPost ambient V _ kc]
        simp only [Functor.map_map]
        congr 2
        funext r
        exact runPost_eq_of_good _ _ _ rfl kc log q hq r)
    simpa only [Option.map_some, hyb3VerifierCont_some_eq, hyb4VerifierCont_some_eq,
      hyb3VerifierRun_eq_walk_ambient, hyb34WalkFailure, prEvent_map, decide_eq_true_eq]
      using bound
/-- Supporting lemma for **[CO25, Claim 5.24]**. The actual hybrid distance is controlled by failure
of the unconditional verifier walk. The remaining probability theorem must charge the prover's bad
history as well as the walk. -/
theorem ofReal_tvDist_hyb3_hyb4_le_globalWalkFailure (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    ENNReal.ofReal (discreteTVDist
      (hyb3 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) oSpecImpl V P)
      (hyb4 (δ := δ) (Salt := Salt) oSpecImpl V P
        (d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)))) ≤
      Pr{let b ← hyb34GlobalWalkFailure (Salt := Salt) (T_H := T_H) (T_P := T_P) oSpecImpl P}[
        b = true] := by
  classical
  let worlds : ProbComp (Hyb34InheritedState (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
      (δ := δ) (U := U) (Salt := Salt) (T_H := T_H) (T_P := T_P)) := do
    let k ← D_IP_salted.sample (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec)
    (simulateQ (saltedHybImpl (Salt := Salt) oSpecImpl)
      (hybProverPhase (T_H := T_H) (T_P := T_P)
        (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)) P)).run k
  have bound := discreteTVDist.ofReal_bind_bind_le_prEvent worlds
    (fun p => hyb3VerifierCont (saltedHybImpl (Salt := Salt) oSpecImpl)
      (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)) V
      (hyb3TraceTranslation (Salt := Salt) (oSpec := oSpec)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) p.1 p.2)
    (fun p => hyb4VerifierCont (saltedHybImpl (Salt := Salt) oSpecImpl) V
      (p.1.1.map (d2sAlgoRepackage (Salt := Salt)), p.1.2) p.2)
    (hyb34WalkFailure (Salt := Salt) oSpecImpl) (fun b => b = true)
    (ofReal_tvDist_hyb34Continuation_le_walkFailure oSpecImpl V)
  have leftGame : (worlds >>= fun p =>
      hyb3VerifierCont (saltedHybImpl (Salt := Salt) oSpecImpl)
        (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)) V
        (hyb3TraceTranslation (Salt := Salt) (oSpec := oSpec)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) p.1 p.2) =
      hyb3 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P) oSpecImpl V P := by
    change _ = D_IP_salted.sample (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) >>= _
    simp only [worlds, bind_assoc]
    congr 1
    funext k
    exact (hybridGameBody_peel _ _ _ _ _ k).symm
  have rightGame : (worlds >>= fun p => hyb4VerifierCont (saltedHybImpl (Salt := Salt) oSpecImpl) V
      (p.1.1.map (d2sAlgoRepackage (Salt := Salt)), p.1.2) p.2) =
      hyb4 (δ := δ) (Salt := Salt) oSpecImpl V P
        (d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)) := by
    change _ = D_IP_salted.sample (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) >>= _
    simp only [worlds, bind_assoc]
    congr 1
    funext k
    exact (basicFSGameBody_peel_d2sAlgo _ _ _ k).symm
  have failure : hyb34GlobalWalkFailure (Salt := Salt) (T_H := T_H) (T_P := T_P)
      oSpecImpl P = worlds >>= hyb34WalkFailure (Salt := Salt) oSpecImpl := by
    simp [worlds, hyb34GlobalWalkFailure, bind_assoc, saltedHybImpl]
  rwa [leftGame, rightGame, ← failure] at bound

end DuplexSpongeFS.KeyLemma
