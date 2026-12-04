/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Security.PrivateCoins
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Soundness
import all Init.Control.State

/-!
# Knowledge Soundness of Duplex Sponge Fiat–Shamir ([CO25, §6])

This file formalizes Construction 6.3's reduction with an extractor that receives both query
logs and may use randomness and oracle queries. It uses the Section 5 distance and query
bounds from `KeyLemma.lean`.
It does not establish the deterministic, prover-trace-only contract of [CO25, Definition 3.6].
The extractor is non-rewinding (no prover handle); this is not a running-time guarantee.
SR extraction may query the protocol's stateless base handler `oSpecImpl`; trace conversion
uses a separate alphabet sampler. No purity assumption is imposed on the SR extractor.
`PrivateCoins.dsfsSRExtractor oSpecImpl E` constructs the DSFS extractor from a named SR
extractor `E`. The probability bound
`duplex_sponge_fiat_shamir_knowledge_soundness_withExtractor` in
`Security/Soundness.lean` is the reduction step used by the canonical ordinary-IP theorem.

## Supported public result

The canonical theorem `publicCoin_knowledge_soundness` is in `Security/Ordinary.lean` and
quantifies security parameter, instance-size bound and public-query budget. This module
contains its supporting arguments.

- **[CO25, Theorem 6.2]** The ordinary SR knowledge-soundness hypothesis supplies an extractor
  family for the DSFS theorem, with the Section 5 additive error under `NondegenerateRounds`.
- `dsfsNonRewindingKS_of_basicFS_fixedExtractor` bounds the failure probability for the supplied
  extractor and preserves the combined prover budget through every hybrid hop.

The shared adaptive NARG experiment records the statement chosen by the malicious prover,
the verifier decision, and the extracted witness. The canonical theorem restricts the entire
failure event to instances of size at most the supplied public size bound.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.KeyLemma CanonicalFS

/-- Interpret a hybrid extractor using its stateless sampler, then embed its private computation
into the shared NARG experiment. -/
def liftInterpretedExtractor
    {ι κ X Proof Wit : Type} {spec : OracleSpec ι} {extractorSpec : OracleSpec κ}
    (extractorImpl : QueryImpl extractorSpec ProbComp)
    (E : X → Proof → QueryLog spec → QueryLog spec → OptionT (OracleComp extractorSpec) Wit) :
    NARG.Extractor spec X Wit Proof :=
  liftNARGExtractor fun x π trP trV => OptionT.mk (simulateQ extractorImpl (E x π trP trV).run)

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

section

noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)
noncomputable local instance (i : pSpec.ChallengeIdx) : SampleableType (pSpec.Challenge i) :=
  (SampleableType.ofFintype _)

/-- The DSFS **knowledge-soundness game** (query-bounded).
Runs the malicious argument prover and the DSFS verifier, then runs the non-rewinding extractor
on the NARG string and combined query log. -/
noncomputable def dsfsKSGameDist
    {κE : Type} {extractorSpec : OracleSpec κE}
    (extractorImpl : QueryImpl extractorSpec ProbComp)
    -- The helper interface can include trace-conversion sampling and base-oracle queries.
    (dsfsExtractor : StmtIn →
      FullTranscript ⟨!v[.P_to_V], !v[DSFSTypedNARGString (pSpec := pSpec) (U := U) δ]⟩ →
      QueryLog (oSpec + duplexSpongeOracle StmtIn U) →
      QueryLog (oSpec + duplexSpongeOracle StmtIn U) →
        OptionT (OracleComp extractorSpec) WitIn)
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) :
    ProbComp (StmtIn × Option WitIn × Option StmtOut) := do
  -- The prover and the verifier run against one sampled oracle family `(h, p)` (`hyb0Init`),
  -- the carrier state of `hyb0Impl`. Extraction receives their separate logs, not that
  -- state. For the SR-derived extractor, `extractorImpl` combines the protocol's same
  -- stateless base handler with the trace-conversion sampler.
  let ⟨stmtIn, nargString, proveLog, stmtOut?, verifyLog⟩ ←
    (simulateQ (hyb0Impl oSpecImpl) (do
      let ⟨⟨stmtIn, nargString⟩, proveLog⟩ ← (simulateQ loggingOracle maliciousProver).run
      let ⟨stmtOut?, verifyLog⟩ ←
        (simulateQ loggingOracle (runForwardVerifierWide δ V stmtIn nargString)).run
      pure (stmtIn, nargString, proveLog, stmtOut?, verifyLog))).run' (← hyb0Init)
  let witIn? ← simulateQ extractorImpl
    (dsfsExtractor stmtIn
      (Fin.cons nargString (fun i => i.elim0) :
        FullTranscript ⟨!v[.P_to_V], !v[DSFSTypedNARGString (pSpec := pSpec) (U := U) δ]⟩)
      proveLog verifyLog).run
  pure (stmtIn, witIn?, stmtOut?)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] in
/-- **§6.2 de-abort lemma (KS).**  The de-aborted, tagged §5.8 game `dsfsGame` equals the *raw*
prover/verifier result, including both query logs, composed with de-abort and source tagging.
Construction 6.3's `E_std` consumes those logs, so they remain part of this exact bridge.
-/
theorem dsfsGame_run_eq_deabortTag
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) :
    (dsfsGame (δ := δ) V maliciousProver :
        OracleComp (oSpec + duplexSpongeOracle StmtIn U)
          (Option (DSFSGameOutput (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
            (pSpec := pSpec) (U := U) (δ := δ))))
      = (fun five : StmtIn × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
            QueryLog (oSpec + duplexSpongeOracle StmtIn U) × Option StmtOut ×
            QueryLog (oSpec + duplexSpongeOracle StmtIn U) =>
          some ((five.1, five.2.2.2.1, five.2.1,
              five.2.2.1.map (fun e => (SourceTag.prover, e)) ++
                five.2.2.2.2.map (fun e => (SourceTag.verifier, e))) :
              DSFSGameOutput (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
                (pSpec := pSpec) (U := U) (δ := δ)))
        <$> (do
          let ⟨⟨stmtIn, nargString⟩, proveLog⟩ ← (simulateQ loggingOracle maliciousProver).run
          let ⟨stmtOut?, verifyLog⟩ ←
            (simulateQ loggingOracle (runForwardVerifierWide δ V stmtIn nargString)).run
          pure (stmtIn, nargString, proveLog, stmtOut?, verifyLog)) := by
  change OptionT.run (dsfsGame (δ := δ) V maliciousProver) = _
  unfold dsfsGame
  simp only [OptionT.liftM_def, OptionT.run_bind, Option.elimM, OptionT.run_lift,
    OptionT.run_pure, bind_assoc, pure_bind, Option.elim_some, map_bind, map_pure]

/-- Run the prover and verifier, returning their result and public logs for Hyb₄ extraction. -/
def hyb4KSProverVerifierExp
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StmtIn × FSSaltedNARGString pSpec Salt ×
        QueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec) × Option StmtOut ×
        QueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)) := do
  let ⟨stmtAndNARGString?, proveLogRaw⟩ ←
    (simulateQ loggingOracle (d2sAlgoTransform maliciousProver)).run
  let stmtAndNARGString := stmtAndNARGString?.getD (defaultFSSaltedOutput (U := U) (δ := δ))
  let ⟨stmtOut?, verifyLogRaw⟩ ←
    (simulateQ loggingOracle (basicFSVerifierComp V stmtAndNARGString)).run
  pure (stmtAndNARGString.1, stmtAndNARGString.2,
    filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) proveLogRaw,
    stmtOut?,
    filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) verifyLogRaw)
/-- Run the same prover and verifier in the reassociated NARG oracle model,
with private sampling. -/
def basicFSKSProverVerifierExp
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    OracleComp (((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StmtIn × FSSaltedNARGString pSpec Salt ×
        QueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec) × Option StmtOut ×
        QueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)) := do
  let ⟨⟨x, π⟩, tr⟩ ←
    (simulateQ loggingOracle
      (nargInducedProver maliciousProver d2sAlgoTransform)).run
  let ⟨stmtOut?, trV⟩ ← liftCompRight (extraSpec := ((Unit →ₒ U) + unifSpec))
    (simulateQ loggingOracle (fsSaltedVerify V x π).run).run
  pure (x, π, tr.snd, stmtOut?, trV)

omit [SpongeUnit U] [SpongeSize U] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
theorem simulateQ_coinVerifierLog_eq_hyb4VerifierLog
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (x : StmtIn) (π : FSSaltedNARGString pSpec Salt) :
    simulateQ
        ((d2sPrivateImpl (U := U)).addLift
          (srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) oSpecImpl +
          (srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))))
        (liftCompRight (extraSpec := ((Unit →ₒ U) + unifSpec))
          (simulateQ loggingOracle (fsSaltedVerify V x π).run).run) =
      (fun p => (p.1,
        filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) p.2)) <$>
        simulateQ (srHyb4Impl (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec)
          (U := U) oSpecImpl)
          (simulateQ loggingOracle (basicFSVerifierComp V (x, π))).run := by
  unfold basicFSVerifierComp
  rw [← simulateQ_map, filter_withQueryLog_simulateQ_liftFS]
  have hHandler := expVerifyHandler_eq_hybVerifierMessageImpl_compose_liftFS
    (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) (U := U) oSpecImpl
  rw [hybVerifierMessageImpl_eq_srAddLift] at hHandler
  let X := (simulateQ loggingOracle (fsSaltedVerify V x π).run).run
  unfold liftCompRight
  simp only [QueryImpl.addLift_def, QueryImpl.liftTarget_self,
    QueryImpl.simulateQ_add_liftComp_right]
  exact (congrArg (fun H => simulateQ H X) hHandler).symm.trans
    (QueryImpl.simulateQ_compose _ _ _)

omit codec [DecidableEq StmtIn] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
theorem simulateQ_basicFSKSProverVerifierExp_eq_hyb4KSProverVerifierExp
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    simulateQ
        ((d2sPrivateImpl (U := U)).addLift
          (srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) oSpecImpl +
          (srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))))
        (basicFSKSProverVerifierExp V maliciousProver d2sAlgoTransform) =
      simulateQ
        (srHyb4Impl (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec)
          (U := U) oSpecImpl)
        (hyb4KSProverVerifierExp V maliciousProver d2sAlgoTransform) := by
  classical
  unfold basicFSKSProverVerifierExp hyb4KSProverVerifierExp nargInducedProver basicFSVerifierComp
  rw [withQueryLog_simulateQ_srReassoc]
  simp only [WriterT.run_map', simulateQ_bind, simulateQ_map, simulateQ_pure,
    ← QueryImpl.simulateQ_compose,
    srHyb4Impl_eq_expHandler_compose_srReassoc, bind_map_left, Functor.map_map]
  refine bind_congr fun x => ?_
  rw [simulateQ_coinVerifierLog_eq_hyb4VerifierLog V oSpecImpl]
  unfold basicFSVerifierComp
  simp only [← QueryImpl.simulateQ_compose, bind_map_left]
  refine bind_congr (fun xV : Option StmtOut ×
    QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec)) => ?_)
  rw [srReassocQueryLog_snd]
  rfl

omit [∀ i, VCVCompatible (pSpec.Challenge i)] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible Salt] in
theorem basicFiatShamirGame_run_eq_hyb4KSProverVerifierExp
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    (basicFiatShamirGameDeabort (δ := δ) V
      (d2sAlgoTransform maliciousProver)).run =
      (fun ⟨x, π, trP, stmtOut?, trV⟩ =>
        some (x, stmtOut?, π,
            trP.map (fun e => (SourceTag.prover, e)) ++
              trV.map (fun e => (SourceTag.verifier, e)))) <$>
        hyb4KSProverVerifierExp V maliciousProver d2sAlgoTransform := by
  unfold basicFiatShamirGameDeabort basicFSGameTail hyb4KSProverVerifierExp
  simp only [OptionT.liftM_def, OptionT.run_bind, Option.elimM, OptionT.run_lift,
    OptionT.run_pure, bind_assoc, pure_bind, Option.elim_some, map_bind, map_pure]

omit codec [DecidableEq StmtIn] [DecidableEq U] in
theorem adaptiveNARGKS_eq_basicFSKSProverVerifierExp
    {κE : Type} {extractorSpec : OracleSpec κE}
    (extractorImpl : QueryImpl extractorSpec ProbComp)
    (E_std : StmtIn → FSSaltedNARGString pSpec Salt →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
        OptionT (OracleComp extractorSpec) WitIn)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (oSpecImpl : QueryImpl oSpec ProbComp)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    adaptiveNARGKnowledgeSoundnessExp
        (init := srInitDIP (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec))
        (impl := (srImplLift (StmtIn := StmtIn) (Salt := Salt)
          (pSpec := pSpec) oSpecImpl).addLift (srChallengeQueryImpl'
            (Statement := StmtIn × Salt) (pSpec := pSpec)))
        (Verifier.compileFiatShamir (Salt := Salt) V).toNARG
        (liftInterpretedExtractor extractorImpl E_std)
        (normalizePrivateCoins (d2sPrivateImpl (U := U))
          (nargInducedProver maliciousProver d2sAlgoTransform)) = (do
      let s ← srInitDIP (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec)
      let a ← StateT.run' (simulateQ
          ((d2sPrivateImpl (U := U)).addLift
          (srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) oSpecImpl +
          (srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))))
          (basicFSKSProverVerifierExp V maliciousProver d2sAlgoTransform)) s
      let witIn? ← simulateQ extractorImpl
        (E_std a.1 a.2.1 a.2.2.1 a.2.2.2.2).run
      pure (a.1, witIn?, a.2.2.2.1)) := by
  classical
  rw [adaptiveNARGKnowledgeSoundnessExp_normalizePrivateCoins]
  unfold AdaptiveGame.runWithExtractor AdaptiveGame.execute liftInterpretedExtractor
    liftNARGExtractor basicFSKSProverVerifierExp
    nargInducedProver liftCompRight NARG.Verifier.runWithLog Verifier.toNARG withQueryLog
  simp only [Verifier.compileFiatShamir, Fin.cons_zero]
  simp only [WriterT.run_map', simulateQ_bind, simulateQ_map, simulateQ_pure,
    ← QueryImpl.simulateQ_compose, StateT.run'_bind', StateT.run'_pure',
    bind_map_left, pure_bind, bind_assoc, OracleSpec.loggingOracle]
  simp only [OptionT.run_mk, QueryImpl.addLift_def, QueryImpl.liftTarget_self,
    QueryImpl.simulateQ_add_liftComp_right, QueryImpl.simulateQ_add_liftComp_left,
    simulateQ_liftTarget, simulateQ_id', OracleComp.liftM_run_StateT, QueryLog.publicQueries]
  simp only [bind_assoc, pure_bind]

/-- **§6.2 extractor kernel `k`**. Runs the basic-FS NARG-KS extractor `E_std`
on the basic-FS game output. -/
noncomputable def ksFactKernel
    {κE : Type} {extractorSpec : OracleSpec κE}
    (extractorImpl : QueryImpl extractorSpec ProbComp)
    (E_std : StmtIn → FSSaltedNARGString pSpec Salt →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
        OptionT (OracleComp extractorSpec) WitIn) :
    Option (BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)) →
      ProbComp (StmtIn × Option WitIn × Option StmtOut) :=
  fun out => match out with
    -- `Hyb` produced no output (game abort): a non-accepting triple (`stmtOut? = none`), which
    -- `nargKSFailEvent` reads as no break.  The placeholder statement is never inspected.
    | none => pure ((default : StmtIn), none, none)
    | some result => match result.2.1 with
      | none => pure (result.1, none, none)
      | some stmtOut => do
        -- Recover `(tr_𝒫, tr_𝒱)` from the combined tagged log by source.
        let tr := result.2.2.2
        let trP := TaggedQueryLog.proverLog tr
        let trV := TaggedQueryLog.verifierLog tr
        -- `E_std` receives both reconstructed logs and runs under the supplied interpreter.
        -- Both logs are already over the SR oracle and the ambient spec, with no prover coins.
        -- matching the coin-stripped `tr.fst` feed in the KS experiment.
        let witIn? ← simulateQ extractorImpl
          (E_std result.1 result.2.2.1 trP trV).run
        pure (result.1, witIn?, some stmtOut)

omit [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- **§6.2 HELPER `hL1` (Hyb₀ step).** The DSFS KS game (Construction 6.3 over `E_std`) equals
`Hyb₀ >>= ksFactKernel extractorImpl E_std` on the `nargKSFailEvent` marginal (the §5.8 `D2STrace`
line-4 map preserves the returned result and logs; the `E_std` kernel is threaded through). -/
theorem dsfs_knowledge_soundness_failure_eq_hyb0
    {κE : Type} {extractorSpec : OracleSpec κE}
    [MonadLiftT (OracleQuery (Unit →ₒ U)) (OracleQuery extractorSpec)]
    (extractorImpl : QueryImpl extractorSpec ProbComp)
    (hSample : ∀ {α : Type} (c : OracleComp (Unit →ₒ U) α),
      simulateQ extractorImpl (liftComp c extractorSpec) = simulateQ (d2sUnitSampleImpl (U := U)) c)
    [∀ i, DecidableEq (pSpec.Challenge i)] [∀ i, DecidableEq (pSpec.Message i)]
    (E_std : StmtIn → FSSaltedNARGString pSpec Salt →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
        OptionT (OracleComp extractorSpec) WitIn)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (oSpecImpl : QueryImpl oSpec ProbComp)
    (relIn : Set (StmtIn × WitIn)) (langOut : Set StmtOut)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) :
    Pr{let z ← dsfsKSGameDist extractorImpl
          (dsfsNonRewindingExtractor (T_H := T_H) (T_P := T_P) E_std)
          oSpecImpl V maliciousProver}[nargKSFailEvent relIn langOut z]
      = Pr{let z ← hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
            (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
            oSpecImpl V maliciousProver
            (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
              (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
            >>= ksFactKernel extractorImpl E_std}[nargKSFailEvent relIn langOut z] := by
  classical
  -- A Pr-level (marginal) equality, NOT a distribution equality.  `dsfsKSGameDist` runs the
  -- extractor on EVERY run (incl. verifier-reject), while `hyb0 >>= k` de-aborts a reject run to
  -- `(default, none, none)` and never runs `E_std` there.  These distributions genuinely
  -- differ on rejection (the extractor may fail), but `nargKSFailEvent` is false on a rejected
  -- run (`stmtOut? = none ⇒ False`), so the *marginals* agree: both `0` on reject, identical on
  -- accept (same `E_std`, same logs).  `dsfsGame_run_eq_deabortTag` makes both factor through the
  -- same raw prover/verifier result; the proof compares each five-field result.
  -- Normalize the two experiments under an opaque event wrapper, so that `bind_assoc` does not
  -- reach the event's own `pure` continuation.
  let P : ProbComp (StmtIn × Option WitIn × Option StmtOut) → ENNReal :=
    fun mx => Pr{let z ← mx}[nargKSFailEvent relIn langOut z]
  change P _ = P _
  conv_rhs =>
    simp only [hyb0, mappedDSFSGameDist, dsfsGameDist]
    rw [dsfsGame_run_eq_deabortTag, simulateQ_map]
    simp only [ksFactKernel, StateT.run'_map', bind_map_left, map_bind, bind_assoc]
  conv_lhs =>
    simp only [dsfsKSGameDist, dsfsNonRewindingExtractor, runHybridTraceMap]
  dsimp only [P]
  refine prEvent_bind_congr _ _ _ _ _ fun s => ?_
  refine prEvent_bind_congr _ _ _ _ _ fun five => ?_
  obtain ⟨stmtIn, nargString, proveLog, stmtOut?, verifyLog⟩ := five
  rcases stmtOut? with _ | st
  · -- reject (`stmtOut? = none`): `nargKSFailEvent` is `False` on every output (both sides yield a
    -- `none` statement-out), so both marginals are `0` — the differing reject behavior (incl. a
    -- possible `E_std` `failure` on the LHS) is invisible to the event.
    dsimp only
    trans 0
    · refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun wit => ?_
      cases wit <;> simp [nargKSFailEvent]
    · symm
      refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun trace => ?_
      cases trace <;> simp [ksFactKernel, nargKSFailEvent]
  · -- accept: `dsfsKSGameDist`'s fused `D2STrace ≫ E_std` equals `k`'s split version (same `E_std`,
    -- same logs), so their joint distributions coincide and the marginals are equal.
    dsimp only
    change P _ = P _
    simp only [Fin.cons_zero, OptionT.run_bind, OptionT.run_lift, Option.elimM,
      simulateQ_bind, hSample, runHybridTraceMap, pure_bind, bind_assoc]
    dsimp only [P]
    refine prEvent_bind_congr _ _ _ _ _ fun x => ?_
    cases x <;> simp only [Option.elim, Option.getD, pure_bind, ksFactKernel]

omit codec [DecidableEq StmtIn] [DecidableEq U] in
/-- **§6.2 HELPER `hL3` (the Hyb₄ problem).** Exact log-retaining single-salt game match:
`Hyb₄ >>= ksFactKernel extractorImpl E_std` and the basic-FS NARG prover/verifier experiment
experiment for `nargInducedProver`, verifier `fsSaltedVerify V`, and extractor `E_std` have the
same failure-event probability. Here `Hyb₄` is the de-aborted `hyb4Deabort`: the NARG experiment
takes a total prover, so the `D2SAlgo` argument prover's abort is replaced by the default output
(the paper-faithful halting `hyb4` is compared in
`hyb4_knowledge_soundness_failure_le_canonical`).
Their full distributions may differ after verifier rejection, where the latter still runs the
extractor; both outcomes lie outside `nargKSFailEvent`.  On acceptance, the eager↔presampled /
`deriveTranscript` / prover-de-abort game equivalence identifies their returned values and logs.
The direct
soundness reduction uses the same prover/verifier experiment identities. -/
theorem hyb4_knowledge_soundness_failure_eq_canonical
    {κE : Type} {extractorSpec : OracleSpec κE}
    (extractorImpl : QueryImpl extractorSpec ProbComp)
    (E_std : StmtIn → FSSaltedNARGString pSpec Salt →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
        OptionT (OracleComp extractorSpec) WitIn)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (oSpecImpl : QueryImpl oSpec ProbComp)
    (relIn : Set (StmtIn × WitIn)) (langOut : Set StmtOut)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    Pr{let z ← hyb4Deabort (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
          (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
          oSpecImpl V maliciousProver d2sAlgoTransform >>= ksFactKernel extractorImpl E_std}[
        nargKSFailEvent relIn langOut z]
      = Pr{let z ←
          adaptiveNARGKnowledgeSoundnessExp
            (init := srInitDIP (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec))
            (impl := (srImplLift (StmtIn := StmtIn) (Salt := Salt)
              (pSpec := pSpec) oSpecImpl).addLift (srChallengeQueryImpl'
                (Statement := StmtIn × Salt) (pSpec := pSpec)))
            (Verifier.compileFiatShamir (Salt := Salt) V).toNARG
            (liftInterpretedExtractor extractorImpl E_std)
            (normalizePrivateCoins (d2sPrivateImpl (U := U))
              (nargInducedProver maliciousProver d2sAlgoTransform))}[
                nargKSFailEvent relIn langOut z] := by
  classical
  let P : ProbComp (StmtIn × Option WitIn × Option StmtOut) → ENNReal :=
    fun mx => Pr{let z ← mx}[nargKSFailEvent relIn langOut z]
  change P _ = P _
  rw [adaptiveNARGKS_eq_basicFSKSProverVerifierExp (U := U) extractorImpl E_std V oSpecImpl]
  unfold hyb4Deabort basicFiatShamirGameDistDeabort
  simp only [srInitDIP]
  rw [hybVerifierMessageImpl_eq_srAddLift]
  simp only [bind_assoc]
  dsimp only [P]
  refine prEvent_bind_congr _ _ _ _ _ fun s => ?_
  change Pr{let z ← StateT.run'
                    (simulateQ (srHyb4Impl (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec)
                      (U := U) oSpecImpl)
                      (basicFiatShamirGameDeabort (δ := δ) (U := U) V
                        (d2sAlgoTransform maliciousProver)).run) s >>=
                    ksFactKernel extractorImpl E_std}[nargKSFailEvent relIn langOut z] = _
  rw [basicFiatShamirGame_run_eq_hyb4KSProverVerifierExp]
  simp only [simulateQ_map, StateT.run'_map', bind_map_left]
  have hExecution := simulateQ_basicFSKSProverVerifierExp_eq_hyb4KSProverVerifierExp
    V oSpecImpl maliciousProver d2sAlgoTransform
  have hRun := congrArg (fun c => StateT.run' c s) hExecution
  change StateT.run' _ s = StateT.run' _ s at hRun
  let rightKernel :
      (StmtIn × FSSaltedNARGString pSpec Salt ×
        QueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec) × Option StmtOut ×
        QueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)) →
          ProbComp (StmtIn × Option WitIn × Option StmtOut) := fun a => do
    let witIn? ← simulateQ extractorImpl
      (E_std a.1 a.2.1 a.2.2.1 a.2.2.2.2).run
    pure (a.1, witIn?, a.2.2.2.1)
  have hHeadEvent := congrArg
    (fun head => Pr{let z ← head >>= rightKernel}[nargKSFailEvent relIn langOut z]) hRun
  apply Eq.trans ?_ hHeadEvent.symm
  refine prEvent_bind_congr _ _ _ _ _ fun a => ?_
  obtain ⟨x, π, trP, stmtOut?, trV⟩ := a
  rcases stmtOut? with _ | stmtOut
  · dsimp [rightKernel]
    unfold ksFactKernel
    dsimp only
    simp only [prEvent_norm, nargKSFailEvent]
    exact (by simp : 𝒟[(pure False : ProbComp Prop)] {True} = 0).trans
      (prEvent_eq_zero_of_forall_not _ _ fun _ h => h).symm
  · dsimp [rightKernel]
    unfold ksFactKernel
    dsimp only
    simp only [TaggedQueryLog.proverLog_tagAppend,
      TaggedQueryLog.verifierLog_tagAppend]

omit codec [DecidableEq StmtIn] [DecidableEq U] in
/-- The paper-faithful `Hyb₄` halts on prover abort, whereas the canonical NARG experiment uses a
total prover and therefore matches `hyb4Deabort`. Since the extraction-failure event is false on
the kernel's aborted-run output, halting can only remove bad-event mass. -/
theorem hyb4_knowledge_soundness_failure_le_canonical
    {κE : Type} {extractorSpec : OracleSpec κE}
    (extractorImpl : QueryImpl extractorSpec ProbComp)
    (E_std : StmtIn → FSSaltedNARGString pSpec Salt →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
        OptionT (OracleComp extractorSpec) WitIn)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (oSpecImpl : QueryImpl oSpec ProbComp)
    (relIn : Set (StmtIn × WitIn)) (langOut : Set StmtOut)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    Pr{let z ← hyb4 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
          (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
          oSpecImpl V maliciousProver d2sAlgoTransform >>= ksFactKernel extractorImpl E_std}[
        nargKSFailEvent relIn langOut z]
      ≤ Pr{let z ←
          adaptiveNARGKnowledgeSoundnessExp
            (init := srInitDIP (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec))
            (impl := (srImplLift (StmtIn := StmtIn) (Salt := Salt)
              (pSpec := pSpec) oSpecImpl).addLift (srChallengeQueryImpl'
                (Statement := StmtIn × Salt) (pSpec := pSpec)))
            (Verifier.compileFiatShamir (Salt := Salt) V).toNARG
            (liftInterpretedExtractor extractorImpl E_std)
            (normalizePrivateCoins (d2sPrivateImpl (U := U))
              (nargInducedProver maliciousProver d2sAlgoTransform))}[
                nargKSFailEvent relIn langOut z] := by
  classical
  refine le_trans (hyb4_bind_le_hyb4Deabort_bind oSpecImpl V maliciousProver d2sAlgoTransform
    (ksFactKernel extractorImpl E_std) (nargKSFailEvent relIn langOut) ?_) ?_
  · exact prEvent_eq_zero_of_forall_mem_support _ _ fun y hy => by
      simp only [ksFactKernel, support_pure, Set.mem_singleton_iff] at hy
      subst hy
      simp [nargKSFailEvent]
  · exact le_of_eq
      (hyb4_knowledge_soundness_failure_eq_canonical extractorImpl E_std V oSpecImpl relIn langOut
        maliciousProver d2sAlgoTransform)

/-- **[CO25, Construction 6.3]** Adapted to the NARG extractor interface: the straightline
extractor witnessing the
DSFS NARG's fixed-extractor predicate. Wraps `dsfsNonRewindingExtractor E_std` (the
`Extractor.Straightline` form) into the randomized, two-log extractor type: build the
non-interactive transcript
from the NARG string `π` and thread the prover log `tr` and verifier log `tr_𝒱` through to
`dsfsNonRewindingExtractor`'s two slots. This proof-level view inherits its ideal trace
translation and classical finite-fiber sampling; it is not an executable extractor. -/
noncomputable def dsfsNARGExtractor
    {κE : Type} {extractorSpec : OracleSpec κE}
    [MonadLiftT (OracleQuery (Unit →ₒ U)) (OracleQuery extractorSpec)]
    {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (E_std : StmtIn → FSSaltedNARGString pSpec Salt →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
        OptionT (OracleComp extractorSpec) WitIn) :
    (stmtIn : StmtIn) → (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) →
    (tr_P : QueryLog (oSpec + duplexSpongeOracle StmtIn U)) →
    (tr_V : QueryLog (oSpec + duplexSpongeOracle StmtIn U)) →
    OptionT (OracleComp extractorSpec) WitIn :=
  -- Construction 6.3 in NARG shape: wrap `dsfsNonRewindingExtractor` (which runs the REAL
  -- `D2STrace(tr ‖ tr_V)` over its `(Unit →ₒ U)` sampler slot, splits into prover/verifier logs by
  -- source tag, and feeds `E_std`).  `T_H/T_P` are passed explicitly (undetermined at the call).
  fun stmtIn nargString tr_P tr_V =>
    dsfsNonRewindingExtractor (T_H := T_H) (T_P := T_P) (stmtIn : StmtIn)
      (E_std := E_std)
      ((Fin.cons nargString (fun i => i.elim0)) :
        FullTranscript ⟨!v[.P_to_V], !v[DSFSTypedNARGString (pSpec := pSpec) (U := U) δ]⟩)
      tr_P tr_V

omit [VCVCompatible Salt] in
/-- **DSFS NARG-KS experiment = sponge KS game** ([CO25, §6.2] game-equivalence). -/
theorem probEvent_nargKSFail_adaptiveNARGKnowledgeSoundnessExp_eq_dsfsKSGameDist
    {κE : Type} {extractorSpec : OracleSpec κE}
    [MonadLiftT (OracleQuery (Unit →ₒ U)) (OracleQuery extractorSpec)]
    (extractorImpl : QueryImpl extractorSpec ProbComp)
    (E_std : StmtIn → FSSaltedNARGString pSpec Salt →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
        OptionT (OracleComp extractorSpec) WitIn)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (relIn : Set (StmtIn × WitIn)) (langOut : Set StmtOut)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) :
    Pr{let z ← adaptiveNARGKnowledgeSoundnessExp hyb0Init (hyb0Impl oSpecImpl)
              (Verifier.duplexSpongeFiatShamir δ V).toNARG
              (liftInterpretedExtractor extractorImpl
                (dsfsNARGExtractor (T_H := T_H) (T_P := T_P) E_std))
              (liftCompRight maliciousProver)}[nargKSFailEvent relIn langOut z]
      = Pr{let z ← dsfsKSGameDist extractorImpl
            (dsfsNonRewindingExtractor (T_H := T_H) (T_P := T_P) E_std)
            oSpecImpl V maliciousProver}[nargKSFailEvent relIn langOut z] := by
  classical
  -- Both sides produce the same extraction-failure triple (no output re-encoding); the failure
  -- probability follows from the distribution equality `experiment = game`.
  let failure : ProbComp (StmtIn × Option WitIn × Option StmtOut) → ENNReal :=
    fun execution => Pr{let z ← execution}[nargKSFailEvent relIn langOut z]
  change failure _ = failure _
  apply congrArg failure
  -- Post-decoupling BOTH sides split identically (prover/verifier under `hyb0Impl`, then
  -- `E_std` separately under `extractorImpl`). `dsfsNARGVerify`/`dsfsNARGExtractor` unfold
  -- to the game's `runForwardVerifierWide`/`dsfsNonRewindingExtractor` definitionally.
  unfold liftInterpretedExtractor
  rw [adaptiveNARGKnowledgeSoundnessExp_liftComp]
  unfold dsfsKSGameDist dsfsNARGExtractor
    NARG.Verifier.runWithLog Verifier.toNARG withQueryLog
  -- Connect canonical verification to the game's forward-verifier computation.
  simp only [dsfsSaltedVerifier_verify]
  unfold dsfsNARGVerify
  simp [OptionT.run_mk, simulateQ_map, map_bind, bind_map_left,
    bind_assoc, OracleSpec.loggingOracle]

/-- Fixed-extractor transport using the combined-budget hybrid estimate. -/
theorem dsfsNonRewindingKS_of_basicFS_fixedExtractor
    (decoderBias : Codec.DecoderBias codec)
    {κE : Type} {extractorSpec : OracleSpec κE}
    [MonadLiftT (OracleQuery (Unit →ₒ U)) (OracleQuery extractorSpec)]
    (extractorImpl : QueryImpl extractorSpec ProbComp)
    (hSample : ∀ {α : Type} (c : OracleComp (Unit →ₒ U) α),
      simulateQ extractorImpl (liftComp c extractorSpec) = simulateQ (d2sUnitSampleImpl (U := U)) c)
    [∀ i, DecidableEq (pSpec.Challenge i)]
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (relIn : Set (StmtIn × WitIn)) (langOut : Set StmtOut)
    (E_std : StmtIn → FSSaltedNARGString pSpec Salt →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
      OptionT (OracleComp extractorSpec) WitIn)
    (t : ℕ)
    (hRounds : NondegenerateRounds pSpec)
    (ε_sr : ENNReal)
    (hBasicFS : ∀ P, basicFSCompiledKSBound
        (ProverTransform.d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) t P →
      Pr{let z ← adaptiveNARGKnowledgeSoundnessExp
          (srInitDIP (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec))
          ((srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) oSpecImpl).addLift
            srChallengeQueryImpl')
          (Verifier.compileFiatShamir (Salt := Salt) V).toNARG
          (liftInterpretedExtractor extractorImpl E_std)
          (normalizePrivateCoins (d2sPrivateImpl (U := U)) P)}[nargKSFailEvent relIn langOut z] ≤
        ε_sr) :
    ∀ maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ,
      maliciousProver.IsQueryBoundP (isDSFSPublicQuery (oSpec := oSpec)) t →
      Pr{let z ← adaptiveNARGKnowledgeSoundnessExp hyb0Init (hyb0Impl oSpecImpl)
            (Verifier.duplexSpongeFiatShamir δ V).toNARG
            (liftInterpretedExtractor extractorImpl
              (dsfsNARGExtractor (T_H := T_H) (T_P := T_P) E_std))
            (liftCompRight maliciousProver)}[
          nargKSFailEvent relIn langOut z] ≤ ε_sr + ENNReal.ofReal
            (ηStar U 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) decoderBias.bound) := by
  classical
  let d2sAlgoTransform := ProverTransform.d2sAlgo
    (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
  intro maliciousProver hQB
  rw [probEvent_nargKSFail_adaptiveNARGKnowledgeSoundnessExp_eq_dsfsKSGameDist
    extractorImpl E_std V oSpecImpl relIn langOut maliciousProver]
  have hTv := KeyLemma.discreteTVDist_dsfs_canonicalFS_le_of_total_query_budget
    (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
    decoderBias oSpecImpl V t hRounds maliciousProver
    (isQueryBoundP_dsQuery_of_total maliciousProver t hQB)
  let k := ksFactKernel (StmtOut := StmtOut) (Salt := Salt) extractorImpl E_std
  have hL1 := dsfs_knowledge_soundness_failure_eq_hyb0 extractorImpl hSample
    (T_H := T_H) (T_P := T_P) E_std V oSpecImpl relIn langOut maliciousProver
  have hL3 := hyb4_knowledge_soundness_failure_le_canonical extractorImpl
    E_std V oSpecImpl relIn langOut maliciousProver d2sAlgoTransform
  let H0 := hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
      oSpecImpl V maliciousProver
      (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
        (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
  let H4 := hyb4 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
      oSpecImpl V maliciousProver d2sAlgoTransform
  have hHybrid : discreteTVDist H0 H4 ≤
      ηStar U 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) decoderBias.bound := by
    convert hTv
  have hEndpoint : Pr{let z ← H4 >>= k}[nargKSFailEvent relIn langOut z] ≤ ε_sr :=
    hL3.trans (hBasicFS (nargInducedProver maliciousProver d2sAlgoTransform)
      ⟨maliciousProver, hQB, rfl⟩)
  calc
    _ = Pr{let z ← H0 >>= k}[nargKSFailEvent relIn langOut z] := hL1
    _ ≤ ε_sr + ENNReal.ofReal
        (ηStar U 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) decoderBias.bound) :=
      prEvent_le_of_discreteTVDist_le (H0 >>= k) (H4 >>= k)
        (nargKSFailEvent relIn langOut)
        ((discreteTVDist.bind_le H0 H4 k).trans hHybrid) hEndpoint

/-- Route a delegated SR extractor to the ambient handler and the uniform coin slot. -/
def dsfsSRExtractionRoute :
    QueryImpl (unifSpec + oSpec) (OracleComp (oSpec + ((Unit →ₒ U) + unifSpec))) := ⟨fun
  | .inl q => query (spec := oSpec + ((Unit →ₒ U) + unifSpec)) (Sum.inr (Sum.inr q))
  | .inr q => query (spec := oSpec + ((Unit →ₒ U) + unifSpec)) (Sum.inl q)⟩

/-- Delegate SR extraction with ambient queries and private uniform sampling. DSFS trace
conversion also samples alphabet symbols. Neither computation queries the FS verifier message
table. -/
def dsfsSRBaseExtractor
    [∀ i, DecidableEq (pSpec.Challenge i)] [∀ i, DecidableEq (pSpec.Message i)]
    (E : Extractor.StateRestoration oSpec StmtIn WitIn Unit pSpec (Salt := Salt))
    (x : StmtIn) (π : FSSaltedNARGString pSpec Salt)
    (tr_P tr_V : QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)) :
    OptionT (OracleComp (oSpec + ((Unit →ₒ U) + unifSpec))) WitIn := do
  let comp := CanonicalFS.fsSRDelegatingExtractor (oSpec := oSpec) E x π tr_P tr_V
  OptionT.mk (simulateQ dsfsSRExtractionRoute comp.run)

omit [VCVCompatible StmtIn] [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] codec [DecidableEq U] in
theorem dsfsSRBaseExtractor_run
    [∀ i, DecidableEq (pSpec.Challenge i)] [∀ i, DecidableEq (pSpec.Message i)]
    (E : Extractor.StateRestoration oSpec StmtIn WitIn Unit pSpec (Salt := Salt))
    (x : StmtIn) (π : FSSaltedNARGString pSpec Salt)
    (tr_P tr_V : QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)) :
    (dsfsSRBaseExtractor (U := U) E x π tr_P tr_V).run =
      simulateQ dsfsSRExtractionRoute
        (CanonicalFS.fsSRDelegatingExtractor E x π tr_P tr_V).run := rfl

omit [SpongeUnit U] [SpongeSize U] codec [DecidableEq U] in
/-- DSFS's base handler does not read or modify the sampled verifier message table. Therefore the
base-only extractor has the same distribution inside that state or after its disposal. -/
theorem dsfsSRBaseExtractor_exp_eq_adaptiveNARGKnowledgeSoundnessExp
    [∀ i, DecidableEq (pSpec.Challenge i)] [∀ i, DecidableEq (pSpec.Message i)]
    (E : Extractor.StateRestoration oSpec StmtIn WitIn Unit pSpec (Salt := Salt))
    (V : Verifier oSpec StmtIn StmtOut pSpec) (oSpecImpl : QueryImpl oSpec ProbComp)
    (P : OracleComp
      (((Unit →ₒ U) + unifSpec) + (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec))
        (StmtIn × FSSaltedNARGString pSpec Salt)) :
    adaptiveNARGKnowledgeSoundnessExp
      (srInitDIP (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec))
      ((srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) oSpecImpl).addLift
        srChallengeQueryImpl')
      (Verifier.compileFiatShamir V).toNARG
      (liftInterpretedExtractor (oSpecImpl + d2sPrivateImpl (U := U)) (dsfsSRBaseExtractor E))
      (normalizePrivateCoins (d2sPrivateImpl (U := U)) P) =
    adaptiveNARGKnowledgeSoundnessExp
      (srInitDIP (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec))
      ((srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) oSpecImpl).addLift
        srChallengeQueryImpl')
      (Verifier.compileFiatShamir V).toNARG
      (CanonicalFS.fsSRDelegatingNARGExtractor E)
      (normalizePrivateCoins (d2sPrivateImpl (U := U)) P) := by
  simp only [adaptiveNARGKnowledgeSoundnessExp_eq, CanonicalFS.fsSRDelegatingNARGExtractor,
    liftInterpretedExtractor, liftNARGExtractor]
  simp only [dsfsSRBaseExtractor_run, OptionT.run_mk, QueryImpl.addLift_def,
    QueryImpl.liftTarget_self, QueryImpl.simulateQ_add_liftComp_left,
    simulateQ_liftTarget, simulateQ_id']
  have hleft : (oSpecImpl + d2sPrivateImpl (U := U)) ∘ₛ dsfsSRExtractionRoute =
      QueryImpl.id' unifSpec + oSpecImpl := by
    ext q : 1
    cases q <;> simp [dsfsSRExtractionRoute, d2sPrivateImpl]
  simp only [← QueryImpl.simulateQ_compose, hleft, simulateQ_liftPublicLeft]
  have hright : ((QueryImpl.id' unifSpec).liftTarget
        (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp) +
      srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) oSpecImpl) =
      (QueryImpl.id' unifSpec + oSpecImpl).liftTarget (StateT _ ProbComp) := by
    ext q : 1
    cases q <;> rfl
  simp only [hright, simulateQ_liftTarget]

end

end DuplexSpongeFS
