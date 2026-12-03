/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.GameReduction
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.LoggedRun
import all PolyFun.PFunctor.Handler.Instrumentation
import all Init.Control.State

/-!
# Reachable verifier-continuation states [CO25, Claim 5.24]

The carrier decomposition bounds verifier distance only on the support of the prover
phase. A universally quantified memo state is too strong: an unreachable cached
preimage can decode to a different answer from the fixed carrier.

Carrier-preservation and log-projection laws retain the sampled carrier when passing
to reachable outcomes. `MemoEntryConsistent` and `MemoConsistent` require every cached
bridge answer to decode to the carrier's answer at the corresponding key. `NativeEffects`
proves this invariant for the full native memo/log/carrier state and folds it through the
source computation before projecting the successful public endpoint.

The verifier-continuation normal forms expose the deterministic trace transformation
and output repackaging. The supported history in `CacheReachable` combines carrier fixedness
and memo consistency at each actual endpoint. Cache-miss, codec-parse and restricted-handler
equations keep these arguments tied to the executable implementations.
-/

@[expose] public section

namespace DuplexSpongeFS.KeyLemma

open OracleSpec OracleComp ProtocolSpec
open scoped NNReal ENNReal

section SupportInvariants

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]

omit [SpongeUnit U] [SpongeSize U] in
/-- `hybVerifierMessageImpl` never mutates its carrier state: every reachable post-state of a
single query step equals the initial state. -/
lemma hybVerifierMessageImpl_statePreserving
    (oSpecImpl : QueryImpl oSpec ProbComp)
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    (t : (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec).Domain)
    (s : QueryImpl verifierMessageSpec Id) :
    ∀ z ∈ support (((hybVerifierMessageImpl (instSampleable := (SampleableType.ofFintype _))
      (oSpec := oSpec) (U := U) oSpecImpl) t).run s),
      z.2 = s := by
  intro z hz
  rcases t with qS | qC | qU | qN <;>
  · simp only [hybVerifierMessageImpl, StateT.run_bind, StateT.run_get, pure_bind,
      StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz
    rfl

omit [SpongeUnit U] [SpongeSize U] in
/-- Every outcome reachable by simulating any computation with `hybVerifierMessageImpl` carries
the initial carrier unchanged (the carrier is sampled once and held fixed). -/
lemma snd_eq_of_mem_support_simulateQ_hybVerifierMessageImpl
    (oSpecImpl : QueryImpl oSpec ProbComp)
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    {α : Type}
    (oa : OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) α)
    (k : QueryImpl verifierMessageSpec Id) :
    ∀ z ∈ support ((simulateQ (hybVerifierMessageImpl
      (instSampleable := (SampleableType.ofFintype _))
      (oSpec := oSpec) (U := U)
        oSpecImpl) oa).run k), z.2 = k :=
  OracleComp.simulateQ_run_preservesInv _ (fun s => s = k)
    (fun t σ0 h z hz =>
      (hybVerifierMessageImpl_statePreserving oSpecImpl t σ0 z hz).trans h)
    oa k rfl

omit [SpongeSize U] in
/-- Strip the logging layer from a support fact: outcomes of the logged-and-simulated
computation project (value, state)-wise to outcomes of the unlogged simulation. -/
lemma mem_support_strip_logging
    {ι' : Type} {spec : OracleSpec ι'} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp))
    (X : OracleComp spec α) (k : σ)
    (z : (α × QueryLog spec) × σ)
    (hz : z ∈ support ((simulateQ impl ((simulateQ loggingOracle X).run)).run k)) :
    (z.1.1, z.2) ∈ support ((simulateQ impl X).run k) := by
  rw [← OracleComp.ProgramLogic.Relational.loggedRun_fst impl X k, support_map]
  exact ⟨z, hz, rfl⟩

end SupportInvariants

section MemoConsistency
open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- Consistency of one bridge-memo entry with an eagerly sampled `f`-table `k`: the entry's
encoded-message prefix parses (`φ⁻¹` succeeds), and the cached answer is a
`deserialize`-preimage of the table's answer at the decoded key. -/
def MemoEntryConsistent
    (k : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (e : D2SAlgoMemoEntry StmtIn U δ Salt pSpec) : Prop :=
  ∃ msgs, hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
      e.roundIdx e.encodedProverMessages
      = some msgs ∧
    (Codec.instDeserializeChallenge (pSpec := pSpec) (U := U) e.roundIdx).deserialize
        e.response
      = k ⟨e.roundIdx, ((e.stmt, e.salt), msgs)⟩

/-- Consistency of the whole bridge memo with the eager `f`-table `k`. -/
def MemoConsistent
    (k : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (memo : D2SAlgoMemo StmtIn U δ Salt pSpec) : Prop :=
  ∀ e ∈ memo, MemoEntryConsistent (U := U) k e

/-- Restriction of `hybVerifierMessageImpl` (at the `Hyb_3`/`Hyb_4` carrier distribution) to the
`D2SVerifierMessagePlusUnitOracle` slots — the implementation seen by computations lifted from the
`gᵢ`-bridge's narrower spec. -/
noncomputable def hybVerifierMessageImplR (oSpecImpl : QueryImpl oSpec ProbComp) :
    QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StateT (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
        ProbComp) :=
  ⟨fun t => hybVerifierMessageImpl (instSampleable := (SampleableType.ofFintype _))
      (oSpec := oSpec) (U := U) oSpecImpl (Sum.inr t)⟩

omit [SpongeUnit U] [SpongeSize U] [DecidableEq StmtIn] [DecidableEq U] [VCVCompatible StmtIn]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [VCVCompatible Salt] codec in
@[simp]
lemma hybVerifierMessageImplR_verifierMessage_run
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (fq : (fsVerifierMessageOracle (StmtIn × Salt) pSpec).Domain)
    (k : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :
    ((hybVerifierMessageImplR (oSpec := oSpec) (U := U) oSpecImpl) (Sum.inl fq)).run k
      = pure (k fq, k) := by
  rfl

omit [SpongeUnit U] [SpongeSize U] [DecidableEq StmtIn] [DecidableEq U] [VCVCompatible StmtIn]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [VCVCompatible Salt] codec in
@[simp]
lemma hybVerifierMessageImplR_unit_run
    (oSpecImpl : QueryImpl oSpec ProbComp) (u : Unit)
    (k : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :
    ((hybVerifierMessageImplR (oSpec := oSpec) (U := U) oSpecImpl) (Sum.inr (Sum.inl u))).run k
      = (@d2sUnitSampleImpl U (SampleableType.ofFintype _) u) >>= fun r => pure (r, k) := by
  obtain ⟨⟩ := u
  rfl

omit [SpongeUnit U] [SpongeSize U] [DecidableEq StmtIn] [DecidableEq U] [VCVCompatible StmtIn]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [VCVCompatible Salt] codec in
@[simp]
lemma hybVerifierMessageImplR_unif_run
    (oSpecImpl : QueryImpl oSpec ProbComp) (m : ℕ)
    (k : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :
    ((hybVerifierMessageImplR (oSpec := oSpec) (U := U) oSpecImpl) (Sum.inr (Sum.inr m))).run k
      = (query (spec := unifSpec) m : ProbComp _) >>= fun r => pure (r, k) := by
  rfl

omit [VCVCompatible StmtIn] [VCVCompatible Salt] [SpongeSize U] in
/-- On a memo miss, the memoized bridge runs the unmemoized bridge (`ψ⁻¹∘f∘φ⁻¹`) and
appends the sampled answer to the memo. -/
lemma d2sCodecBridgeImplMemo_run_of_lookup_eq_none
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (h : lookupD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ) (Salt := Salt) (pSpec := pSpec)
      memo q.1 q.2.1 (SaltCodec.encode (Salt := Salt) q.2.2.1) q.2.2.2 = none) :
    (d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
        (Salt := Salt) q).run memo
      = (do
          let response ← d2sCodecBridgeImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
            (δ := δ) (Salt := Salt) q
          pure (response, insertD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ)
            (Salt := Salt) (pSpec := pSpec) memo
            { roundIdx := q.1, stmt := q.2.1,
              salt := SaltCodec.encode (Salt := Salt) q.2.2.1,
              encodedProverMessages := q.2.2.2, response := response })) := by
  simp only [d2sCodecBridgeImplMemo, StateT.run_bind, StateT.run_get, pure_bind, h]
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run,
    bind_assoc, pure_bind]
  rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U]
  [SpongeSize U] [VCVCompatible U] [VCVCompatible Salt] [DecidableEq StmtIn] in
/-- On `φ⁻¹`-parse success, the parse-and-query prefix of the codec bridge is exactly the
lifted `fᵢ`-query at the decoded key. -/
lemma d2sCodecBridgeParseAndQueryF_of_parse_eq_some
    (roundIdx : pSpec.ChallengeIdx) (stmt : StmtIn) (encodedSalt : Salt)
    (encodedProverMessages : pSpec.EncodedProverMessagesBefore U roundIdx.1.castSucc)
    (msgs : pSpec.MessagesUpTo roundIdx.1.castSucc)
    (hp : hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U) roundIdx encodedProverMessages
      = some msgs) :
    d2sCodecBridgeParseAndQueryF (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (Salt := Salt)
        roundIdx stmt encodedSalt encodedProverMessages
      = OptionT.mk
          ((query
            (spec := D2SVerifierMessagePlusUnitOracle (U := U)
              (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
            (.inl ⟨roundIdx, ((stmt, encodedSalt), msgs)⟩) :
              OracleComp _ (pSpec.Challenge roundIdx)) >>= fun c => pure (some c)) := by
  simp only [d2sCodecBridgeParseAndQueryF, hp]
  rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U]
  [SpongeSize U] [VCVCompatible U] [VCVCompatible Salt] [DecidableEq StmtIn] in
/-- On `φ⁻¹`-parse failure, the parse-and-query prefix of the codec bridge fails. -/
lemma d2sCodecBridgeParseAndQueryF_of_parse_eq_none
    (roundIdx : pSpec.ChallengeIdx) (stmt : StmtIn) (encodedSalt : Salt)
    (encodedProverMessages : pSpec.EncodedProverMessagesBefore U roundIdx.1.castSucc)
    (hp : hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U) roundIdx encodedProverMessages
      = none) :
    d2sCodecBridgeParseAndQueryF (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (Salt := Salt)
        roundIdx stmt encodedSalt encodedProverMessages
      = failure := by
  simp only [d2sCodecBridgeParseAndQueryF, hp]
  rfl

/-- The pass-through auxiliary handler used by `d2fOuterImpl`: `(Unit →ₒ U) + unifSpec`
queries are forwarded verbatim into the corresponding slots of the verifier message-plus-unit
spec, leaving the bridge memo untouched. -/
noncomputable def d2fAuxImpl :
    QueryImpl ((Unit →ₒ U) + unifSpec)
      (StateT (D2SAlgoMemo StmtIn U δ Salt pSpec)
        (OptionT (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U)
          (fsVerifierMessageOracle (StmtIn × Salt) pSpec))))) :=
  ⟨fun aux =>
    query
      (spec := D2SVerifierMessagePlusUnitOracle (U := U)
        (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (Sum.inr aux)⟩

omit [SpongeUnit U] [SpongeSize U] [DecidableEq StmtIn] [DecidableEq U] [VCVCompatible StmtIn]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [VCVCompatible Salt] codec in
/-- Simulating a narrow-spec computation lifted into the wide spec with `hybVerifierMessageImpl`
is simulating it directly with the restricted handler. -/
lemma simulateQ_hybVerifierMessageImpl_liftComp
    (oSpecImpl : QueryImpl oSpec ProbComp) {α : Type}
    (X : OracleComp
      (D2SVerifierMessagePlusUnitOracle (U := U)
        (fsVerifierMessageOracle (StmtIn × Salt) pSpec)) α) :
    simulateQ (hybVerifierMessageImpl (instSampleable := (SampleableType.ofFintype _))
      (oSpec := oSpec) (U := U) oSpecImpl)
        (OracleComp.liftComp X
          (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
            (fsVerifierMessageOracle (StmtIn × Salt) pSpec)))
      = simulateQ (hybVerifierMessageImplR (StmtIn := StmtIn) (Salt := Salt)
          (pSpec := pSpec) (U := U) (oSpec := oSpec) oSpecImpl) X :=
  QueryImpl.simulateQ_liftComp_right_eq_of_apply _ _ (fun _ => rfl) X

variable {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Normal form of one `d2sQueryImpl` step with the memoized bridge: run the §5.4 step,
then de-abort. -/
lemma d2sQueryImpl_bridge_run
    (dq : (duplexSpongeOracle StmtIn U).Domain)
    (qs : ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P) :
    ((d2sQueryImpl (δ := δ) (T_H := T_H) (T_P := T_P)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
        (gImpl := d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
          (δ := δ) (Salt := Salt))
        (auxImpl := d2fAuxImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
          (δ := δ) (Salt := Salt))
        dq).run qs)
      = (simulateQ
          ((d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
            (δ := δ) (Salt := Salt)) +
            (d2fAuxImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) (Salt := Salt)))
          (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
            (StmtIn := StmtIn) (pSpec := pSpec) (U := U) dq).run qs).run)
        >>= fun pairOpt => match pairOpt with
          | none => failure
          | some (a, ns) => pure (a, ns)) := by
  simp only [d2sQueryImpl, StateT.run]
  refine bind_congr fun pairOpt => ?_
  rcases pairOpt with _ | ⟨a, ns⟩ <;> rfl

/-- `Hyb_3`'s line-4 output repackaging: salt binarization on the game output tuple. -/
@[simp]
def hyb3OutputRepackage
    (q : StmtIn × Option StmtOut × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
      TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)) :
    BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt) :=
  (q.1, q.2.1, (SaltCodec.encode (Salt := Salt) q.2.2.1.1, q.2.2.1.2), q.2.2.2)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeSize U]
  [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt]
  [DecidableEq StmtIn] [DecidableEq U] in
/-- **Step 1 of the per-run coupling**: `Hyb_3`'s line-4 post-processing is deterministic —
`hyb3TraceTranslation` is the identity, so `runHybridTraceMap` collapses and `hybPostProcess`
is just the salt-binarizing repackaging of the game output. -/
lemma hybPostProcess_hyb3TraceTranslation
    (x : Option (StmtIn × Option StmtOut × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
      TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec))) :
    hybPostProcess (δ := δ) (StmtOut := StmtOut)
        (hyb3TraceTranslation (Salt := Salt) (oSpec := oSpec)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) x
      = pure (x.map (hyb3OutputRepackage (δ := δ) (Salt := Salt)
          (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U))) := by
  cases x <;> simp [hybPostProcess, runHybridTraceMap, hyb3TraceTranslation,
    hyb3OutputRepackage]

end MemoConsistency

end DuplexSpongeFS.KeyLemma
