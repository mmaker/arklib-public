/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Reachability
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.VerifierStacks
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.SpongeSteps
public import VCVio.EvalDist.Monad.Disagreement.Measure
public import VCVio.EvalDist.ProbabilityBounds
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.OracleComp.QueryTracking.QueryBound
import all VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Sampler transport used by the rate-only Claim 5.24 route

Eager-cache walk atoms have a deterministic `pure` cache-pop step, which is not true when
capacities are sampled lazily.  This file provides the bridge-transport facts
the rate-only cache-pop atom needs.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

open scoped NNReal ENNReal

namespace DuplexSpongeFS.KeyLemma

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]

noncomputable local instance rateOnlyStackBaseSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

local notation "AlgoMemo" => D2SAlgoMemo StmtIn U δ Salt pSpec
local notation "FSVMsg" => fsVerifierMessageOracle (StmtIn × Salt) pSpec
local notation "CodecBridgeMemo" => d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn)
  (pSpec := pSpec) (δ := δ) (Salt := Salt)
local notation "AuxImplC" => d2fAuxImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
  (Salt := Salt)
local notation "d2sIidVectorₚ" => d2sIidVector (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
  (δ := δ)

/-- verifier message-plus-unit mirror of the §5.4 head-first/push-last unit sampler. -/
def rateOnlyD2SVerifierMessageIidVector {κ : Type} (verifierMessageSpec : OracleSpec κ) :
    (m : Nat) →
      OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) (Vector U m)
  | 0 => pure #v[]
  | m + 1 => do
      let u ← query (spec := D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
        (Sum.inr (Sum.inl ()))
      let v ← rateOnlyD2SVerifierMessageIidVector verifierMessageSpec m
      pure (v.push u)

omit [SpongeSize U] in
/-- Simulating the §5.4 iid sampler through the memoized bridge leaves the memo and abort
layers untouched. -/
lemma simulateQ_rateOnlyBridgeAux_d2sIidVector (n : ℕ) :
    simulateQ (CodecBridgeMemo + AuxImplC) (d2sIidVectorₚ n)
      = (StateT.lift (OptionT.lift (rateOnlyD2SVerifierMessageIidVector (U := U) FSVMsg n)) :
          StateT AlgoMemo
            (OptionT (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) FSVMsg)))
            (Vector U n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [d2sIidVector, rateOnlyD2SVerifierMessageIidVector, simulateQ_bind,
      simulateQ_pure, ih]
    simp only [OptionT.lift_bind, OptionT.lift_pure, ← StateT.liftM_def, liftM_bind,
      liftM_pure]
    rfl

omit [∀ i, VCVCompatible (pSpec.Message i)] codec [SaltCodec U δ Salt] [DecidableEq StmtIn]
  [DecidableEq U] [SpongeSize U] in
/-- `OptionT.run` of a lifted sampler followed by a pure continuation. -/
lemma rateOnlyAbortComp_run_lift_bind_pure {ι' : Type} {spec' : OracleSpec ι'} {α β : Type}
    (sample : OracleComp spec' α) (f : α → β) :
    (((OptionT.lift sample : AbortComp spec' α) >>=
      fun a => pure (f a) : AbortComp spec' β)).run
      = sample >>= fun a => pure (some (f a)) := by
  rw [OptionT.run_bind, OptionT.run_lift]
  simp only [Option.elimM, bind_assoc, pure_bind, Option.elim_some]
  rfl

/-! ## Stack-level failure accumulation

This is the representation-neutral Hyb3 bind rule needed by the direct rate-only squeeze
induction.  The rule itself knows nothing about Cache_p; only its head and continuation
certificates do.
-/

section RateOnlyAccumulate

variable {ι : Type} {oSpec : OracleSpec ι}
  {κ : Type} {verifierMessageSpec : OracleSpec κ}
  {M : Type} [Inhabited M] {σ : Type}
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local notation "WideSpec" => oSpec + duplexSpongeOracle StmtIn U
local notation "VMsgPlusUnit" => D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec
local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P

end RateOnlyAccumulate

/-! ## Verifier message reshaping for a lazy squeeze

An eager stack normal form materializes one full state per verifier-rate block.  A rate-only
squeeze needs only its first rate block and samples one capacity for it; the later blocks remain
an unmaterialized `RateOnlyTail`.  This section retains the common verifier message reshaper
under rate-only names.
-/

section RateOnlyVerifierMessageReshaping

variable {κ : Type} {verifierMessageSpec : OracleSpec κ}

omit [∀ i, VCVCompatible (pSpec.Message i)] codec [SaltCodec U δ Salt] [DecidableEq StmtIn]
  [DecidableEq U] [SpongeUnit U] [SpongeSize U] [VCVCompatible U] in
lemma rateOnlyLiftLift_bind {M γ β : Type}
    (X : OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) γ)
    (K : γ → OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) β) :
    ((StateT.lift (OptionT.lift X) : StateT M
      (OptionT (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec))) γ) >>=
      fun a => (StateT.lift (OptionT.lift (K a)) : StateT M
        (OptionT (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec))) β))
      = StateT.lift (OptionT.lift (X >>= K)) := by
  simp only [OptionT.lift_bind, ← StateT.liftM_def, liftM_bind]

omit [∀ i, VCVCompatible (pSpec.Message i)] codec [SaltCodec U δ Salt] [DecidableEq StmtIn]
  [DecidableEq U] [SpongeUnit U] [SpongeSize U] [VCVCompatible U] in
@[simp] lemma rateOnlyLiftLift_pure {M γ : Type} (a : γ) :
    (StateT.lift (OptionT.lift (pure a :
      OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) γ)) : StateT M
        (OptionT (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec))) γ) =
      pure a := by
  simp only [OptionT.lift_pure, ← StateT.liftM_def, liftM_pure]

/-- verifier message-plus-unit mirror of the rate-block reshaper. -/
def rateOnlyD2SVerifierMessageRateBlocksFromUnitsM :
    (m : Nat) → List U →
      OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
        { blocks : List (Vector U (SpongeSize.R U)) // blocks.length = m }
  | 0, _ => pure ⟨[], rfl⟩
  | m + 1, units => do
      let headUnits := units.take (SpongeSize.R U)
      let restUnits := units.drop (SpongeSize.R U)
      let block ←
        if hFull : headUnits.length = (SpongeSize.R U) then
          pure <| Vector.ofFn (fun j => headUnits.get ⟨j.1, by
            rw [hFull]
            exact j.2⟩)
        else do
          let padLen := (SpongeSize.R U) - headUnits.length
          let pad ← rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec padLen
          let blockList := headUnits ++ pad.toList
          have hTake : headUnits.length ≤ (SpongeSize.R U) := by
            dsimp [headUnits]
            exact List.length_take_le (SpongeSize.R U) units
          have hLen : blockList.length = (SpongeSize.R U) := by
            simp [blockList, padLen, Nat.add_sub_of_le hTake]
          pure <| Vector.ofFn (fun j => blockList.get ⟨j.1, by
            rw [hLen]
            exact j.2⟩)
      let ⟨tail, hTail⟩ ← rateOnlyD2SVerifierMessageRateBlocksFromUnitsM m restUnits
      pure ⟨block :: tail, by simp [hTail]⟩

/-- Private rate-only mirror of `d2sRateBlocksFromVerifierMessage`. -/
def rateOnlyD2SVerifierMessageRateBlocks {i : pSpec.ChallengeIdx}
    (verifierMessage : Vector U (verifierMessageSize (pSpec := pSpec) i)) :
    OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) i)) := do
  let ⟨blocks, hBlocks⟩ ← rateOnlyD2SVerifierMessageRateBlocksFromUnitsM (U := U)
    (verifierMessageSpec := verifierMessageSpec) (pSpec.Lᵥᵢ (U := U) i) verifierMessage.toList
  pure ⟨blocks.toArray, by simp [hBlocks]⟩

/-- Transport the block reshaper through the memoized bridge. -/
lemma simulateQ_rateOnlyBridgeAux_d2sRateBlocksFromUnitsM (m : ℕ) (units : List U) :
    simulateQ (CodecBridgeMemo + AuxImplC)
      (d2sRateBlocksFromUnitsM (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) m units)
      = (StateT.lift (OptionT.lift
          (rateOnlyD2SVerifierMessageRateBlocksFromUnitsM (U := U) (verifierMessageSpec := FSVMsg) m
            units)) :
        StateT AlgoMemo (OptionT (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) FSVMsg)))
          { blocks : List (Vector U (SpongeSize.R U)) // blocks.length = m }) := by
  induction m generalizing units with
  | zero =>
      rw [d2sRateBlocksFromUnitsM, rateOnlyD2SVerifierMessageRateBlocksFromUnitsM,
        simulateQ_pure, rateOnlyLiftLift_pure]
  | succ m ih =>
      rw [d2sRateBlocksFromUnitsM, rateOnlyD2SVerifierMessageRateBlocksFromUnitsM]
      by_cases hFull : (units.take (SpongeSize.R U)).length = (SpongeSize.R U)
      · simp only [dite_eq_left hFull, simulateQ_bind, simulateQ_pure, ih,
          ← rateOnlyLiftLift_pure (U := U) (M := AlgoMemo), rateOnlyLiftLift_bind]
      · simp only [dite_eq_right hFull, simulateQ_bind, simulateQ_pure,
          d2sSampleVector_eq_d2sIidVector, simulateQ_rateOnlyBridgeAux_d2sIidVector, ih,
          ← rateOnlyLiftLift_pure (U := U) (M := AlgoMemo), rateOnlyLiftLift_bind]

/-- Transport verifier message reshaping through the memoized bridge. -/
lemma simulateQ_rateOnlyBridgeAux_d2sRateBlocksFromVerifierMessage
    {i : pSpec.ChallengeIdx} (verifierMessage : Vector U (verifierMessageSize (pSpec := pSpec) i)) :
    simulateQ (CodecBridgeMemo + AuxImplC)
      (d2sRateBlocksFromVerifierMessage (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
        (i := i) verifierMessage)
      = (StateT.lift (OptionT.lift
          (rateOnlyD2SVerifierMessageRateBlocks (U := U) (verifierMessageSpec := FSVMsg)
            (i := i) verifierMessage)) : StateT AlgoMemo
        (OptionT (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) FSVMsg)))
          (Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) i))) := by
  rw [d2sRateBlocksFromVerifierMessage, rateOnlyD2SVerifierMessageRateBlocks]
  simp only [simulateQ_bind, simulateQ_pure,
    simulateQ_rateOnlyBridgeAux_d2sRateBlocksFromUnitsM,
    ← rateOnlyLiftLift_pure (U := U) (M := AlgoMemo), rateOnlyLiftLift_bind]

end RateOnlyVerifierMessageReshaping

/-! ## Distribution of the private unit sampler

The cache-pop normal form leaves an `OracleComp` over the private
`D2SVerifierMessagePlusUnitOracle`.  This is the small, semantic bridge needed by the rate-only
freshness argument: any probabilistic interpretation that answers the unit slot uniformly makes
the whole head-first/push-last sampler uniform. -/

section RateOnlySamplerDistribution

variable [Fintype U] [SampleableType U]

omit [DecidableEq U] [Fintype U] [SpongeUnit U] [SpongeSize U] [VCVCompatible U] in
/-- The private head-first/push-last unit sampler has the uniform vector distribution whenever
its `Unit →ₒ U` oracle slot is interpreted uniformly. -/
theorem evalDist_simulateQ_rateOnlyD2SVerifierMessageIidVector {κ : Type}
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U)) (m : ℕ) :
    (letI : MeasurableSpace (Vector U m) := ⊤;
      𝒟[simulateQ impl (rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec m)]
        = 𝒟[($ᵗ (Vector U m) : ProbComp _)]) := by
  have hsampler : ∀ k, rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec k =
      Vector.replicateRevM (query (spec := D2SVerifierMessagePlusUnitOracle (U := U)
        verifierMessageSpec) (Sum.inr (Sum.inl ()))) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [rateOnlyD2SVerifierMessageIidVector, Vector.replicateRevM, ih]
      rfl
  rw [hsampler]
  let : MeasurableSpace (Vector U m) := ⊤
  let : MeasurableSpace (Vector
      ((D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec).Range
        (Sum.inr (Sum.inl ()))) m) := ⊤
  change 𝒟[simulateQ' impl (Vector.replicateRevM
    (query (spec := D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (Sum.inr (Sum.inl ()))) m)] = _
  rw [Vector.map_replicateRevM]
  simpa only [simulateQ'_apply, simulateQ_HasQuery_query, hunit] using
    (OracleComp.evalDist_replicateRevM_uniform (U := U) m)

end RateOnlySamplerDistribution

/-! ## Raw `Hyb_3` bridge transport

The following small transport is representation-neutral: it only exposes the actual duplex slot
of `hyb3StackStep`
as a logged computation over the verifier message-plus-unit oracle.  Rate-only per-query atoms can
therefore reuse the existing Claim 5.24 coupling layers without recovering any eager cache
assumption.
-/

section RateOnlyBridgeStack

variable {ι : Type} {oSpec : OracleSpec ι}
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

local notation "QState" => ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P

/-- The representation-neutral bottom half of one `Hyb_3` duplex dispatch: lift the
verifier message-plus-unit computation into the wide oracle, log its queries, and run the wide
handler. -/
noncomputable def rateOnlyBridgeStack {κ γ σ : Type}
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT σ ProbComp))
    (X : OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) γ)
    (s : σ) :
    ProbComp
      ((γ × QueryLog
        (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)) × σ) :=
  (simulateQ impl
    ((simulateQ loggingOracle
      (liftComp X
        (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec))).run)).run s

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)] codec
  [SaltCodec U δ Salt] [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [LawfulTraceNablaImpl T_H T_P StmtIn U] in
/-- Stateful interpretation and private logging can only shrink the source program's support. -/
lemma mem_support_of_mem_support_rateOnlyBridgeStack {κ γ σ : Type}
    (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT σ ProbComp))
    (X : OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) γ)
    (s : σ) (z) (hz : z ∈ support (rateOnlyBridgeStack (U := U) verifierMessageSpec impl X s)) :
    z.1.1 ∈ support X := by
  exact mem_support_of_mem_support_liftComp
    (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) X z.1.1
    (OracleComp.ProgramLogic.Relational.mem_support_of_mem_support_loggedRun impl s _ hz)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)] codec
  [SaltCodec U δ Salt] [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [LawfulTraceNablaImpl T_H T_P StmtIn U] in
lemma rateOnlyBridgeStack_bind {κ γ γ' σ : Type} (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT σ ProbComp))
    (X : OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) γ)
    (f : γ → OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) γ')
    (s : σ) :
    rateOnlyBridgeStack (U := U) verifierMessageSpec impl (X >>= f) s =
      rateOnlyBridgeStack (U := U) verifierMessageSpec impl X s >>= fun q =>
        (fun r => ((r.1.1, q.1.2 ++ r.1.2), r.2)) <$>
          rateOnlyBridgeStack (U := U) verifierMessageSpec impl (f q.1.1) q.2 := by
  simp only [rateOnlyBridgeStack, liftComp_bind]
  exact wideStack_bind impl _ _ s

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)] codec
  [SaltCodec U δ Salt] [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [LawfulTraceNablaImpl T_H T_P StmtIn U] in
lemma rateOnlyBridgeStack_query {κ σ : Type} (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT σ ProbComp))
    (t : (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec).Domain) (s : σ) :
    rateOnlyBridgeStack (U := U) verifierMessageSpec impl
      (liftM ((D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec).query t)) s
      = (impl (Sum.inr t)).run s >>= fun r => pure ((r.1, [⟨Sum.inr t, r.1⟩]), r.2) := by
  rw [rateOnlyBridgeStack,
    show (liftComp
        (liftM ((D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec).query t) :
          OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) _)
        (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec))
      = (liftM ((oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec).query
          (Sum.inr t)) :
          OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
            _) from rfl]
  exact wideStack_query impl _ s

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)] codec
  [SaltCodec U δ Salt] [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [LawfulTraceNablaImpl T_H T_P StmtIn U] in
/-- Queries restricted to the auxiliary slots contribute no public log entry, under any
stateful interpretation. The source bound controls every supported execution path. -/
lemma rateOnlyBridgeStack_log_of_auxiliary {κ γ σ : Type} (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT σ ProbComp))
    (X : OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) γ)
    (h : AllQueriesSatisfy X (fun q => match q with | .inl _ => False | .inr _ => True))
    (s : σ) (z) (hz : z ∈ support (rateOnlyBridgeStack (U := U) verifierMessageSpec impl X s)) :
    filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.2 = [] := by
  classical
  let privateQuery :
      (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec).Domain →
      Prop := fun q => match q with | .inr (.inr _) => True | _ => False
  have hwide : AllQueriesSatisfy
      (liftComp X (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec))
      privateQuery := by
    rw [← isQueryBoundP_zero_iff]
    exact ((isQueryBoundP_zero_iff _ _).mpr h).liftComp_of_iff (fun q => by cases q <;> rfl)
  have hs : z.1 ∈ support ((simulateQ loggingOracle
      (liftComp X
        (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec))).run) := by
    exact mem_support_of_mem_support_simulateQ_run impl _ s hz
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨q, answer⟩ he
  have hq := OracleComp.holds_of_mem_log_of_mem_support_run_simulateQ hwide hs ⟨q, answer⟩ he
  rcases q with ambient | fs | aux
  · exact hq.elim
  · exact hq.elim
  · rfl

/-- The duplex branch of the actual `Hyb_3` handler is definitionally the rate-only bridge
stack of one raw `d2sQueryImpl` dispatch.  No cache representation appears in this fact. -/
lemma rateOnlyHyb3StackStep_inr {σ : Type}
    (impl : QueryImpl (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StateT σ ProbComp))
    (dq : (duplexSpongeOracle StmtIn U).Domain)
    (qs : QState) (m : D2SAlgoMemo StmtIn U δ Salt pSpec) (s : σ) :
    hyb3StackStep (T_H := T_H) (T_P := T_P) impl
      (d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
        (δ := δ) (Salt := Salt))
      (Sum.inr dq) qs m s =
      rateOnlyBridgeStack (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec) impl
        ((((d2sQueryImpl (δ := δ) (T_H := T_H) (T_P := T_P)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          (gImpl := d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
            (δ := δ) (Salt := Salt))
          (auxImpl := d2fAuxImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
            (δ := δ) (Salt := Salt)) dq).run qs).run m).run) s := rfl

end RateOnlyBridgeStack

end DuplexSpongeFS.KeyLemma
