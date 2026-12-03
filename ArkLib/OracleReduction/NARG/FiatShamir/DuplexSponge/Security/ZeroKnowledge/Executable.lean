/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.Defs
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.OnlineView

/-!
# Executable sampling for the duplex-sponge zero-knowledge simulator

Concrete `FinEnum` evidence supplies the coin enumeration. A mere `Fintype` does not:
`SampleableType.ofFintype` and `UniformPreimage.sampleUniformPreimage` use classical choice.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec MeasureTheory DuplexSpongeFS

namespace DuplexSpongeFS.ZeroKnowledge

/-- Uniformly sample a decoder fiber using a concrete enumeration. -/
def samplePreimageExec {A B : Type} [DecidableEq A] [Fintype B] [FinEnum B]
    (ψ : B → A) (a : A) (ha : Nonempty (OracleComp.UniformPreimage.Preimage ψ a)) :
    ProbComp B := by
  letI : DecidablePred (fun b : B => ψ b = a) := fun _ => inferInstance
  letI : FinEnum (OracleComp.UniformPreimage.Preimage ψ a) := inferInstance
  letI : SampleableType (OracleComp.UniformPreimage.Preimage ψ a) :=
    FinEnum.SampleableType _
  exact Subtype.val <$> uniformSample (OracleComp.UniformPreimage.Preimage ψ a)

/-- The concrete fiber sampler has the same output law as the finite mathematical sampler. -/
theorem evalDist_samplePreimageExec_eq {A B : Type} [DecidableEq A] [Fintype B]
    [FinEnum B]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (ψ : B → A) (a : A) (ha : Nonempty (OracleComp.UniformPreimage.Preimage ψ a)) :
    𝒟[samplePreimageExec ψ a ha] =
      𝒟[OracleComp.UniformPreimage.sampleUniformPreimage ψ a ha] := by
  classical
  let : MeasurableSpace (OracleComp.UniformPreimage.Preimage ψ a) := ⊤
  simp only [samplePreimageExec, OracleComp.UniformPreimage.sampleUniformPreimage,
    evalDist_map_of_discrete, SampleableType.evalDist_uniformSample]

@[reducible]
def vectorFinEnum (U : Type) [FinEnum U] (n : ℕ) : FinEnum (Vector U n) :=
  FinEnum.ofEquiv _ (Equiv.rootVectorEquivFin (α := U) (n := n))

@[reducible]
def sampleableVector (U : Type) [FinEnum U] [Nonempty U] (n : ℕ) :
    SampleableType (Vector U n) := by
  letI : FinEnum (Vector U n) := vectorFinEnum U n
  exact FinEnum.SampleableType _

/-- Uniform samplers have the same law regardless of the concrete enumeration. -/
theorem uniformSample_eqDist {A : Type} (s t : SampleableType A) :
    uniformSample A (h := s) =ᵈ uniformSample A (h := t) := by
  refine evalDistEq_iff_evalDist_eq.mpr ?_
  let : MeasurableSpace A := ⊤
  simp only [SampleableType.evalDist_uniformSample]

variable {n : ℕ} {pSpec : ProtocolSpec n} {U : Type}
    [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U]
    [FinEnum U] [Nonempty U]

@[reducible]
def encodedVerifierMessagesFinEnum :
    FinEnum (EncodedVerifierMessages (pSpec := pSpec) (U := U)) := by
  letI : ∀ i, FinEnum (Vector U (verifierMessageSize (pSpec := pSpec) i)) :=
    fun i => vectorFinEnum U _
  letI : FinEnum (pSpec.ChallengeIdx) := inferInstance
  exact inferInstance

/-- Exact uniform encoded-plan preimage sampling with concrete oracle coins. -/
def sampleEncodedVerifierMessagesPreimageExec
    [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (verifierMessages : pSpec.Challenges) :
    ProbComp (EncodedVerifierMessages (pSpec := pSpec) (U := U)) := by
  letI : Fintype (EncodedVerifierMessages (pSpec := pSpec) (U := U)) := inferInstance
  letI : FinEnum (EncodedVerifierMessages (pSpec := pSpec) (U := U)) :=
    encodedVerifierMessagesFinEnum
  let ψ := decodeVerifierMessages (pSpec := pSpec) (U := U)
  exact samplePreimageExec ψ verifierMessages
    (OracleComp.UniformPreimage.preimage_nonempty ψ
      (decodeVerifierMessages_surjective (pSpec := pSpec) (U := U)) verifierMessages)

omit [SpongeUnit U] [SpongeSize U] [Nonempty U] in
/-- The executable decoder-fiber sampler preserves the mathematical fiber law. -/
theorem sampleEncodedVerifierMessagesPreimageExec_law
    [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (verifierMessages : pSpec.Challenges) :
    sampleEncodedVerifierMessagesPreimageExec (pSpec := pSpec) (U := U)
      verifierMessages =ᵈ
    sampleEncodedVerifierMessagesPreimage (pSpec := pSpec) (U := U)
      verifierMessages := by
  classical
  let ψ := decodeVerifierMessages (pSpec := pSpec) (U := U)
  let h := OracleComp.UniformPreimage.preimage_nonempty ψ
    (decodeVerifierMessages_surjective (pSpec := pSpec) (U := U)) verifierMessages
  let : Fintype (EncodedVerifierMessages (pSpec := pSpec) (U := U)) := inferInstance
  let : FinEnum (EncodedVerifierMessages (pSpec := pSpec) (U := U)) :=
    encodedVerifierMessagesFinEnum
  let : MeasurableSpace (EncodedVerifierMessages (pSpec := pSpec) (U := U)) := ⊤
  apply evalDistEq_iff_evalDist_eq.mpr
  unfold sampleEncodedVerifierMessagesPreimageExec sampleEncodedVerifierMessagesPreimage
  dsimp only
  exact evalDist_samplePreimageExec_eq ψ verifierMessages h

variable {StmtIn : Type} [VCVCompatible U]

/-- The compiled prover with an executable salt sampler. -/
def dsfsZKProverExec
    {WitIn : Type} [VCVCompatible StmtIn]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    (δ : ℕ) (prover : Prover unifSpec StmtIn WitIn Bool Unit pSpec) :
    Reduction.NARGZKProver (duplexSpongeOracle StmtIn U)
      StmtIn WitIn (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :=
  Reduction.NonInteractiveProver.toNARGZKProver
    (prover.duplexSpongeFiatShamir δ
      (uniformSample (Vector U δ) (h := sampleableVector U δ)))

/-- The executable and mathematical salt samplers induce the same prover output law. -/
theorem dsfsZKProverExec_law
    {WitIn : Type} [VCVCompatible StmtIn]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    (impl : QueryImpl (unifSpec + duplexSpongeOracle StmtIn U) ProbComp)
    (hcoin : ∀ {A : Type} (oa : ProbComp A),
      simulateQ impl (liftM oa : OracleComp (unifSpec + duplexSpongeOracle StmtIn U) A) = oa)
    (δ : ℕ) (prover : Prover unifSpec StmtIn WitIn Bool Unit pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    simulateQ impl (dsfsZKProverExec (pSpec := pSpec) (U := U) δ prover stmt wit) =ᵈ
      simulateQ impl (dsfsZKProver (pSpec := pSpec) (U := U) δ prover stmt wit) := by
  simp only [dsfsZKProverExec, dsfsZKProver,
    Reduction.NonInteractiveProver.toNARGZKProver,
    Prover.duplexSpongeFiatShamir, simulateQ_bind]
  simp only [Prover.generateDSFSPayload, simulateQ_bind, simulateQ_pure, hcoin,
    bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun sponge0 => ?_
  exact (uniformSample_eqDist (sampleableVector U δ) (SampleableType.ofFintype _)).bind
    fun _ => EvalDistEq.rfl

/-- Canonical private coins preserve the executable prover law. -/
theorem dsfsZKProverExec_law_canonical
    {WitIn : Type} [VCVCompatible StmtIn]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (δ : ℕ) (prover : Prover unifSpec StmtIn WitIn Bool Unit pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    simulateQ (QueryImpl.id' unifSpec + publicImpl)
        (dsfsZKProverExec (pSpec := pSpec) (U := U) δ prover stmt wit) =ᵈ
      simulateQ (QueryImpl.id' unifSpec + publicImpl)
        (dsfsZKProver (pSpec := pSpec) (U := U) δ prover stmt wit) := by
  apply dsfsZKProverExec_law
  intro A oa
  rw [QueryImpl.simulateQ_add_liftM_left, simulateQ_id']

/-- Concrete salt sampling preserves the complete adaptive real experiment. -/
theorem adaptiveNARGZKRealExp_exec_law
    {WitIn Output : Type} {admissible : StmtIn → WitIn → Prop}
    [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (δ : ℕ) (prover : Prover unifSpec StmtIn WitIn Bool Unit pSpec)
    {Carrier : Type} (sampleOracle : ProbComp Carrier)
    (oracleImpl : Carrier → QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (adversary : Reduction.NARGZKAdversary
      (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible) :
    Reduction.adaptiveNARGZKRealExp sampleOracle oracleImpl
        (dsfsZKProverExec (pSpec := pSpec) (U := U) δ prover) adversary =ᵈ
      Reduction.adaptiveNARGZKRealExp sampleOracle oracleImpl
        (dsfsZKProver (pSpec := pSpec) (U := U) δ prover) adversary := by
  simp only [Reduction.adaptiveNARGZKRealExp]
  refine EvalDistEq.bind_right _ fun realization => ?_
  refine EvalDistEq.bind_right _ fun choice => ?_
  exact (dsfsZKProverExec_law_canonical (pSpec := pSpec) (U := U)
    (oracleImpl realization) δ prover choice.1.1.1 choice.1.1.2).bind
    fun _ => EvalDistEq.rfl


/-- Rate blocks with executable sampling for the final partial block. -/
def rateBlocksFromUnitsMExec :
    (m : ℕ) → List U →
      ProbComp {blocks : List (Vector U (SpongeSize.R U)) // blocks.length = m}
  | 0, _ => pure ⟨[], rfl⟩
  | m + 1, units => do
      let headUnits := units.take (SpongeSize.R U)
      let restUnits := units.drop (SpongeSize.R U)
      let block ←
        if hFull : headUnits.length = SpongeSize.R U then
          pure <| Vector.ofFn fun j => headUnits.get ⟨j.1, by rw [hFull]; exact j.2⟩
        else do
          let padLen := SpongeSize.R U - headUnits.length
          let pad ← uniformSample (Vector U padLen) (h := sampleableVector U padLen)
          let blockList := headUnits ++ pad.toList
          have hTake : headUnits.length ≤ SpongeSize.R U :=
            List.length_take_le (SpongeSize.R U) units
          have hLen : blockList.length = SpongeSize.R U := by
            simp [blockList, padLen, Nat.add_sub_of_le hTake]
          pure <| Vector.ofFn fun j => blockList.get ⟨j.1, by rw [hLen]; exact j.2⟩
      let ⟨tail, hTail⟩ ← rateBlocksFromUnitsMExec m restUnits
      pure ⟨block :: tail, by simp [hTail]⟩

omit [SpongeUnit U] in
private theorem rateBlocksFromUnitsMExec_law (m : ℕ) (units : List U) :
    rateBlocksFromUnitsMExec (U := U) m units =ᵈ
      rateBlocksFromUnitsM (U := U) m units := by
  induction m generalizing units with
  | zero => exact EvalDistEq.rfl
  | succ m ih =>
      simp only [rateBlocksFromUnitsMExec, rateBlocksFromUnitsM]
      by_cases hFull : (units.take (SpongeSize.R U)).length = SpongeSize.R U
      · simp only [hFull, dite_true, pure_bind]
        exact (ih (units.drop (SpongeSize.R U))).bind fun _ => EvalDistEq.rfl
      · simp only [hFull, dite_false, pure_bind]
        refine (uniformSample_eqDist
          (sampleableVector U (SpongeSize.R U - (units.take (SpongeSize.R U)).length))
          (SampleableType.ofFintype _)).bind fun _ => ?_
        exact (ih (units.drop (SpongeSize.R U))).bind fun _ => EvalDistEq.rfl

/-- `ProgramBlocks` with concrete padding and capacity coins. -/
def programBlocksExec (i : pSpec.ChallengeIdx)
    (sponge : CanonicalDuplexSponge U)
    (encoded : EncodedVerifierMessage (pSpec := pSpec) (U := U) i) :
    ProbComp (ProgramBlocksOutput U) := do
  let ⟨blocks, hBlocks⟩ ←
    rateBlocksFromUnitsMExec (U := U) (verifierMessageBlockCount (U := U) i) encoded.toList
  let rateBlocks : Vector (Vector U (SpongeSize.R U))
      (verifierMessageBlockCount (U := U) i) :=
    ⟨blocks.toArray, by simpa using hBlocks⟩
  let capSample : SampleableType (Vector (Vector U (SpongeSize.C U))
      (verifierMessageBlockCount (U := U) i)) := by
    letI : FinEnum (Vector U (SpongeSize.C U)) := vectorFinEnum U _
    exact sampleableVector _ _
  let capacities ← uniformSample (Vector (Vector U (SpongeSize.C U))
    (verifierMessageBlockCount (U := U) i)) (h := capSample)
  pure (programBlocksFromSamples
    (len := verifierMessageSize (pSpec := pSpec) i) sponge rateBlocks capacities)

/-- Executable block padding and capacity draws preserve the ideal programming law. -/
theorem programBlocksExec_law (i : pSpec.ChallengeIdx)
    (sponge : CanonicalDuplexSponge U)
    (encoded : EncodedVerifierMessage (pSpec := pSpec) (U := U) i) :
    programBlocksExec (pSpec := pSpec) (U := U) i sponge encoded =ᵈ
      programBlocks (pSpec := pSpec) (U := U) i sponge encoded := by
  unfold programBlocksExec programBlocks
  refine (rateBlocksFromUnitsMExec_law _ _).bind fun ⟨blocks, hBlocks⟩ => ?_
  dsimp only
  let capSample : SampleableType (Vector (Vector U (SpongeSize.C U))
      (verifierMessageBlockCount (pSpec := pSpec) (U := U) i)) := by
    letI : FinEnum (Vector U (SpongeSize.C U)) := vectorFinEnum U _
    exact sampleableVector _ _
  exact (uniformSample_eqDist capSample (SampleableType.ofFintype _)).bind
    fun _ => EvalDistEq.rfl

/-- One executable verifier/programming round. -/
def compilePlannedViewRoundExec (messages : pSpec.Messages)
    (encodedVerifierMessages : ∀ i, EncodedVerifierMessage (pSpec := pSpec) (U := U) i)
    (i : Fin n)
    (previous : OracleComp (unifSpec + duplexSpongeForwardOracle StmtIn U)
      (CanonicalDuplexSponge U × PermutationProgram U)) :
    OracleComp (unifSpec + duplexSpongeForwardOracle StmtIn U)
      (CanonicalDuplexSponge U × PermutationProgram U) := do
  let ⟨currentSponge, program⟩ ← previous
  match hDir : pSpec.dir i with
  | .P_to_V =>
      let idx : pSpec.MessageIdx := ⟨i, hDir⟩
      let nextSponge ←
        liftM (m := OracleComp (unifSpec + duplexSpongeForwardOracle StmtIn U))
          (DuplexSponge.absorb currentSponge (codec.encode idx (messages idx)).toList)
      pure (nextSponge, program)
  | .V_to_P =>
      let idx : pSpec.ChallengeIdx := ⟨i, hDir⟩
      let programmed ← programBlocksExec (pSpec := pSpec) (U := U) idx currentSponge
        (encodedVerifierMessages idx)
      pure (programmed.sponge, program ++ programmed.program)

/-- One compiled round preserves its output law under a canonical private-coin handler. -/
private theorem compilePlannedViewRoundExec_law
    (impl : QueryImpl (unifSpec + duplexSpongeForwardOracle StmtIn U) ProbComp)
    (hcoin : ∀ {A : Type} (oa : ProbComp A),
      simulateQ impl (liftM oa : OracleComp
        (unifSpec + duplexSpongeForwardOracle StmtIn U) A) = oa)
    (messages : pSpec.Messages)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (i : Fin n)
    (previous : OracleComp (unifSpec + duplexSpongeForwardOracle StmtIn U)
      (CanonicalDuplexSponge U × PermutationProgram U)) :
    simulateQ impl (compilePlannedViewRoundExec messages encoded i previous) =ᵈ
      simulateQ impl (compilePlannedViewRound messages encoded i previous) := by
  simp only [compilePlannedViewRoundExec, compilePlannedViewRound, simulateQ_bind]
  refine EvalDistEq.bind_right _ fun ⟨sponge, program⟩ => ?_
  split <;> rename_i hDir
  · split <;> rename_i hDir'
    · exact EvalDistEq.rfl
    · cases hDir.symm.trans hDir'
  · split <;> rename_i hDir'
    · cases hDir.symm.trans hDir'
    · simp only [simulateQ_bind, hcoin, simulateQ_pure]
      exact (programBlocksExec_law ⟨i, hDir⟩ sponge (encoded ⟨i, hDir⟩)).bind
        fun _ => EvalDistEq.rfl

/-- Compile all rounds while accumulating program edges in installation order. -/
def compilePlannedViewRoundsExec (messages : pSpec.Messages)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (sponge : CanonicalDuplexSponge U) (k : Fin (n + 1)) :
    OracleComp (unifSpec + duplexSpongeForwardOracle StmtIn U)
      (CanonicalDuplexSponge U × PermutationProgram U) :=
  (fun (state, edges) => (state, edges.reverse)) <$> Fin.induction
    (motive := fun _ => OracleComp (unifSpec + duplexSpongeForwardOracle StmtIn U)
      (CanonicalDuplexSponge U × PermutationProgram U))
    (pure (sponge, []))
    (fun i previous => do
      let (state, edges) ← previous
      let (next, roundEdges) ← compilePlannedViewRoundExec messages encoded i (pure (state, []))
      pure (next, roundEdges.reverseAux edges)) k

omit [VCVCompatible U] in
/-- Reverse accumulation is equivalent to the direct executable round fold. -/
private theorem compilePlannedViewRoundsExec_eq (messages : pSpec.Messages)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (sponge : CanonicalDuplexSponge U) (k : Fin (n + 1)) :
    compilePlannedViewRoundsExec (StmtIn := StmtIn) messages encoded sponge k =
      Fin.induction (pure (sponge, []))
        (compilePlannedViewRoundExec (StmtIn := StmtIn) messages encoded) k := by
  induction k using Fin.induction with
  | zero => simp [compilePlannedViewRoundsExec, Fin.induction_zero]
  | succ i ih =>
      rw [Fin.induction_succ, ← ih]
      simp only [compilePlannedViewRoundsExec, Fin.induction_succ, map_bind,
        compilePlannedViewRoundExec, bind_map_left, pure_bind]
      apply bind_congr
      rintro ⟨state, edges⟩
      split <;> simp [List.reverse_append]

/-- Every executable prefix has the same law as the mathematical compiler prefix. -/
private theorem compilePlannedViewRoundsExec_law
    (impl : QueryImpl (unifSpec + duplexSpongeForwardOracle StmtIn U) ProbComp)
    (hcoin : ∀ {A : Type} (oa : ProbComp A),
      simulateQ impl (liftM oa : OracleComp
        (unifSpec + duplexSpongeForwardOracle StmtIn U) A) = oa)
    (messages : pSpec.Messages)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (sponge : CanonicalDuplexSponge U) (k : Fin (n + 1)) :
    simulateQ impl (compilePlannedViewRoundsExec (StmtIn := StmtIn)
      messages encoded sponge k) =ᵈ
    simulateQ impl (compilePlannedViewRounds (StmtIn := StmtIn)
      messages encoded sponge k) := by
  rw [compilePlannedViewRoundsExec_eq, compilePlannedViewRounds_eq]
  induction k using Fin.induction with
  | zero => exact EvalDistEq.rfl
  | succ i ih =>
      simp only [Fin.induction_succ]
      calc
        _ =ᵈ simulateQ impl (compilePlannedViewRound (StmtIn := StmtIn)
            messages encoded i (Fin.induction (pure (sponge, []))
              (compilePlannedViewRoundExec (StmtIn := StmtIn) messages encoded) i.castSucc)) :=
          compilePlannedViewRoundExec_law impl hcoin messages encoded i _
        _ =ᵈ _ := by
          simp only [compilePlannedViewRound, simulateQ_bind]
          exact ih.bind fun _ => EvalDistEq.rfl

/-- Compile a planned view with executable salt, padding, and capacity samples. -/
def compilePlannedViewExec
    [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (δ : ℕ) (stmt : StmtIn)
    (view : PlannedVerifierView (pSpec := pSpec) (U := U)) :
    OracleComp (unifSpec + duplexSpongeForwardOracle StmtIn U)
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ × PermutationProgram U) := do
  let salt ← uniformSample (Vector U δ) (h := sampleableVector U δ)
  let sponge0 : CanonicalDuplexSponge U ←
    liftM (m := OracleComp (unifSpec + duplexSpongeForwardOracle StmtIn U))
      (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) stmt)
  let sponge ← simulateQ
    (⟨fun q => query (spec := unifSpec + duplexSpongeForwardOracle StmtIn U)
      (.inr (.inr q))⟩ : QueryImpl _ _)
    (DuplexSponge.absorb sponge0 salt.toList)
  let result ← compilePlannedViewRoundsExec (StmtIn := StmtIn) view.1 view.2 sponge
    (Fin.last n)
  pure ((salt, view.1), result.2)

/-- The executable exact-plan compiler preserves its mathematical output law. -/
private theorem compilePlannedViewExec_law
    [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (impl : QueryImpl (unifSpec + duplexSpongeForwardOracle StmtIn U) ProbComp)
    (hcoin : ∀ {A : Type} (oa : ProbComp A),
      simulateQ impl (liftM oa : OracleComp
        (unifSpec + duplexSpongeForwardOracle StmtIn U) A) = oa)
    (δ : ℕ) (stmt : StmtIn)
    (view : PlannedVerifierView (pSpec := pSpec) (U := U)) :
    simulateQ impl (compilePlannedViewExec (pSpec := pSpec) (U := U) δ stmt view) =ᵈ
      simulateQ impl (compilePlannedView (pSpec := pSpec) (U := U) δ stmt view) := by
  simp only [compilePlannedViewExec, compilePlannedView, simulateQ_bind, hcoin,
    simulateQ_pure]
  refine (uniformSample_eqDist (sampleableVector U δ) (SampleableType.ofFintype _)).bind
    fun salt => ?_
  refine EvalDistEq.bind_right _ fun sponge0 => ?_
  refine EvalDistEq.bind_right _ fun sponge => ?_
  exact (compilePlannedViewRoundsExec_law impl hcoin view.1 view.2 sponge
    (Fin.last n)).bind fun _ => EvalDistEq.rfl

/-- Select executable decoder preimages for a public-coin view. -/
def planVerifierViewExec [∀ i, VCVCompatible (pSpec.Challenge i)]
    (view : Reduction.IPVerifierView StmtIn pSpec) :
    ProbComp (PlannedVerifierView (pSpec := pSpec) (U := U)) := do
  let encoded ← sampleEncodedVerifierMessagesPreimageExec
    (pSpec := pSpec) (U := U) view.2.challenges
  pure (view.2.messages, encoded)

omit [SpongeUnit U] [SpongeSize U] [Nonempty U] in
/-- Concrete fiber sampling preserves the planned-view distribution. -/
theorem planVerifierViewExec_law [∀ i, VCVCompatible (pSpec.Challenge i)]
    (view : Reduction.IPVerifierView StmtIn pSpec) :
    planVerifierViewExec (pSpec := pSpec) (U := U) view =ᵈ
      planVerifierView (pSpec := pSpec) (U := U) view := by
  simp only [planVerifierViewExec, planVerifierView]
  exact (sampleEncodedVerifierMessagesPreimageExec_law view.2.challenges).bind
    fun _ => EvalDistEq.rfl

/-- Compile a simulated view through executable verifier-preimage and block samplers. -/
def compileSimulatedViewExec
    [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (δ : ℕ) (view : Reduction.IPVerifierView StmtIn pSpec) :
    OracleComp (unifSpec + duplexSpongeForwardOracle StmtIn U)
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ × PermutationProgram U) := do
  let plan ← liftUniformToForward (StmtIn := StmtIn) (U := U)
    (planVerifierViewExec (pSpec := pSpec) (U := U) view)
  compilePlannedViewExec (pSpec := pSpec) (U := U) δ view.1 plan

/-- Executable preimage and block sampling preserve the compiled-view law. -/
private theorem compileSimulatedViewExec_law
    [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (impl : QueryImpl (unifSpec + duplexSpongeForwardOracle StmtIn U) ProbComp)
    (hcoin : ∀ {A : Type} (oa : ProbComp A),
      simulateQ impl (liftM oa : OracleComp
        (unifSpec + duplexSpongeForwardOracle StmtIn U) A) = oa)
    (hplan : ∀ {A : Type} (oa : ProbComp A),
      simulateQ impl (liftUniformToForward (StmtIn := StmtIn) (U := U) oa) = oa)
    (δ : ℕ) (view : Reduction.IPVerifierView StmtIn pSpec) :
    simulateQ impl (compileSimulatedViewExec (pSpec := pSpec) (U := U) δ view) =ᵈ
      simulateQ impl (compileSimulatedView (pSpec := pSpec) (U := U) δ view) := by
  simp only [compileSimulatedViewExec, compileSimulatedView, simulateQ_bind, hplan]
  exact (planVerifierViewExec_law view).bind fun plan =>
    compilePlannedViewExec_law impl hcoin δ view.1 plan

/-- The executable compiler agrees with the mathematical compiler under canonical coin handling. -/
private theorem compileSimulatedViewExec_law_canonical
    [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (hashImpl : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) ProbComp)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (δ : ℕ) (view : Reduction.IPVerifierView StmtIn pSpec) :
    simulateQ (OnlineView.compilerImpl hashImpl forwardImpl)
      (compileSimulatedViewExec (pSpec := pSpec) (U := U) δ view) =ᵈ
    simulateQ (OnlineView.compilerImpl hashImpl forwardImpl)
      (compileSimulatedView (pSpec := pSpec) (U := U) δ view) := by
  apply compileSimulatedViewExec_law
  · intro A oa
    exact OnlineView.simulateQ_compiler_lift_uniform hashImpl forwardImpl oa
  · intro A oa
    exact OnlineView.simulateQ_compiler_lift_uniform hashImpl forwardImpl oa

/-- Executable compiler for the simulator's public view. -/
def dsfsViewCompilerExec
    [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (δ : ℕ) :
    Reduction.NARGZKViewCompiler
      (duplexSpongeOracle StmtIn U)
      StmtIn (Reduction.IPVerifierView StmtIn pSpec)
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) (PermutationProgram U) :=
  fun stmt view =>
    liftForwardToFull (StmtIn := StmtIn) (U := U)
      (compileSimulatedViewExec (pSpec := pSpec) (U := U) δ (stmt, view.2))

/-- The executable and mathematical view compilers induce the same output law. -/
theorem dsfsViewCompilerExec_law
    [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (δ : ℕ) (stmt : StmtIn) (view : Reduction.IPVerifierView StmtIn pSpec) :
    simulateQ (QueryImpl.id' unifSpec + publicImpl)
      (dsfsViewCompilerExec (pSpec := pSpec) (U := U) δ stmt view) =ᵈ
    simulateQ (QueryImpl.id' unifSpec + publicImpl)
      (dsfsViewCompiler (pSpec := pSpec) (U := U) δ stmt view) := by
  simp only [dsfsViewCompilerExec, dsfsViewCompiler,
    OnlineView.simulateQ_liftForwardToFull]
  exact compileSimulatedViewExec_law_canonical
    ⟨fun stmt => publicImpl (.inl stmt)⟩
    ⟨fun state => publicImpl (.inr (.inl state))⟩ δ (stmt, view.2)

/-- Construction 7.5 with concrete finite enumeration for every internal random choice. -/
def dsfsZKSimulator
    [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (δ : ℕ) (viewSimulator : Reduction.HonestVerifierSimulator StmtIn pSpec)
    (stmt : StmtIn) :
    OracleComp (unifSpec + duplexSpongeOracle StmtIn U)
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ × PermutationProgram U) := do
  let simulatedView ← liftForwardToFull (StmtIn := StmtIn) (U := U)
    (liftUniformToForward (StmtIn := StmtIn) (U := U) (viewSimulator stmt))
  dsfsViewCompilerExec (pSpec := pSpec) (U := U) δ stmt simulatedView

end DuplexSpongeFS.ZeroKnowledge
