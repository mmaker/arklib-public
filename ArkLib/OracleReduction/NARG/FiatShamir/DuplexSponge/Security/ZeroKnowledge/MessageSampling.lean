/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.OnlineView
public import VCVio.EvalDist.Monad.DependentTable

/-!
# Causal fixed-plan prefixes of the exact compiler

A fixed-plan execution reads only verifier-message coordinates strictly before its stopping
round. Updating an unseen coordinate leaves the entire computation unchanged. The reversible
coordinate-update law then identifies its next consumed verifier message with a fresh sample,
retaining the transcript, prover private state, sponge, and complete chronological program.

The final factorization connects this same prefix directly to the actual plan-first compiler.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.VerifierMessageSampling

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/- `Prelude` deliberately keeps the `VCVCompatible → FinEnum → SampleableType` chain out of
instance search, since both classes carry computational data. Install the canonical samplers
locally, reusing the explicit upstream definitions so that the terms elaborated here are the very
ones used by `hyb1VerifierMessagePlan` and by `Section 7`'s notation. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

local instance sampleableEncodedVerifierMessagesInst :
    SampleableType (EncodedVerifierMessages (pSpec := pSpec) (U := U)) :=
  sampleableEncodedVerifierMessages

/- Must be the element-wise vector sampler, not `(SampleableType.ofFintype _)` at the vector
type: `ProgrammedSqueeze`'s squeeze lemmas are stated against the element-wise one, and the two
are equal in law but not definitionally. -/
@[reducible] local instance sampleableEncodedVerifierMessageInst (i : pSpec.ChallengeIdx) :
    SampleableType (EncodedVerifierMessage (pSpec := pSpec) (U := U) i) :=
  inferInstanceAs (SampleableType (Vector U (verifierMessageSize i)))

/-- The complete state retained by the causal fixed-plan prefix. -/
abbrev RunState (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (i : Fin (n + 1)) :=
  (pSpec.Transcript i × prover.PrvState i) × OnlineView.CompilerState U

/-- Interleaved execution against the exact decoded table of a fixed encoded plan. -/
def runFixed (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (initial : ProbComp (OnlineView.CompilerState U)) (stmt : StmtIn) (wit : WitIn)
    (i : Fin (n + 1)) : ProbComp (RunState (U := U) prover i) :=
  Fin.induction
    (do
      let s ← initial
      pure ((default, prover.input (stmt, wit)), s))
    (fun j previous => do
      let ⟨prv, s⟩ ← previous
      let next ← simulateQ (OnlineView.fixedVerifierMessageImpl encoded)
        (prover.processRound j (pure prv))
      let compiled ← OnlineView.compileRound forwardImpl encoded j next.1 s
      pure (next, compiled)) i

/-- One prover-message round uses the freshly produced message in the compiler absorption. -/
def proverMessageRound (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (j : pSpec.MessageIdx) (state : RunState (U := U) prover j.1.castSucc) :
    ProbComp (RunState (U := U) prover j.1.succ) := do
  let msg ← prover.sendMessage j state.1.2
  let sponge ← simulateQ forwardImpl (state.2.1.absorb (Codec.encode j msg.1).toList)
  pure ((state.1.1.concat msg.1, msg.2), (sponge, state.2.2))

/-- One verifier round feeds the same encoded verifier message to the decoder and `programBlocks`.
-/
def verifierMessageRound (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (j : pSpec.ChallengeIdx) (encoded : EncodedVerifierMessage (pSpec := pSpec) (U := U) j)
    (state : RunState (U := U) prover j.1.castSucc) :
    ProbComp (RunState (U := U) prover j.1.succ) := do
  let receive ← prover.receiveChallenge j state.1.2
  let compiled ← programBlocks (pSpec := pSpec) (U := U) j state.2.1 encoded
  pure ((state.1.1.concat (Codec.decode j encoded), receive (Codec.decode j encoded)),
    (compiled.sponge, state.2.2 ++ compiled.program))

/-- A round using one coordinate of a fixed encoded plan. -/
def fixedRound (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (j : Fin n) (state : RunState (U := U) prover j.castSucc) :
    ProbComp (RunState (U := U) prover j.succ) :=
  match h : pSpec.dir j with
  | .P_to_V => proverMessageRound prover forwardImpl ⟨j, h⟩ state
  | .V_to_P => verifierMessageRound prover ⟨j, h⟩ (encoded ⟨j, h⟩) state

/-- An online round samples its encoded verifier message only in the verifier branch. -/
def onlineRound (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (j : Fin n) (state : RunState (U := U) prover j.castSucc) :
    ProbComp (RunState (U := U) prover j.succ) :=
  match h : pSpec.dir j with
  | .P_to_V => proverMessageRound prover forwardImpl ⟨j, h⟩ state
  | .V_to_P => do
    let encoded ← $ᵗ (EncodedVerifierMessage (pSpec := pSpec) (U := U) ⟨j, h⟩)
    verifierMessageRound prover ⟨j, h⟩ encoded state

omit [VCVCompatible U] [SpongeUnit U] [SpongeSize U] in
/-- The fixed verifier message handler leaves the prover's canonical private coins unchanged. -/
theorem simulateQ_fixed_uniform {A : Type}
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U)) (oa : ProbComp A) :
    simulateQ (OnlineView.fixedVerifierMessageImpl encoded)
      (liftM oa : OracleComp (unifSpec + [pSpec.Challenge]ₒ) A) = oa := by
  calc
    _ = simulateQ (QueryImpl.id' unifSpec) oa := by
      apply QueryImpl.simulateQ_liftM_eq_of_query
      intro q
      change (QueryImpl.id' unifSpec q >>= pure) = _
      simp
    _ = oa := by simp

/-- The explicit fixed round is the original prover step followed by its compiler step. -/
theorem fixedRound_eq (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (j : Fin n) (state : RunState (U := U) prover j.castSucc) :
    fixedRound prover forwardImpl encoded j state = (do
      let next ← simulateQ (OnlineView.fixedVerifierMessageImpl encoded)
        (prover.processRound j (pure state.1))
      let compiled ← OnlineView.compileRound forwardImpl encoded j next.1 state.2
      pure (next, compiled)) := by
  unfold fixedRound
  split <;> rename_i hDir
  · rw [Prover.processRound_of_dir_eq_P_to_V _ hDir]
    simp only [pure_bind, OnlineView.compileRound]
    split <;> rename_i hDir'
    · simp [proverMessageRound, simulateQ_fixed_uniform, Transcript.concat]
    · cases hDir.symm.trans hDir'
  · rw [Prover.processRound_of_dir_eq_V_to_P _ hDir]
    simp only [pure_bind, OnlineView.compileRound]
    split <;> rename_i hDir'
    · cases hDir.symm.trans hDir'
    · rw [simulateQ_bind]
      conv_rhs =>
        enter [1, 1]
        change (pure (Codec.decode ⟨j, hDir⟩ (encoded ⟨j, hDir⟩)) >>= pure)
        rw [pure_bind]
      simp [verifierMessageRound, simulateQ_fixed_uniform]

/-- A successor fixed execution factors through its preceding execution and explicit round. -/
theorem runFixed_succ (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (initial : ProbComp (OnlineView.CompilerState U)) (stmt : StmtIn) (wit : WitIn)
    (j : Fin n) :
    runFixed prover forwardImpl encoded initial stmt wit j.succ = (do
      let state ← runFixed prover forwardImpl encoded initial stmt wit j.castSucc
      fixedRound prover forwardImpl encoded j state) := by
  simp only [runFixed, Fin.induction_succ, fixedRound_eq]

/-- Fixed executions are syntactically equal when their already consumed coordinates agree. -/
theorem runFixed_congr (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded encoded' : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (initial : ProbComp (OnlineView.CompilerState U)) (stmt : StmtIn) (wit : WitIn)
    (i : Fin (n + 1))
    (h : ∀ j : pSpec.ChallengeIdx, j.1.1 < i.1 → encoded j = encoded' j) :
    runFixed prover forwardImpl encoded initial stmt wit i =
      runFixed prover forwardImpl encoded' initial stmt wit i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [runFixed_succ, runFixed_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    congr 1
    funext state
    unfold fixedRound
    split
    · rfl
    · rw [h ⟨i, ‹pSpec.dir i = .V_to_P›⟩ (by simp)]

/-- Updating an unseen coordinate leaves the complete executed prefix unchanged. -/
theorem runFixed_update_future (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (initial : ProbComp (OnlineView.CompilerState U)) (stmt : StmtIn) (wit : WitIn)
    (i : Fin (n + 1)) (j : pSpec.ChallengeIdx) (hij : i.1 ≤ j.1.1)
    (y : EncodedVerifierMessage (pSpec := pSpec) (U := U) j) :
    runFixed prover forwardImpl (Function.update encoded j y) initial stmt wit i =
      runFixed prover forwardImpl encoded initial stmt wit i := by
  apply runFixed_congr
  intro k hk
  apply Function.update_of_ne
  intro hkj
  subst k
  omega

/-- An unseen encoded coordinate is jointly independent of the complete preceding run.
This follows from the reversible update law and syntactic causality, not a marginal-uniformity
or independence premise. The arbitrary continuation retains both the prefix and the answer. -/
theorem evalDist_runFixed_unseen {A : Type}
    (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (initial : ProbComp (OnlineView.CompilerState U)) (stmt : StmtIn) (wit : WitIn)
    (i : Fin (n + 1)) (j : pSpec.ChallengeIdx) (hij : i.1 ≤ j.1.1)
    (next : RunState (U := U) prover i → EncodedVerifierMessage (pSpec := pSpec) (U := U) j →
      ProbComp A) :
    (letI : MeasurableSpace A := ⊤
    𝒟[do
      let encoded ← $ᵗ (EncodedVerifierMessages (pSpec := pSpec) (U := U))
      let state ← runFixed prover forwardImpl encoded initial stmt wit i
      next state (encoded j)] =
    𝒟[do
      let encoded ← $ᵗ (EncodedVerifierMessages (pSpec := pSpec) (U := U))
      let state ← runFixed prover forwardImpl encoded initial stmt wit i
      let y ← $ᵗ (EncodedVerifierMessage (pSpec := pSpec) (U := U) j)
      next state y]) := by
  let : MeasurableSpace A := ⊤
  let : ∀ k, MeasurableSpace (EncodedVerifierMessage (pSpec := pSpec) (U := U) k) := fun _ => ⊤
  have h := evalDist_bind_bind_update_dependent j
    ($ᵗ (EncodedVerifierMessage (pSpec := pSpec) (U := U) j))
    ($ᵗ (EncodedVerifierMessages (pSpec := pSpec) (U := U)))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample
    (fun encoded => do
      let state ← runFixed prover forwardImpl encoded initial stmt wit i
      next state (encoded j))
  have hupdate (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U)) :=
    runFixed_update_future prover forwardImpl encoded initial stmt wit i j hij
  simp only [hupdate, Function.update_self] at h
  rw [← h]
  exact (OracleComp.evalDist_bind_bind_swap _ _ _).trans
    (evalDist_bind_congr _ _ _ fun encoded =>
      OracleComp.evalDist_bind_bind_swap _ _ (fun y state => next state y))

/-- Running the honest prover first and then compiling its transcript gives the same joint
law as interleaving their steps. This keeps the prover state and the complete compiler state. -/
theorem evalDist_runFixed_plan
    (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (initial : ProbComp (OnlineView.CompilerState U)) (stmt : StmtIn) (wit : WitIn)
    (i : Fin (n + 1)) :
    (letI : MeasurableSpace (RunState (U := U) prover i) := ⊤
    𝒟[runFixed prover forwardImpl encoded initial stmt wit i] =
      𝒟[do
        let prv ← simulateQ (OnlineView.fixedVerifierMessageImpl encoded)
          (prover.runToRound i stmt wit)
        let compiled ← OnlineView.compilePrefix forwardImpl encoded initial i prv.1
        pure (prv, compiled)]) := by
  induction i using Fin.induction with
  | zero => simp [runFixed, Prover.runToRound, OnlineView.compilePrefix]
  | succ i ih =>
    let : MeasurableSpace
      ((pSpec.Transcript i.succ × prover.PrvState i.succ) × OnlineView.CompilerState U) := ⊤
    simp only [runFixed, Fin.induction_succ]
    simp only [runFixed] at ih
    rw [((evalDistEq_iff_evalDist_eq.mpr ih).bind_left _).evalDist_eq]
    conv_rhs => rw [Prover.runToRound, Fin.induction_succ, OnlineView.processRound_bind]
    simp only [Prover.runToRound, simulateQ_bind, OnlineView.compilePrefix,
      Fin.induction_succ, bind_assoc, pure_bind]
    refine evalDist_bind_congr _ _ _ fun prv => ?_
    rw [OracleComp.evalDist_bind_bind_swap]
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun next hnext => ?_
    rw [OnlineView.processRound_transcriptInit_of_mem_support prover
      (OnlineView.fixedVerifierMessageImpl encoded) i prv.1 prv.2 hnext]

/-- The full-plan successor law samples a verifier message independently only when consumed.
It retains the whole executed prefix and chronological program. -/
theorem evalDist_sampled_runFixed_succ
    (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (initial : ProbComp (OnlineView.CompilerState U)) (stmt : StmtIn) (wit : WitIn)
    (i : Fin n) :
    (letI : MeasurableSpace (RunState (U := U) prover i.succ) := ⊤
    𝒟[do
      let encoded ← $ᵗ (EncodedVerifierMessages (pSpec := pSpec) (U := U))
      runFixed prover forwardImpl encoded initial stmt wit i.succ] =
    𝒟[do
      let encoded ← $ᵗ (EncodedVerifierMessages (pSpec := pSpec) (U := U))
      let state ← runFixed prover forwardImpl encoded initial stmt wit i.castSucc
      onlineRound prover forwardImpl i state]) := by
  let : MeasurableSpace (RunState (U := U) prover i.succ) := ⊤
  simp only [runFixed_succ, fixedRound, onlineRound]
  split <;> rename_i hDir
  · rfl
  · exact evalDist_runFixed_unseen prover forwardImpl initial stmt wit i.castSucc
      ⟨i, hDir⟩ (Nat.le_refl _) (fun state y => verifierMessageRound prover ⟨i, hDir⟩ y state)

/-- Salted fixed-plan execution, keeping the complete compiler program. -/
def sampledProver (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (hashImpl : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) ProbComp)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (δ : ℕ) (stmt : StmtIn) (wit : WitIn) :
    ProbComp (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ × PermutationProgram U) := do
  let encoded ← $ᵗ (EncodedVerifierMessages (pSpec := pSpec) (U := U))
  let start ← OnlineView.initializeSalted hashImpl forwardImpl δ stmt
  let result ← runFixed prover forwardImpl encoded (pure (start.2, [])) stmt wit (Fin.last n)
  pure ((start.1, FullTranscript.messages (pSpec := pSpec) result.1.1), result.2.2)

/-- The sole causal prefix presentation has the actual Hybrid 1 plan/compiler law.
Private prover state and the complete compiler state were retained by `evalDist_runFixed_plan`;
this endpoint discards only the terminal states discarded by the actual compiler itself. -/
theorem evalDist_sampledProver
    [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (δ : ℕ) (stmt : StmtIn) (wit : WitIn) :
    (letI : MeasurableSpace
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ × PermutationProgram U) := ⊤
    𝒟[sampledProver prover ⟨fun x => publicImpl (.inl x)⟩
      ⟨fun x => publicImpl (.inr (.inl x))⟩ δ stmt wit] =
    𝒟[do
      let view ← hyb1PlannedView (pSpec := pSpec) (U := U)
        (QueryImpl.id' unifSpec) prover stmt wit
      simulateQ (QueryImpl.id' unifSpec + publicImpl)
        (dsfsPlannedViewCompiler δ stmt view)]) := by
  let : MeasurableSpace (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
    PermutationProgram U) := ⊤
  simp only [sampledProver, hyb1PlannedView, hyb1VerifierMessagePlan,
    materializeVerifierMessagePlan, bind_assoc, pure_bind]
  refine evalDist_bind_congr _ _ _ fun encoded => ?_
  let forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp :=
    ⟨fun x => publicImpl (.inr (.inl x))⟩
  let initial := OnlineView.initializeSalted ⟨fun x => publicImpl (.inl x)⟩ forwardImpl δ stmt
  let finish := fun (start : Vector U δ × CanonicalDuplexSponge U)
    (prv : pSpec.FullTranscript × prover.PrvState (Fin.last n)) => do
      let result ← OnlineView.compilePrefix forwardImpl encoded
        (pure (start.2, [])) (Fin.last n) prv.1
      pure ((start.1, FullTranscript.messages (pSpec := pSpec) prv.1), result.2)
  calc
    _ = 𝒟[do
        let start ← initial
        let prv ← simulateQ (OnlineView.fixedVerifierMessageImpl encoded)
          (prover.runToRound (Fin.last n) stmt wit)
        finish start prv] := by
      refine evalDist_bind_congr _ _ _ fun start => ?_
      rw [((evalDistEq_iff_evalDist_eq.mpr (evalDist_runFixed_plan prover forwardImpl
        encoded (pure (start.2, [])) stmt wit (Fin.last n))).bind_left _).evalDist_eq]
      simp only [bind_assoc, pure_bind, finish]
    _ = 𝒟[do
        let prv ← simulateQ (OnlineView.fixedVerifierMessageImpl encoded)
          (prover.runToRound (Fin.last n) stmt wit)
        let start ← initial
        finish start prv] := OracleComp.evalDist_bind_bind_swap _ _ finish
    _ = _ := by
      simp only [Reduction.runProverWithChallenges, dsfsPlannedViewCompiler,
        OnlineView.simulateQ_liftForwardToFull, bind_assoc]
      refine evalDist_bind_congr _ _ _ fun prv => ?_
      change 𝒟[do
        let start ← initial
        finish start prv] =
        𝒟[simulateQ (OnlineView.compilerImpl ⟨fun x => publicImpl (.inl x)⟩ forwardImpl)
          (compilePlannedView (pSpec := pSpec) δ stmt
            (FullTranscript.messages (pSpec := pSpec) prv.1, encoded))]
      rw [OnlineView.simulateQ_compilePlannedView (pSpec := pSpec) (U := U) (t := prv.1)]
      simp only [initial, OnlineView.initializeSalted, finish, bind_assoc, pure_bind]

end DuplexSpongeFS.ZeroKnowledge.VerifierMessageSampling
