/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.Defs

/-!
# Prefix semantics of the planned-view compiler

The prefix compiler consumes exactly the messages available at its stopping round. It absorbs
under the original oracle and accumulates every programming edge for installation at the end.
`VerifierMessageSampling` uses these local compiler laws to connect the actual plan-first compiler
to one causal fixed-plan execution, retaining all terminal prover and compiler state.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.OnlineView

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/-- `VCVCompatible` no longer exposes `SampleableType` by instance search; supply it locally,
matching the pattern used in `Security/Soundness.lean` and `KeyLemma/Hyb1Hyb2`. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

/-- Compiler state, including all program edges accumulated so far. -/
abbrev CompilerState (U : Type) [SpongeUnit U] [SpongeSize U] :=
  CanonicalDuplexSponge U × PermutationProgram U

/-- Remove the last entry of a nonempty partial transcript. -/
def transcriptInit {i : Fin n} (t : pSpec.Transcript i.succ) :
    pSpec.Transcript i.castSucc := fun j => t j.castSucc

/-- One compiler action, using only the newly produced transcript entry. -/
def compileRound
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (i : Fin n) (t : pSpec.Transcript i.succ) (s : CompilerState U) :
    ProbComp (CompilerState U) :=
  match h : pSpec.dir i with
  | .P_to_V => do
    let next ← simulateQ forwardImpl
      (s.1.absorb ((Codec.encode ⟨i, h⟩ (t (Fin.last i.1))).toList))
    pure (next, s.2)
  | .V_to_P => do
    let next ← programBlocks (pSpec := pSpec) (U := U) ⟨i, h⟩ s.1 (encoded ⟨i, h⟩)
    pure (next.sponge, s.2 ++ next.program)

/-- Compile only the prefix supplied in a partial transcript. -/
def compilePrefix
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (initial : ProbComp (CompilerState U)) (i : Fin (n + 1)) :
    pSpec.Transcript i → ProbComp (CompilerState U) :=
  Fin.induction (fun _ => initial)
    (fun j previous transcript => do
      let s ← previous (transcriptInit transcript)
      compileRound forwardImpl encoded j transcript s) i

/-- Canonical private randomness and separately supplied hash and permutation handlers. -/
def compilerImpl
    (hashImpl : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) ProbComp)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp) :
    QueryImpl (unifSpec + duplexSpongeForwardOracle StmtIn U) ProbComp :=
  QueryImpl.id' unifSpec + (hashImpl + forwardImpl)

omit [VCVCompatible U] [SpongeUnit U] in
/-- The explicit compiler inclusion keeps hash and forward calls in their correct slots. -/
theorem simulateQ_liftForwardToFull {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (unifSpec + duplexSpongeForwardOracle StmtIn U) A) :
    simulateQ (QueryImpl.id' unifSpec + publicImpl) (liftForwardToFull oa) =
      simulateQ (compilerImpl ⟨fun stmt => publicImpl (.inl stmt)⟩
        ⟨fun state => publicImpl (.inr (.inl state))⟩) oa := by
  simp only [liftForwardToFull, OracleComp.liftComp_def, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext
  intro q
  rcases q with q | (stmt | state)
  · change ((QueryImpl.id' unifSpec q) >>= pure) = _
    simp [compilerImpl]
  · change (publicImpl (.inl stmt) >>= pure) = _
    simp [compilerImpl]
  · change (publicImpl (.inr (.inl state)) >>= pure) = _
    simp [compilerImpl]

omit [VCVCompatible U] [SpongeUnit U] in
/-- Canonical private-coin handling leaves the compiler's probabilistic computations intact. -/
theorem simulateQ_compiler_lift_uniform {A : Type}
    (hashImpl : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) ProbComp)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (oa : ProbComp A) :
    simulateQ (compilerImpl hashImpl forwardImpl)
      (OracleComp.liftComp oa (unifSpec + duplexSpongeForwardOracle StmtIn U)) = oa := by
  simp only [OracleComp.liftComp_def, ← QueryImpl.simulateQ_compose]
  change simulateQ (QueryImpl.id' unifSpec) oa = oa
  simp

/-- Restrict a complete transcript to its first `i` entries. -/
def transcriptTake (t : pSpec.FullTranscript) (i : Fin (n + 1)) : pSpec.Transcript i :=
  fun j => t (j.castLE (by omega))

/-- One round of the original compiler is the prefix compiler action under canonical coins. -/
theorem simulateQ_compilePlannedViewRound
    (hashImpl : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) ProbComp)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (t : pSpec.FullTranscript) (i : Fin n)
    (previous : OracleComp (unifSpec + duplexSpongeForwardOracle StmtIn U) (CompilerState U)) :
    simulateQ (compilerImpl hashImpl forwardImpl)
      (compilePlannedViewRound t.messages encoded i previous) =
      (do
        let s ← simulateQ (compilerImpl hashImpl forwardImpl) previous
        compileRound forwardImpl encoded i (transcriptTake t i.succ) s) := by
  simp only [compilePlannedViewRound, simulateQ_bind, compileRound]
  congr 1
  funext s
  split <;> rename_i hDir <;> split <;> rename_i hDir'
  · simp only [simulateQ_bind, simulateQ_pure]
    congr 1
    convert QueryImpl.simulateQ_liftM_eq_of_query
      (compilerImpl hashImpl forwardImpl) forwardImpl
      (fun q => by
        change (forwardImpl q >>= pure) = _
        simp) (s.1.absorb (Codec.encode ⟨i, hDir⟩ (t.messages ⟨i, hDir⟩)).toList)
      using 1
    rfl
  · have h := hDir.symm.trans hDir'
    cases h
  · have h := hDir.symm.trans hDir'
    cases h
  · simp only [simulateQ_bind, simulateQ_pure]
    congr 1
    change simulateQ (compilerImpl hashImpl forwardImpl)
      (OracleComp.liftComp (programBlocks ⟨i, hDir⟩ s.1 (encoded ⟨i, hDir⟩)) _) = _
    simp only [OracleComp.liftComp_def, ← QueryImpl.simulateQ_compose]
    change simulateQ (QueryImpl.id' unifSpec) _ = _
    simp

/-- The prefix compiler is an exact presentation of the original compiler loop. -/
theorem compilePrefix_eq_simulateQ_loop
    (hashImpl : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) ProbComp)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (t : pSpec.FullTranscript)
    (initial : OracleComp (unifSpec + duplexSpongeForwardOracle StmtIn U) (CompilerState U))
    (i : Fin (n + 1)) :
    compilePrefix forwardImpl encoded (simulateQ (compilerImpl hashImpl forwardImpl) initial)
      i (transcriptTake t i) =
      simulateQ (compilerImpl hashImpl forwardImpl)
        (Fin.induction initial (compilePlannedViewRound t.messages encoded) i) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    simp only [compilePrefix, Fin.induction_succ]
    rw [simulateQ_compilePlannedViewRound]
    change (do
      let s ← compilePrefix forwardImpl encoded
        (simulateQ (compilerImpl hashImpl forwardImpl) initial) i.castSucc
        (transcriptTake t i.castSucc)
      compileRound forwardImpl encoded i (transcriptTake t i.succ) s) = _
    rw [ih]

/-- The original compiler, normalized to salt initialization followed by prefix compilation. -/
theorem simulateQ_compilePlannedView
    [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (hashImpl : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) ProbComp)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (t : pSpec.FullTranscript) (δ : ℕ) (stmt : StmtIn) :
    simulateQ (compilerImpl hashImpl forwardImpl)
      (compilePlannedView δ stmt (t.messages, encoded)) =
      (do
        let salt ← uniformSample (Vector U δ) (h := (SampleableType.ofFintype _))
        let start ← simulateQ hashImpl (DuplexSponge.start stmt)
        let sponge ← simulateQ forwardImpl (start.absorb salt.toList)
        let result ← compilePrefix forwardImpl encoded (pure (sponge, [])) (Fin.last n) t
        pure ((salt, t.messages), result.2)) := by
  simp only [compilePlannedView, compilePlannedViewRounds_eq, ← liftComp_eq_liftM,
    simulateQ_bind, simulateQ_pure, simulateQ_compiler_lift_uniform]
  congr 1
  funext salt
  congr 1
  funext start
  congr 1
  · rw [← QueryImpl.simulateQ_compose]
    congr 1
    apply QueryImpl.ext
    intro q
    simp [QueryImpl.compose, compilerImpl]
  · funext sponge
    have h := compilePrefix_eq_simulateQ_loop hashImpl forwardImpl encoded t
      (pure (sponge, [])) (Fin.last n)
    simp only [simulateQ_pure] at h
    have ht : transcriptTake t (Fin.last n) = t := rfl
    rw [ht] at h
    rw [h]

omit [SpongeSize U] in
/-- A simulated prover step always preserves the preceding transcript. -/
theorem processRound_transcriptInit_of_mem_support
    (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (impl : QueryImpl (unifSpec + [pSpec.Challenge]ₒ) ProbComp)
    (i : Fin n) (t : pSpec.Transcript i.castSucc) (state : prover.PrvState i.castSucc)
    {result : pSpec.Transcript i.succ × prover.PrvState i.succ}
    (h : result ∈ support (simulateQ impl (prover.processRound i (pure (t, state))))) :
    transcriptInit result.1 = t := by
  simp only [Prover.processRound, pure_bind] at h
  split at h
  · simp only [simulateQ_bind, simulateQ_pure, support_bind, Set.mem_iUnion,
      support_pure, Set.mem_singleton_iff] at h
    obtain ⟨verifierMessage, _, f, _, rfl⟩ := h
    funext j
    simp [transcriptInit, Transcript.concat]
  · simp only [simulateQ_bind, simulateQ_pure, support_bind, Set.mem_iUnion,
      support_pure, Set.mem_singleton_iff] at h
    obtain ⟨message, _, rfl⟩ := h
    funext j
    simp [transcriptInit, Transcript.concat]

omit [SpongeSize U] in
/-- Factoring the previous prover computation out of one round. -/
theorem processRound_bind
    (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (i : Fin n)
    (previous : OracleComp (unifSpec + [pSpec.Challenge]ₒ)
      (pSpec.Transcript i.castSucc × prover.PrvState i.castSucc)) :
    prover.processRound i previous =
      previous >>= fun state => prover.processRound i (pure state) := rfl

/-- Uniform salt followed by the actual hash initialization and salt absorption. -/
def initializeSalted
    (hashImpl : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) ProbComp)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (δ : ℕ) (stmt : StmtIn) : ProbComp (Vector U δ × CanonicalDuplexSponge U) := do
  let salt ← uniformSample (Vector U δ) (h := (SampleableType.ofFintype _))
  let start ← simulateQ hashImpl (DuplexSponge.start stmt)
  let sponge ← simulateQ forwardImpl (start.absorb salt.toList)
  pure (salt, sponge)

/-- The honest prover's fixed verifier message-table handler for one exact encoded plan. -/
def fixedVerifierMessageImpl
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U)) :
    QueryImpl (unifSpec + [pSpec.Challenge]ₒ) ProbComp :=
  let verifierMessageImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp :=
    ⟨fun q => pure (decodeVerifierMessages (pSpec := pSpec) (U := U) encoded q.1)⟩
  QueryImpl.id' unifSpec + verifierMessageImpl

end DuplexSpongeFS.ZeroKnowledge.OnlineView
