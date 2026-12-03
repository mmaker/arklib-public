/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Security.PrivateCoins
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.ReferenceExecution
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.OnlineView

/-!
# A common executable interface for the first hybrid transition

Absorptions call the original public permutation. Squeezes call a separately tagged
forward oracle. Identifying these handlers recovers the full prover execution; its message
distribution agrees with the canonical NARG prover. Answering tagged calls with independent uniform
states implements Hybrid 1 under the required round-alignment condition. The tags do not change
the sponge algorithm or the prover messages.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.TaggedExecution

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/-- Private coins, the original public oracle, and separately tagged squeezing calls. -/
abbrev spec (StmtIn U : Type) [SpongeUnit U] [SpongeSize U] :=
  unifSpec + (duplexSpongeOracle StmtIn U +
    forwardPermutationOracle (CanonicalSpongeState U))

/-- Explicit injection of private coins. -/
def coins {A : Type} (oa : ProbComp A) : OracleComp (spec StmtIn U) A :=
  simulateQ ⟨fun q => query (spec := spec StmtIn U) (.inl q)⟩ oa

/-- Explicit injection of the initial hash query. -/
def hash {A : Type} (oa : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) A) :
    OracleComp (spec StmtIn U) A :=
  simulateQ ⟨fun q => query (spec := spec StmtIn U) (.inr (.inl (.inl q)))⟩ oa

/-- Original forward queries, used only by absorption inside the honest argument prover. -/
def normal {A : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    OracleComp (spec StmtIn U) A :=
  simulateQ ⟨fun q => query (spec := spec StmtIn U) (.inr (.inl (.inr (.inl q))))⟩ oa

/-- Separately tagged forward queries, used by squeezing. -/
def special {A : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    OracleComp (spec StmtIn U) A :=
  simulateQ ⟨fun q => query (spec := spec StmtIn U) (.inr (.inr q))⟩ oa

/-- In the real execution both permutation tags use the original forward oracle. -/
def realImpl (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp) :
    QueryImpl (spec StmtIn U) ProbComp :=
  QueryImpl.id' unifSpec + (publicImpl +
    (⟨fun x => publicImpl (.inr (.inl x))⟩ :
      QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp))

omit [VCVCompatible U] in
/-- Canonical coins are unchanged by the real interpretation. -/
theorem simulateQ_real_coins {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : ProbComp A) : simulateQ (realImpl publicImpl) (coins oa) = oa := by
  simp only [coins, ← QueryImpl.simulateQ_compose]
  have h : (realImpl publicImpl).compose
      ⟨fun q => query (spec := spec StmtIn U) (.inl q)⟩ =
      QueryImpl.id' unifSpec := by
    apply QueryImpl.ext
    intro q
    simp [QueryImpl.compose, realImpl]
  rw [h]
  simp

omit [VCVCompatible U] in
/-- Hash calls retain their original handler. -/
theorem simulateQ_real_hash {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) A) :
    simulateQ (realImpl publicImpl) (hash oa) =
      simulateQ ⟨fun x => publicImpl (.inl x)⟩ oa := by
  simp only [hash, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext
  intro q
  simp [QueryImpl.compose, realImpl]

omit [VCVCompatible U] in
/-- Absorption calls retain their original forward handler. -/
theorem simulateQ_real_normal {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    simulateQ (realImpl publicImpl) (normal oa) =
      simulateQ ⟨fun x => publicImpl (.inr (.inl x))⟩ oa := by
  simp only [normal, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext
  intro q
  simp [QueryImpl.compose, realImpl]

omit [VCVCompatible U] in
/-- In the real execution the tagged squeezing calls use that same forward handler. -/
theorem simulateQ_real_special {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    simulateQ (realImpl publicImpl) (special oa) =
      simulateQ ⟨fun x => publicImpl (.inr (.inl x))⟩ oa := by
  simp only [special, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext
  intro q
  simp [QueryImpl.compose, realImpl]

/-- Honest prover state, with exactly the messages accumulated by the existing DSFS runner. -/
abbrev RunState (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (i : Fin (n + 1)) :=
  pSpec.MessagesUpTo i × CanonicalDuplexSponge U × prover.PrvState i

/-- One honest round. Only the oracle tag distinguishes absorption from squeezing. -/
def round (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (i : Fin n) (state : RunState (U := U) prover i.castSucc) :
    OracleComp (spec StmtIn U) (RunState (U := U) prover i.succ) :=
  match h : pSpec.dir i with
  | .P_to_V => do
    let msg ← coins (prover.sendMessage ⟨i, h⟩ state.2.2)
    let sponge ← normal (state.2.1.absorb (Codec.encode ⟨i, h⟩ msg.1).toList)
    pure (state.1.concat h msg.1, sponge, msg.2)
  | .V_to_P => do
    let receive ← coins (prover.receiveChallenge ⟨i, h⟩ state.2.2)
    let output ← special (state.2.1.squeeze (verifierMessageSize (pSpec := pSpec) ⟨i, h⟩))
    pure (state.1.extend h, output.2, receive (Codec.decode ⟨i, h⟩ output.1))

/-- Run a prefix from a supplied initial sponge. -/
def run (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (initial : OracleComp (spec StmtIn U) (CanonicalDuplexSponge U))
    (state : prover.PrvState 0) (i : Fin (n + 1)) :
    OracleComp (spec StmtIn U) (RunState (U := U) prover i) :=
  Fin.induction
    (do let sponge ← initial; pure (default, sponge, state))
    (fun j previous => previous >>= round prover j) i

/-- The actual salted initialization, with all its original permutation queries retained. -/
def initializeSalt {δ : ℕ} (stmt : StmtIn) (salt : Vector U δ) :
    OracleComp (spec StmtIn U) (CanonicalDuplexSponge U) := do
  let sponge ← hash (DuplexSponge.start stmt)
  normal (sponge.absorb salt.toList)

/-- Salted NARG string generation through the common tagged interface. -/
def prover (δ : ℕ) (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    OracleComp (spec StmtIn U) (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) := do
  let salt ← coins (uniformSample (Vector U δ) (h := (SampleableType.ofFintype _)))
  let ⟨messages, _sponge, _lastPrvState⟩ ←
    run P (initializeSalt stmt salt) (P.input (stmt, wit)) (Fin.last n)
  pure (salt, messages)

/-- Pin the original DSFS forward lift to the forward, not inverse, public slot. -/
@[reducible]
def forwardLift : MonadLiftT
    (OracleQuery (forwardPermutationOracle (CanonicalSpongeState U)))
    (OracleQuery (unifSpec + duplexSpongeOracle StmtIn U)) where
  monadLift q := ⟨.inr (.inr (.inl q.input)), q.cont⟩

omit [VCVCompatible U] [SpongeUnit U] in
/-- Interpretation of the explicitly pinned original forward lift. -/
theorem simulateQ_base_forward {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    simulateQ (QueryImpl.id' unifSpec + publicImpl)
      (liftComp oa (unifSpec + duplexSpongeOracle StmtIn U) (h := forwardLift)) =
      simulateQ ⟨fun x => publicImpl (.inr (.inl x))⟩ oa := by
  simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext
  intro q
  change (publicImpl (.inr (.inl q)) >>= pure) = _
  simp

omit [VCVCompatible U] [SpongeUnit U] in
/-- The original prover's private coin inclusion is the identity under canonical coins. -/
theorem simulateQ_base_coins {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : ProbComp A) :
    simulateQ (QueryImpl.id' unifSpec + publicImpl)
      (liftM oa : OracleComp (unifSpec + duplexSpongeOracle StmtIn U) A) = oa := by
  simpa only [simulateQ_id'] using
    QueryImpl.simulateQ_add_liftM_left (QueryImpl.id' unifSpec) publicImpl oa

omit [VCVCompatible U] in
/-- Each tagged real round is exactly the existing executable DSFS prover round. -/
theorem simulateQ_real_round [∀ i, VCVCompatible (pSpec.Challenge i)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (i : Fin n) (state : RunState (U := U) P i.castSucc) :
    simulateQ (realImpl publicImpl) (round P i state) =
      simulateQ (QueryImpl.id' unifSpec + publicImpl)
        (do
      let ⟨messages, sponge, state⟩ ← pure state
      match hDir : pSpec.dir i with
      | .V_to_P => do
        let idx : pSpec.ChallengeIdx := ⟨i, hDir⟩
        let inst : Deserialize (pSpec.Challenge idx) (Vector U (verifierMessageSize idx)) :=
          Codec.instDeserializeChallenge idx
        let f ← P.receiveChallenge idx state
        let (verifierMessage, newSponge) ←
          OracleComp.liftComp (DuplexSponge.squeeze sponge (verifierMessageSize idx))
            (unifSpec + duplexSpongeOracle StmtIn U) (h := dsfsForwardPermutationLift)
        -- Deserialize the verifier message
        let decodedVerifierMessage : pSpec.Challenge idx := inst.deserialize verifierMessage
        return ⟨messages.extend hDir, newSponge, f decodedVerifierMessage⟩
      | .P_to_V => do
        let idx : pSpec.MessageIdx := ⟨i, hDir⟩
        let inst : Serialize (pSpec.Message idx) (Vector U (proverMessageSize idx)) :=
          Codec.instSerializeMessage idx
        let ⟨msg, newState⟩ ← P.sendMessage idx state
        let serializedMessage : Vector U (proverMessageSize idx) := inst.serialize msg
        let newSponge ← OracleComp.liftComp (DuplexSponge.absorb sponge serializedMessage.toList)
          (unifSpec + duplexSpongeOracle StmtIn U) (h := dsfsForwardPermutationLift)
        return ⟨messages.concat hDir msg, newSponge, newState⟩) := by
  simp only [round, pure_bind]
  split <;> rename_i hDir <;> split <;> rename_i hDir'
  · cases hDir.symm.trans hDir'
  · simp only [simulateQ_bind, simulateQ_real_coins, simulateQ_real_normal,
      simulateQ_base_forward, simulateQ_pure]
    congr 1
    symm
    exact simulateQ_base_coins publicImpl (P.sendMessage ⟨i, hDir⟩ state.2.2)
  · simp only [simulateQ_bind, simulateQ_real_coins, simulateQ_real_special,
      simulateQ_base_forward, simulateQ_pure]
    congr 1
    symm
    exact simulateQ_base_coins publicImpl (P.receiveChallenge ⟨i, hDir⟩ state.2.2)
  · cases hDir.symm.trans hDir'

omit [VCVCompatible U] in
/-- The real interpretation recovers each reconstructed prefix of the full reference runner. -/
theorem simulateQ_real_run [∀ i, VCVCompatible (pSpec.Challenge i)]
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicAnswer : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    {δ : ℕ} (salt : Vector U δ) (stmt : StmtIn) (state : P.PrvState 0)
    (i : Fin (n + 1)) :
    simulateQ (realImpl ⟨fun q => pure (publicAnswer q)⟩)
      (run P (initializeSalt stmt salt) state i) =
      simulateQ (QueryImpl.id' unifSpec +
        (⟨fun q => pure (publicAnswer q)⟩ : QueryImpl _ ProbComp))
        (ScheduledExecution.reconstructedRun P salt i stmt state) := by
  induction i using Fin.induction with
  | zero =>
    simp only [run, Fin.induction_zero, ScheduledExecution.reconstructedRun_zero, initializeSalt,
      simulateQ_bind, simulateQ_real_hash, simulateQ_real_normal,
      simulateQ_base_forward, simulateQ_pure, bind_assoc]
    congr 1
  | succ i ih =>
    have hi : ScheduledExecution.interp (QueryImpl.id' unifSpec) publicAnswer =
        QueryImpl.id' unifSpec +
          (⟨fun q => pure (publicAnswer q)⟩ : QueryImpl _ ProbComp) := by
      apply QueryImpl.ext
      intro q
      cases q <;> rfl
    rw [← hi, ScheduledExecution.reconstructedRun_succ, hi]
    simp only [run, Fin.induction_succ]
    simp only [simulateQ_bind]
    simp only [run] at ih
    rw [ih]
    apply bind_congr
    intro previous
    exact simulateQ_real_round P ⟨fun q => pure (publicAnswer q)⟩ i previous

/-- The tagged real prover and full reference prover have the same message distribution.

The proof-only reconstruction restores just the unobserved final sponge state. Discarding that
state preserves the message law under fixed public functions and private uniform coins. This
is not an equality of oracle traces. -/
theorem evalDist_simulateQ_real_prover_eq_reference [VCVCompatible StmtIn]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    (δ : ℕ) (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicAnswer : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (stmt : StmtIn) (wit : WitIn) :
    (letI : MeasurableSpace (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) := ⊤
    𝒟[simulateQ (realImpl ⟨fun q => pure (publicAnswer q)⟩) (prover δ P stmt wit)] =
      𝒟[simulateQ (QueryImpl.id' unifSpec +
        (⟨fun q => pure (publicAnswer q)⟩ : QueryImpl _ ProbComp))
        (referenceZKProver (pSpec := pSpec) (U := U) δ P stmt wit)]) := by
  let : MeasurableSpace (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) := ⊤
  simp only [prover, referenceZKProver,
    simulateQ_bind, simulateQ_real_coins,
    simulateQ_real_run, simulateQ_pure, simulateQ_base_coins]
  apply evalDist_bind_congr
  intro salt
  simp only [ScheduledExecution.reconstructedRun]
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  apply evalDist_bind_congr
  intro runResult
  exact OracleComp.evalDist_bind_const _ _

end DuplexSpongeFS.ZeroKnowledge.TaggedExecution

/-!
## Message preservation by actual tagged rounds

Restricting a partial message tuple recovers every earlier message. A supported actual round
retains exactly its incoming message tuple under this restriction, even when the oracle changes
its complete state arbitrarily. No freshness or round-alternation assumption is needed.
-/

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.TaggedPrefix

variable {n : ℕ} {pSpec : ProtocolSpec n}

/-- Restrict a message tuple along an arbitrary comparison of round cutoffs. -/
def restrictProverMessages {j i : Fin (n + 1)} (hji : j ≤ i)
    (messages : pSpec.MessagesUpTo i) : pSpec.MessagesUpTo j :=
  fun k => messages ⟨k.1.castLE (by exact hji), k.2⟩

/-- Restricting at the same cutoff changes nothing. -/
@[simp] theorem restrictProverMessages_refl {i : Fin (n + 1)} (messages : pSpec.MessagesUpTo i) :
    restrictProverMessages (le_refl i) messages = messages := rfl

/-- A newly appended prover message does not alter any earlier messages. -/
theorem restrictProverMessages_concat (i : Fin n) (h : pSpec.dir i = .P_to_V)
    (messages : pSpec.MessagesUpTo i.castSucc) (message : pSpec.Message ⟨i, h⟩) :
    restrictProverMessages (show i.castSucc ≤ i.succ from Nat.le_succ i.val)
        (messages.concat h message) =
      messages := by
  funext ⟨j, hj⟩
  change (messages.concat h message) ⟨j.castSucc, hj⟩ = messages ⟨j, hj⟩
  exact MessagesUpTo.concat_apply_castSucc messages h message j hj

/-- A verifier message round preserves the entire existing prover-message tuple. -/
theorem restrictProverMessages_extend (i : Fin n) (h : pSpec.dir i = .V_to_P)
    (messages : pSpec.MessagesUpTo i.castSucc) :
    restrictProverMessages (show i.castSucc ≤ i.succ from Nat.le_succ i.val)
        (messages.extend h) = messages := by
  funext ⟨j, hj⟩
  change (messages.extend h) ⟨j.castSucc, hj⟩ = messages ⟨j, hj⟩
  exact MessagesUpTo.extend_apply_castSucc messages h j hj

variable {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

section Support

variable {S : Type} {m : Type → Type} [Monad m] [LawfulMonad m] [MonadAttach m]
  [ExactMonadAttach m]

/-- Every actual round preserves earlier messages, for arbitrary stateful oracle answers in any
monad with exact support (for example `ProbComp` or `OptionT ProbComp`). -/
theorem round_proverMessages_of_support
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (impl : QueryImpl (TaggedExecution.spec StmtIn U) (StateT S m))
    (i : Fin n) (state : TaggedExecution.RunState (U := U) P i.castSucc) (s : S)
    (z : TaggedExecution.RunState (U := U) P i.succ × S)
    (hz : z ∈ support ((simulateQ impl (TaggedExecution.round P i state)).run s)) :
    restrictProverMessages (Fin.castSucc_le_succ i) z.1.1 = state.1 := by
  unfold TaggedExecution.round at hz
  split at hz
  all_goals
    rename_i hdir
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨message, _, final, _, hresult⟩ := hz
    cases hresult
  · exact restrictProverMessages_concat i hdir _ _
  · exact restrictProverMessages_extend i hdir _

end Support

end DuplexSpongeFS.ZeroKnowledge.TaggedPrefix
