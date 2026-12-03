/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.OracleComp.SimSemantics.StateT.Measure

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedExecution
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.MessageSampling
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.ProgrammedSqueeze
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.QueryBounds
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Nondegeneracy

/-!
# The tagged IID source and the exact planned compiler

Only tagged squeeze calls receive IID full-state replies. Normal public calls retain their
supplied implementation. The comparison records all special forward edges and retains the
prover messages, prover state and sponge at every prefix. Its comparison uses one causal fixed-plan
prefix whose verifier-message transcript is projected away only after retaining the complete
compiler state.

The structural alignment hypothesis is the paper's nondegenerate-rounds assumption: it excludes
adjacent verifier message rounds and requires every prover message to be non-empty. Both are needed.
Initialization arms the squeeze cursor, and absorbing a non-empty word re-arms it; an *empty*
absorb is a complete no-op under the overwrite-mode duplex and does not, so a zero-length
prover message would silently merge two rounds' sponge segments. The salt may still have length
zero, since the absorb that follows initialization starts from an already-armed cursor.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.TaggedHybrid

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/- `Prelude` deliberately keeps the `VCVCompatible → FinEnum → SampleableType` chain out of
instance search, since both classes carry computational data. Install the canonical samplers
locally, reusing the explicit upstream definitions so the terms elaborated here are the ones
`programBlocks` and `hyb1VerifierMessagePlan` already bake in. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

/- `EncodedVerifierMessage i` is `Vector U (verifierMessageSize i)` but does not unfold during
instance search, so name the element-wise vector sampler explicitly. It must be *this* term, not
`(SampleableType.ofFintype _)` at the vector type: `ProgrammedSqueeze`'s squeeze lemmas are
stated against the element-wise sampler, and the two are equal in law but not definitionally. -/
@[reducible] local instance sampleableEncodedVerifierMessageInst (i : pSpec.ChallengeIdx) :
    SampleableType (EncodedVerifierMessage (pSpec := pSpec) (U := U) i) :=
  inferInstanceAs (SampleableType (Vector U (verifierMessageSize i)))

/-- Canonical coins and the original public implementation, with IID special-forward replies. -/
def iidImpl (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp) :
    QueryImpl (TaggedExecution.spec StmtIn U) ProbComp :=
  QueryImpl.id' unifSpec + (publicImpl + ProgrammedSqueeze.iidForward)

/-- Record exactly the chronological special-forward edges; ordinary calls emit no edges. -/
def specialTrace : (q : (TaggedExecution.spec StmtIn U).Domain) →
    (TaggedExecution.spec StmtIn U).Range q → PermutationProgram U
  | .inl _, _ => []
  | .inr (.inl _), _ => []
  | .inr (.inr state), reply => [(state, reply)]

/-- Run the actual tagged source and retain its complete special-forward program. -/
def record {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A) : ProbComp (A × PermutationProgram U) :=
  (simulateQ ((iidImpl publicImpl).withTraceAppend specialTrace) oa).run

/-- A pure tagged computation emits no edges. -/
@[simp] theorem record_pure {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp) (a : A) :
    record publicImpl (pure a) = pure (a, []) := by simp [record]

/-- Sequential tagged computations concatenate their complete edge lists. -/
theorem record_bind {A B : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A)
    (next : A → OracleComp (TaggedExecution.spec StmtIn U) B) :
    record publicImpl (oa >>= next) = (do
      let first ← record publicImpl oa
      let second ← record publicImpl (next first.1)
      pure (second.1, first.2 ++ second.2)) := by
  simp [record, simulateQ_bind]

/-- An interpretation that emits no special edges lifts its complete answer law with an
empty log, for every adaptive source computation. -/
theorem record_untraced {ι A : Type} {src : OracleSpec ι}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (embed : QueryImpl src (OracleComp (TaggedExecution.spec StmtIn U)))
    (impl : QueryImpl src ProbComp)
    (h : ∀ q, record publicImpl (embed q) = (fun a => (a, [])) <$> impl q)
    (oa : OracleComp src A) :
    record publicImpl (simulateQ embed oa) =
      (fun a => (a, [])) <$> simulateQ impl oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, record_bind, h, map_eq_bind_pure_comp,
      Function.comp_def, bind_assoc, pure_bind, ih, List.nil_append]

/-- Private coins are unchanged and produce no special-forward edges. -/
theorem record_coins {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp) (oa : ProbComp A) :
    record publicImpl (TaggedExecution.coins oa) = (fun a => (a, [])) <$> oa := by
  unfold TaggedExecution.coins
  have h := record_untraced publicImpl
    ⟨fun q => query (spec := TaggedExecution.spec StmtIn U) (.inl q)⟩
    (QueryImpl.id' unifSpec) (fun q => by
      simp [record, iidImpl, specialTrace, QueryImpl.withTraceAppend]) oa
  simpa using h

/-- Public hash calls use their original handler and produce no special-forward edges. -/
theorem record_hash {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) A) :
    record publicImpl (TaggedExecution.hash oa) =
      (fun a => (a, [])) <$> simulateQ ⟨fun x => publicImpl (.inl x)⟩ oa := by
  unfold TaggedExecution.hash
  apply record_untraced
  intro q
  simp [record, iidImpl, specialTrace, QueryImpl.withTraceAppend]

/-- Normal forward calls retain their original handler and emit no special-forward edges. -/
theorem record_normal {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    record publicImpl (TaggedExecution.normal oa) =
      (fun a => (a, [])) <$> simulateQ ⟨fun x => publicImpl (.inr (.inl x))⟩ oa := by
  unfold TaggedExecution.normal
  apply record_untraced
  intro q
  simp [record, iidImpl, specialTrace, QueryImpl.withTraceAppend]

/-- The special tag is precisely the IID recorded forward handler from `ProgrammedSqueeze`. -/
theorem record_special {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    record publicImpl (TaggedExecution.special oa) = ProgrammedSqueeze.runRecorded oa := by
  simp only [record, TaggedExecution.special, ← QueryImpl.simulateQ_compose,
    ProgrammedSqueeze.runRecorded]
  congr 2
  apply QueryImpl.ext
  intro q
  simp [QueryImpl.compose, iidImpl, specialTrace, ProgrammedSqueeze.iidForward,
    QueryImpl.withTraceAppend]

/-- Forget only the compiler's extra verifier message transcript, retaining all actual tagged state.
-/
def projectState (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (i : Fin (n + 1))
    (state : VerifierMessageSampling.RunState (U := U) P i) :
    TaggedExecution.RunState (U := U) P i × PermutationProgram U :=
  ((state.1.1.toMessagesUpTo, state.2.1, state.1.2), state.2.2)

omit [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U] in
/-- Message projection commutes with appending a prover message. -/
theorem messages_concat_message (i : Fin n) (h : pSpec.dir i = .P_to_V)
    (t : pSpec.Transcript i.castSucc) (msg : pSpec.Message ⟨i, h⟩) :
    (t.concat msg).toMessagesUpTo = t.toMessagesUpTo.concat h msg := by
  funext ⟨pos, hpos⟩
  revert hpos
  refine Fin.lastCases ?_ (fun k => ?_) pos
  · intro hpos
    simp only [Fin.val_succ, take_dir, Transcript.toMessagesUpTo, Transcript.concat,
      take_Type, Transcript.concat_last]
    exact (MessagesUpTo.concat_apply_last t.toMessagesUpTo h msg hpos).symm
  · intro hpos
    simp only [Fin.val_succ, take_dir, Transcript.toMessagesUpTo, Transcript.concat,
      take_Type, Transcript.concat_castSucc]
    exact (MessagesUpTo.concat_apply_castSucc t.toMessagesUpTo h msg k hpos).symm

omit [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U] in
/-- Appending a verifier message extends the message cutoff without adding a prover message. -/
theorem messages_concat_verifierMessage (i : Fin n) (h : pSpec.dir i = .V_to_P)
    (t : pSpec.Transcript i.castSucc) (verifierMessage : pSpec.Challenge ⟨i, h⟩) :
    (t.concat verifierMessage).toMessagesUpTo = t.toMessagesUpTo.extend h := by
  funext ⟨pos, hpos⟩
  revert hpos
  refine Fin.lastCases ?_ (fun k => ?_) pos
  · intro hpos
    have hdir : pSpec.dir i = .P_to_V := hpos
    cases h.symm.trans hdir
  · intro hpos
    simp only [Fin.val_succ, take_dir, Transcript.toMessagesUpTo, Transcript.concat,
      take_Type, Transcript.concat_castSucc]
    exact (MessagesUpTo.extend_apply_castSucc t.toMessagesUpTo h k hpos).symm

/-- Append an already accumulated program to the output of a recorded tagged computation. -/
def withHistory {A : Type} (history : PermutationProgram U)
    (oa : ProbComp (A × PermutationProgram U)) : ProbComp (A × PermutationProgram U) :=
  (fun result => (result.1, history ++ result.2)) <$> oa

/-- A single aligned tagged round has the same complete joint state as the online compiler. -/
theorem evalDist_record_round (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (i : Fin n) (state : VerifierMessageSampling.RunState (U := U) P i.castSucc)
    (halign : ∀ h : pSpec.dir i = .V_to_P,
      state.2.1.squeezePos = Fin.last (SpongeSize.R U) ∨ verifierMessageSize ⟨i, h⟩ = 0) :
    (letI : MeasurableSpace (TaggedExecution.RunState (U := U) P i.succ × PermutationProgram U) :=
      ⊤
    𝒟[withHistory state.2.2 (record publicImpl
      (TaggedExecution.round P i (projectState P i.castSucc state).1))] =
    𝒟[projectState P i.succ <$> VerifierMessageSampling.onlineRound P
      ⟨fun x => publicImpl (.inr (.inl x))⟩ i state]) := by
  let : MeasurableSpace (TaggedExecution.RunState (U := U) P i.succ × PermutationProgram U) := ⊤
  simp only [TaggedExecution.round, VerifierMessageSampling.onlineRound, projectState]
  split <;> rename_i hdir <;> split <;> rename_i hdir'
  · simp [VerifierMessageSampling.proverMessageRound, record_bind, record_coins, record_normal,
      withHistory, projectState, map_eq_bind_pure_comp, messages_concat_message i hdir]
  · cases hdir.symm.trans hdir'
  · cases hdir.symm.trans hdir'
  · -- The two `split`s introduce separate proofs of the same direction equation, one on each
    -- side of the goal. They are equal by proof irrelevance; identify them so that the
    -- rewrite below matches syntactically.
    obtain rfl : hdir = hdir' := rfl
    simp only [VerifierMessageSampling.verifierMessageRound, record_bind, record_coins,
      record_special, record_pure, withHistory, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind, List.nil_append, List.append_nil]
    have hswap : 𝒟[do
        let encoded ← $ᵗ (EncodedVerifierMessage (pSpec := pSpec) (U := U) ⟨i, hdir⟩)
        let receive ← P.receiveChallenge ⟨i, hdir⟩ state.1.2
        let output ← programBlocks ⟨i, hdir⟩ state.2.1 encoded
        pure (projectState P i.succ
          ((state.1.1.concat (Codec.decode ⟨i, hdir⟩ encoded),
            receive (Codec.decode ⟨i, hdir⟩ encoded)),
            (output.sponge, state.2.2 ++ output.program)))] =
      𝒟[do
        let receive ← P.receiveChallenge ⟨i, hdir⟩ state.1.2
        let encoded ← $ᵗ (EncodedVerifierMessage (pSpec := pSpec) (U := U) ⟨i, hdir⟩)
        let output ← programBlocks ⟨i, hdir⟩ state.2.1 encoded
        pure (projectState P i.succ
          ((state.1.1.concat (Codec.decode ⟨i, hdir⟩ encoded),
            receive (Codec.decode ⟨i, hdir⟩ encoded)),
            (output.sponge, state.2.2 ++ output.program)))] :=
      OracleComp.evalDist_bind_bind_swap _ _ _
    rw [hswap]
    refine evalDist_bind_congr _ _ _ fun receive => ?_
    have h := ProgrammedSqueeze.evalDist_uniform_programBlocks_bind ⟨i, hdir⟩ state.2.1
      (halign hdir) (fun encoded compiled => pure
        ((state.1.1.toMessagesUpTo.extend hdir, compiled.sponge,
          receive (Codec.decode ⟨i, hdir⟩ encoded)), state.2.2 ++ compiled.program))
    simpa only [ProgrammedSqueeze.recordedSqueeze, bind_assoc, pure_bind, projectState,
      messages_concat_verifierMessage] using h.symm

/-- The sponge is ready whenever the next round is a verifier message round. -/
def AlignedAt (i : Fin (n + 1)) (sponge : CanonicalDuplexSponge U) : Prop :=
  ∀ j : pSpec.ChallengeIdx, j.val.val = i.val → sponge.squeezePos = Fin.last (SpongeSize.R U)

omit [VCVCompatible U] in
/-- Absorbing a non-empty word arms the cursor under every concrete public implementation.

Non-emptiness is essential: an empty absorb is a complete no-op under the overwrite-mode duplex.
Nondegenerate protocols supply it, since every prover message is non-empty. -/
theorem simulated_absorb_aligned
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (sponge : CanonicalDuplexSponge U) (units : List U) (hne : units ≠ [])
    {result : CanonicalDuplexSponge U}
    (h : result ∈ support (simulateQ forwardImpl (sponge.absorb units))) :
    result.squeezePos = Fin.last (SpongeSize.R U) :=
  DuplexSponge.absorb_squeezePos_eq_of_mem_support sponge units hne
    (support_simulateQ_subset forwardImpl _ h)

omit [VCVCompatible U] in
/-- Absorption of an arbitrary word preserves an already-armed cursor. Used for the salt, whose
length may legitimately be zero, starting from the armed state produced by initialization. -/
theorem simulated_absorb_aligned_of_armed
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (sponge : CanonicalDuplexSponge U) (units : List U)
    (harmed : sponge.squeezePos = Fin.last (SpongeSize.R U))
    {result : CanonicalDuplexSponge U}
    (h : result ∈ support (simulateQ forwardImpl (sponge.absorb units))) :
    result.squeezePos = Fin.last (SpongeSize.R U) :=
  DuplexSponge.absorb_squeezePos_eq_of_mem_support_of_armed sponge units harmed
    (support_simulateQ_subset forwardImpl _ h)

/-- Structural separation establishes alignment at every reachable fixed-plan prefix.
This is proved from executable absorption, rather than assumed as a per-round sampling premise. -/
theorem runFixed_aligned (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (initial : ProbComp (OnlineView.CompilerState U)) (stmt : StmtIn) (wit : WitIn)
    (hnd : NondegenerateRounds pSpec)
    (hinitial : ∀ s ∈ support initial, s.1.squeezePos = Fin.last (SpongeSize.R U))
    (i : Fin (n + 1)) {result : VerifierMessageSampling.RunState (U := U) P i}
    (h : result ∈ support
      (VerifierMessageSampling.runFixed P forwardImpl encoded initial stmt wit i)) :
    AlignedAt (pSpec := pSpec) i result.2.1 := by
  induction i using Fin.induction with
  | zero =>
    simp only [VerifierMessageSampling.runFixed, Fin.induction_zero, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    intro j hj
    exact hinitial s hs
  | succ i ih =>
    simp only [VerifierMessageSampling.runFixed_succ, mem_support_bind_iff] at h
    obtain ⟨previous, _, hnext⟩ := h
    intro j hj
    have hdir : pSpec.dir i = .P_to_V := by
      simpa using hnd.dir_pred_eq_P_to_V j.2 (by simpa using hj) i.isLt
    simp only [VerifierMessageSampling.fixedRound] at hnext
    split at hnext <;> rename_i hdir'
    · simp only [VerifierMessageSampling.proverMessageRound, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hnext
      obtain ⟨msg, _, sponge, hs, rfl⟩ := hnext
      refine simulated_absorb_aligned forwardImpl previous.2.1 _ ?_ hs
      simpa using hnd.proverMessageSize_ne_zero ⟨i, hdir'⟩
    · cases hdir.symm.trans hdir'

/-- Exact joint prefix law from the actual tagged source to one sampled fixed plan.
The transcript, prover state, sponge, and complete chronological program are retained together.
Future coordinates are fresh by the proved coordinate-update law, even under arbitrary adaptive
prover private coins. The initial source may itself contribute a recorded program. -/
theorem evalDist_record_run (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (initial : OracleComp (TaggedExecution.spec StmtIn U) (CanonicalDuplexSponge U))
    (stmt : StmtIn) (wit : WitIn) (hnd : NondegenerateRounds pSpec)
    (hinitial : ∀ s ∈ support (record publicImpl initial),
      s.1.squeezePos = Fin.last (SpongeSize.R U))
    (i : Fin (n + 1)) :
    (letI : MeasurableSpace (TaggedExecution.RunState (U := U) P i × PermutationProgram U) := ⊤
    𝒟[record publicImpl (TaggedExecution.run P initial (P.input (stmt, wit)) i)] =
    𝒟[do
      let encoded ← uniformSample (EncodedVerifierMessages (pSpec := pSpec) (U := U))
        (h := sampleableEncodedVerifierMessages)
      projectState P i <$> VerifierMessageSampling.runFixed P
        ⟨fun x => publicImpl (.inr (.inl x))⟩ encoded (record publicImpl initial) stmt wit i]) := by
  induction i using Fin.induction with
  | zero =>
    let : MeasurableSpace (TaggedExecution.RunState (U := U) P 0 × PermutationProgram U) := ⊤
    have hempty : (default : pSpec.Transcript 0).toMessagesUpTo = default := Subsingleton.elim _ _
    simp [TaggedExecution.run, VerifierMessageSampling.runFixed, record_bind, projectState,
      map_eq_bind_pure_comp, hempty]
  | succ i ih =>
    let : MeasurableSpace (TaggedExecution.RunState (U := U) P i.succ × PermutationProgram U) := ⊤
    let finish := fun result : TaggedExecution.RunState (U := U) P i.castSucc ×
        PermutationProgram U =>
      withHistory result.2 (record publicImpl (TaggedExecution.round P i result.1))
    have hl : record publicImpl (TaggedExecution.run P initial (P.input (stmt, wit)) i.succ) =
        (record publicImpl (TaggedExecution.run P initial (P.input (stmt, wit)) i.castSucc)
          >>= finish) := by
      simp [TaggedExecution.run, record_bind, finish, withHistory, map_eq_bind_pure_comp]
    rw [hl, ((evalDistEq_iff_evalDist_eq.mpr ih).bind_left _).evalDist_eq]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    have hr := ((evalDistEq_iff_evalDist_eq.mpr
      (VerifierMessageSampling.evalDist_sampled_runFixed_succ P
        ⟨fun x => publicImpl (.inr (.inl x))⟩ (record publicImpl initial) stmt wit i)).bind_left
      (fun result => (pure (projectState P i.succ result) : ProbComp _))).evalDist_eq
    simp only [bind_assoc] at hr
    refine Eq.trans ?_ hr.symm
    refine evalDist_bind_congr _ _ _ fun encoded => ?_
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun state hs => ?_
    have halign := runFixed_aligned P ⟨fun x => publicImpl (.inr (.inl x))⟩ encoded
      (record publicImpl initial) stmt wit hnd hinitial i.castSucc hs
    have h := evalDist_record_round P publicImpl i state (fun h => Or.inl (halign ⟨i, h⟩ rfl))
    simpa only [finish, map_eq_bind_pure_comp, Function.comp_def, projectState] using h

/-- Actual salted initialization uses only the original hash and forward handlers. -/
theorem record_initializeSalt
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    {δ : ℕ} (stmt : StmtIn) (salt : Vector U δ) :
    record publicImpl (TaggedExecution.initializeSalt stmt salt) = (do
      let start ← simulateQ ⟨fun x => publicImpl (.inl x)⟩ (DuplexSponge.start stmt)
      let sponge ← simulateQ ⟨fun x => publicImpl (.inr (.inl x))⟩ (start.absorb salt.toList)
      pure (sponge, [])) := by
  simp [TaggedExecution.initializeSalt, record_bind, record_hash, record_normal,
    map_eq_bind_pure_comp]

/-- Salted initialization establishes alignment without a salt-length or hash-law assumption. -/
theorem record_initializeSalt_aligned
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    {δ : ℕ} (stmt : StmtIn) (salt : Vector U δ)
    {result : CanonicalDuplexSponge U × PermutationProgram U}
    (h : result ∈ support (record publicImpl (TaggedExecution.initializeSalt stmt salt))) :
    result.1.squeezePos = Fin.last (SpongeSize.R U) := by
  simp only [record_initializeSalt, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨start, hstart, sponge, hs, rfl⟩ := h
  exact simulated_absorb_aligned_of_armed _ start _
    (DuplexSponge.start_squeezePos _ (support_simulateQ_subset _ _ hstart)) hs

/-- Initial sampling factors outside the fixed-plan prefix with all state retained. -/
theorem runFixed_bind_initial {A : Type}
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (encoded : EncodedVerifierMessages (pSpec := pSpec) (U := U))
    (oa : ProbComp A) (next : A → ProbComp (OnlineView.CompilerState U))
    (stmt : StmtIn) (wit : WitIn) (i : Fin (n + 1)) :
    VerifierMessageSampling.runFixed P forwardImpl encoded (oa >>= next) stmt wit i = (do
      let a ← oa
      VerifierMessageSampling.runFixed P forwardImpl encoded (next a) stmt wit i) := by
  induction i using Fin.induction with
  | zero => simp [VerifierMessageSampling.runFixed]
  | succ i ih =>
    simp only [VerifierMessageSampling.runFixed, Fin.induction_succ] at ih ⊢
    rw [ih]
    simp only [bind_assoc]

/-- The actual tagged IID prover has the sampled fixed-plan compiler's complete joint law.
This retains the weak source hypotheses; the canonical plan/compiler bridge adds precisely the
existing compatibility instances required to state that compiler. -/
theorem evalDist_record_prover (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (δ : ℕ) (stmt : StmtIn) (wit : WitIn) (hnd : NondegenerateRounds pSpec) :
    (letI : MeasurableSpace
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ × PermutationProgram U) := ⊤
    𝒟[record publicImpl (TaggedExecution.prover δ P stmt wit)] =
      𝒟[VerifierMessageSampling.sampledProver P ⟨fun x => publicImpl (.inl x)⟩
        ⟨fun x => publicImpl (.inr (.inl x))⟩ δ stmt wit]) := by
  let : MeasurableSpace
    (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ × PermutationProgram U) := ⊤
  let afterSalt : Vector U δ → EncodedVerifierMessages (pSpec := pSpec) (U := U) →
      ProbComp (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ × PermutationProgram U) :=
    fun salt encoded => do
      let result ← VerifierMessageSampling.runFixed P ⟨fun x => publicImpl (.inr (.inl x))⟩
        encoded (record publicImpl (TaggedExecution.initializeSalt stmt salt))
        stmt wit (Fin.last n)
      pure ((salt, (projectState P (Fin.last n) result).1.1), result.2.2)
  calc
    _ = 𝒟[do
        let salt ← uniformSample (Vector U δ) (h := (SampleableType.ofFintype _))
        let encoded ← uniformSample (EncodedVerifierMessages (pSpec := pSpec) (U := U))
          (h := sampleableEncodedVerifierMessages)
        afterSalt salt encoded] := by
      simp only [TaggedExecution.prover, record_bind, record_coins, record_pure,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
        List.nil_append, List.append_nil]
      refine evalDist_bind_congr _ _ _ fun salt => ?_
      have h := ((evalDistEq_iff_evalDist_eq.mpr
        (evalDist_record_run P publicImpl (TaggedExecution.initializeSalt stmt salt) stmt wit hnd
          (fun s hs => record_initializeSalt_aligned publicImpl stmt salt hs) (Fin.last
            n))).bind_left
        (fun result => (pure ((salt, result.1.1), result.2) : ProbComp
          (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ × PermutationProgram U)))).evalDist_eq
      simpa only [afterSalt, projectState, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind] using h
    _ = 𝒟[do
        let encoded ← uniformSample (EncodedVerifierMessages (pSpec := pSpec) (U := U))
          (h := sampleableEncodedVerifierMessages)
        let salt ← uniformSample (Vector U δ) (h := (SampleableType.ofFintype _))
        afterSalt salt encoded] := OracleComp.evalDist_bind_bind_swap _ _ afterSalt
    _ = _ := by
      simp only [VerifierMessageSampling.sampledProver, OnlineView.initializeSalted,
        afterSalt, record_initializeSalt, runFixed_bind_initial, bind_assoc, pure_bind]
      rfl

/-- Dropping only the edge log recovers direct simulation by the tagged IID handler. -/
theorem simulateQ_iid_eq_record_fst {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A) :
    simulateQ (iidImpl publicImpl) oa = Prod.fst <$> record publicImpl oa :=
  (QueryImpl.fst_map_run_withTraceAppend (iidImpl publicImpl) specialTrace oa).symm

end DuplexSpongeFS.ZeroKnowledge.TaggedHybrid
