/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.EvalDist.EvalDistEq

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.Defs
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.SaltEventProbability


/-!
# First-message probability bounds for unsalted duplex-sponge zero knowledge

A fixed trace determines at most one encoded first message per recorded input. Later messages
may depend on that first message: the counting argument never conditions on the later transcript.
-/

@[expose] public section

section


/-!
## The honest first-message marginal

Before receiving any verifier message, the prover's first message depends only on its input
and private coins. Sampling a complete verifier-message plan does not change this marginal.
-/

noncomputable section

open OracleComp OracleSpec ProtocolSpec

/-- For every fixed instance–witness pair in the relation, every possible first honest prover
message occurs with probability at most `μ`. Intuitively, when `0 < μ < 1`, the first prover
message is somewhat random, with min-entropy at least `−log₂ μ`. The probability is taken only
over the prover's private randomness, and the prover has no public-oracle access. -/
def Prover.FirstMessageProbabilityBound
    {n : ℕ} {pSpec : ProtocolSpec (n + 1)} {StmtIn WitIn StmtOut WitOut : Type}
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (hFirst : pSpec.StartsWithProverMessage) (relation : Set (StmtIn × WitIn))
    (μ : NNReal) : Prop :=
  ∀ stmt wit, (stmt, wit) ∈ relation → ∀ a,
    Pr{let result ← P.sendMessage ⟨0, hFirst⟩ (P.input (stmt, wit))}[result.1 = a] ≤
      (μ : ENNReal)

namespace DuplexSpongeFS.ZeroKnowledge

variable {n : ℕ} {pSpec : ProtocolSpec (n + 1)} {StmtIn WitIn StmtOut WitOut : Type}

/-- The private-coin law of a prover message sent at the start of the protocol. -/
def firstProverMessage (hFirst : pSpec.StartsWithProverMessage)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) : ProbComp (pSpec.Message ⟨0, hFirst⟩) :=
  Prod.fst <$> P.sendMessage ⟨0, hFirst⟩ (P.input (stmt, wit))

set_option backward.isDefEq.respectTransparency false in
/-- Later interactive rounds cannot change the first transcript entry. -/
theorem evalDist_runToRound_firstProverMessage
    (hFirst : pSpec.StartsWithProverMessage)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn)
    (verifierMessageImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (i : Fin (n + 2)) (hi : 0 < i.val) :
    (letI : MeasurableSpace (pSpec.Message ⟨0, hFirst⟩) := ⊤
    evalDist ((fun result => (show pSpec.Message ⟨0, hFirst⟩ from result.1 ⟨0, hi⟩)) <$>
      simulateQ (QueryImpl.id' unifSpec + verifierMessageImpl) (P.runToRound i stmt wit)) =
      evalDist (firstProverMessage hFirst P stmt wit)) := by
  let : MeasurableSpace (pSpec.Message ⟨0, hFirst⟩) := ⊤
  induction i using Fin.induction with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ j ih =>
    rw [Prover.runToRound_succ]
    by_cases hj : j.val = 0
    · have hj' : j = 0 := Fin.ext hj
      subst j
      rw [Prover.processRound_of_dir_eq_P_to_V _ hFirst]
      simp only [Fin.castSucc_zero, Prover.runToRound_zero_of_prover_first,
        simulateQ_bind, simulateQ_pure, pure_bind, map_bind, map_pure]
      simp only [← liftComp_eq_liftM, QueryImpl.simulateQ_add_liftComp_left,
        simulateQ_id']
      unfold firstProverMessage
      simp only [map_eq_bind_pure_comp]
      congr 1
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
      rw [← ih hjpos]
      cases hdir : pSpec.dir j
      case' P_to_V => rw [Prover.processRound_of_dir_eq_P_to_V _ hdir]
      case' V_to_P => rw [Prover.processRound_of_dir_eq_V_to_P _ hdir]
      all_goals
        simp only [simulateQ_bind, simulateQ_pure, map_bind, map_pure]
        rw [map_eq_bind_pure_comp]
        apply evalDist_bind_congr _ _ _
        intro result
        have heq : ∀ msg, (result.1.concat msg) ⟨0, hi⟩ = result.1 ⟨0, hjpos⟩ :=
          fun msg => eq_of_heq (Transcript.concat_apply_lt _ msg 0 hjpos hi)
        simp only [heq, ← bind_assoc]
        exact evalDist_bind_const _ _

set_option backward.isDefEq.respectTransparency false in
/-- Hybrid 1 preserves the honest first-message law, without conditioning on later messages.
Fixed verifier messages do not affect this distribution: a complete verifier-message plan may
be fixed before drawing the honest first prover message. -/
theorem evalDist_hyb1PlannedView_firstProverMessage
    {U : Type} [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]
    [∀ i, VCVCompatible (pSpec.Challenge i)]
    (hFirst : pSpec.StartsWithProverMessage)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    (letI : MeasurableSpace (pSpec.Message ⟨0, hFirst⟩) := ⊤
    evalDist ((fun view => view.1 ⟨0, hFirst⟩) <$>
      hyb1PlannedView (U := U) (QueryImpl.id' unifSpec) P stmt wit) =
      evalDist (firstProverMessage hFirst P stmt wit)) := by
  let : MeasurableSpace (pSpec.Message ⟨0, hFirst⟩) := ⊤
  simp only [hyb1PlannedView, map_bind]
  calc
    _ = evalDist (hyb1VerifierMessagePlan (pSpec := pSpec) (U := U) >>=
        fun _ => firstProverMessage hFirst P stmt wit) := by
      apply evalDist_bind_congr _ _ _
      intro plan
      simpa only [materializeVerifierMessagePlan, Reduction.runProverWithChallenges,
        FullTranscript.messages, Fin.mk_zero, map_bind, map_pure, map_eq_bind_pure_comp,
        Function.comp_def, bind_assoc, pure_bind] using
        evalDist_runToRound_firstProverMessage hFirst P stmt wit
          ⟨fun q => pure (plan.1 q.1)⟩ (Fin.last (n + 1)) (by simp)
    _ = _ := evalDist_bind_const _ _

end DuplexSpongeFS.ZeroKnowledge

end

end


noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge

variable {n : ℕ} {pSpec : ProtocolSpec (n + 1)} {StmtIn WitIn StmtOut WitOut U : Type}

namespace FirstMessageProbability

open SaltEventProbability SaltForest SaltAbsorption CanonicalSpongeState

variable [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

omit [SpongeUnit U] [SpongeSize U] in
/-- A positive message prefix begins with the encoded first prover message. -/
theorem proverMessagePrefix_first (hFirst : pSpec.StartsWithProverMessage)
    (messages : pSpec.Messages)
    (i : Fin (n + 2)) (hi : 0 < i.val) :
    ∃ suffix, proverMessagePrefix (U := U) messages i =
      (Codec.encode ⟨0, hFirst⟩ (messages ⟨0, hFirst⟩)).toList ++ suffix := by
  induction i using Fin.induction with
  | zero => exact (Nat.lt_irrefl 0 (by simpa only [Fin.val_zero] using hi)).elim
  | succ i ih =>
    by_cases hz : i.val = 0
    · have heq : i = 0 := Fin.ext hz
      subst i
      refine ⟨[], ?_⟩
      change [] ++ proverMessageRoundUnits (U := U) messages 0 = _
      simp only [List.nil_append, List.append_nil]
      unfold proverMessageRoundUnits
      split
      · rfl
      · rename_i h
        exact Direction.noConfusion (hFirst.symm.trans h)
    · obtain ⟨suffix, hsuffix⟩ := ih (by simpa only [Fin.val_castSucc] using Nat.pos_of_ne_zero hz)
      refine ⟨suffix ++ proverMessageRoundUnits (U := U) messages i, ?_⟩
      change proverMessagePrefix (U := U) messages i.castSucc ++ _ = _
      rw [hsuffix, List.append_assoc]

/-- Candidate first messages whose encoding starts a word backed by the fixed trace. -/
def IsFirstProverMessageCandidate
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (root : Vector U (SpongeSize.C U)) (first : pSpec.MessageIdx) (a : pSpec.Message first) :
      Prop :=
  ∃ suffix input output, (input, output) ∈ trace ∧
    AbsorbTrace trace capacitySegment rateList root ((Codec.encode first a).toList ++ suffix) input

omit [SpongeUnit U] in
/-- The unknown suffix may depend on the first message; each terminal input still identifies
at most one first message by the injectivity of its codec. -/
theorem card_firstProverMessageCandidates_le
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (hForest : CapacityForest trace capacitySegment rateList)
    (root : Vector U (SpongeSize.C U)) (first : pSpec.MessageIdx)
    (candidates : Finset (pSpec.Message first))
    (hCandidates : ∀ a ∈ candidates, IsFirstProverMessageCandidate trace root first a) :
    candidates.card ≤ trace.length := by
  classical
  choose suffix input output hMem hTrace using fun a : candidates => hCandidates a.1 a.2
  let targets := (trace.map Prod.fst).toFinset
  let endpoint : candidates → targets := fun a => ⟨input a,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨(input a, output a), hMem a, rfl⟩)⟩
  have hinj : Function.Injective endpoint := by
    intro a b hab
    have htarget : input a = input b := congrArg Subtype.val hab
    have ha := (hTrace a).matchesSalt hForest.asymmetric
    have hb := (hTrace b).matchesSalt hForest.asymmetric
    rw [← htarget] at hb
    apply Subtype.ext
    exact Codec.encode_injective first (matchesSalt_unique hForest ha hb)
  exact (Finset.card_le_card_of_injective hinj).trans
    (by simpa only [targets, List.length_map] using (trace.map Prod.fst).toFinset_card_le)

omit [SpongeUnit U] in
/-- Zero-salt trace replay at a positive boundary forces the first message into the fixed
candidate set, irrespective of all subsequent prover messages. -/
theorem outputSaltHit_firstProverMessageCandidate
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (root : Vector U (SpongeSize.C U)) (hFirst : pSpec.StartsWithProverMessage)
    (i : Fin (n + 2)) (hi : 0 < i.val)
    (salt : Vector U 0) (messages : pSpec.Messages)
    (hHit : OutputSaltHit trace root i (salt, messages)) :
    IsFirstProverMessageCandidate trace root ⟨0, hFirst⟩ (messages ⟨0, hFirst⟩) := by
  obtain ⟨input, output, hMem, hTrace⟩ := hHit
  obtain ⟨suffix, hsuffix⟩ := proverMessagePrefix_first (U := U) hFirst messages i hi
  refine ⟨suffix, input, output, hMem, ?_⟩
  simpa only [Vector.eq_empty, Vector.toList_empty, List.nil_append, hsuffix] using hTrace

omit [SpongeUnit U] in
/-- Any joint NARG-string law with a bounded first-message marginal has at most one guessing
charge per recorded trace input. The remaining messages need not be independent. -/
theorem prEvent_outputSaltHit_le [Finite U]
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (hForest : CapacityForest trace capacitySegment rateList)
    (root : Vector U (SpongeSize.C U)) (hFirst : pSpec.StartsWithProverMessage)
    (i : Fin (n + 2)) (hi : 0 < i.val)
    (strings : ProbComp (DSFSTypedNARGString (pSpec := pSpec) (U := U) 0))
    (μ : NNReal)
    (hBound : ∀ a, Pr{let result ← strings}[result.2 ⟨0, hFirst⟩ = a] ≤ (μ : ENNReal)) :
    Pr{let result ← strings}[OutputSaltHit trace root i result] ≤
      (trace.length : ENNReal) * μ := by
  classical
  let : Fintype U := Fintype.ofFinite U
  let first : pSpec.MessageIdx := ⟨0, hFirst⟩
  let : Fintype (pSpec.Message first) :=
    Fintype.ofInjective (Codec.encode (U := U) first) (Codec.encode_injective first)
  let candidates := Finset.univ.filter (IsFirstProverMessageCandidate trace root first)
  have hCard : candidates.card ≤ trace.length :=
    card_firstProverMessageCandidates_le trace hForest root first candidates
      (fun _ h => (Finset.mem_filter.mp h).2)
  have hEvent : ∀ result : DSFSTypedNARGString (pSpec := pSpec) (U := U) 0,
      OutputSaltHit trace root i result →
      ∃ a ∈ candidates, result.2 first = a := by
    intro result h
    refine ⟨result.2 first, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact outputSaltHit_firstProverMessageCandidate trace root hFirst i hi result.1 result.2 h
  calc
    _ ≤ Pr{let result ← strings}[∃ a ∈ candidates, result.2 first = a] :=
      prEvent_mono _ _ _ hEvent
    _ ≤ ∑ a ∈ candidates, Pr{let result ← strings}[result.2 first = a] :=
      prEvent_exists_finset_le candidates strings (fun a result => result.2 first = a)
    _ ≤ ∑ _a ∈ candidates, (μ : ENNReal) := Finset.sum_le_sum (fun a _ => hBound a)
    _ = (candidates.card : ENNReal) * μ := by simp
    _ ≤ (trace.length : ENNReal) * μ := by
      gcongr

variable [VCVCompatible U] [VCVCompatible StmtIn]
  [∀ i, VCVCompatible (pSpec.Challenge i)]

/-- The tagged zero-salt compiler preserves the actual first honest message law. -/
theorem evalDist_tagged_prover_firstProverMessage
    (hFirst : pSpec.StartsWithProverMessage)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (stmt : StmtIn) (wit : WitIn) (hnd : NondegenerateRounds pSpec) :
    (let : MeasurableSpace (pSpec.Message ⟨0, hFirst⟩) := ⊤
    𝒟[(fun result => result.2 ⟨0, hFirst⟩) <$>
      simulateQ (TaggedHybrid.iidImpl publicImpl) (TaggedExecution.prover 0 P stmt wit)] =
      𝒟[firstProverMessage hFirst P stmt wit]) := by
  let : MeasurableSpace (pSpec.Message ⟨0, hFirst⟩) := ⊤
  have h := ((evalDistEq_iff_evalDist_eq.mpr
    (evalDist_tagged_prover_nargString P publicImpl 0 stmt wit hnd)).map
    (fun result => result.2 ⟨0, hFirst⟩)).evalDist_eq
  refine h.trans ?_
  simp only [map_bind, map_pure]
  trans 𝒟[(fun view => view.1 ⟨0, hFirst⟩) <$>
    hyb1PlannedView (U := U) (QueryImpl.id' unifSpec) P stmt wit]
  · simp only [map_eq_bind_pure_comp, Function.comp_def]
    refine evalDist_bind_congr _ _ _ fun view => ?_
    exact OracleComp.evalDist_bind_const _ _
  · exact evalDist_hyb1PlannedView_firstProverMessage hFirst P stmt wit

/-- The actual tagged honest prover's zero-salt replay event is charged to first-message
unpredictability. No condition is imposed on the distribution of later messages. -/
theorem prEvent_tagged_prover_outputSaltHit_le
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (hForest : CapacityForest trace capacitySegment rateList)
    (root : Vector U (SpongeSize.C U)) (hFirst : pSpec.StartsWithProverMessage)
    (i : Fin (n + 2)) (hi : 0 < i.val)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (stmt : StmtIn) (wit : WitIn) (hnd : NondegenerateRounds pSpec) (μ : NNReal)
    (hBound : ∀ a,
      Pr{let result ← P.sendMessage ⟨0, hFirst⟩ (P.input (stmt, wit))}[result.1 = a] ≤
        (μ : ENNReal)) :
    Pr{let result ← simulateQ (TaggedHybrid.iidImpl publicImpl)
        (TaggedExecution.prover 0 P stmt wit)}[OutputSaltHit trace root i result] ≤
        (trace.length : ENNReal) * μ := by
  apply prEvent_outputSaltHit_le trace hForest root hFirst i hi _ μ
  intro a
  have hlaw := evalDist_tagged_prover_firstProverMessage hFirst P publicImpl stmt wit hnd
  have hp := (evalDistEq_iff_evalDist_eq.mpr hlaw).prEvent_eq (fun x => x = a)
  simp only [firstProverMessage, prEvent_norm] at hp
  exact hp.le.trans (hBound a)

end FirstMessageProbability
end DuplexSpongeFS.ZeroKnowledge
