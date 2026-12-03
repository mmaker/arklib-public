/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.EvalDist.EvalDistEq

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedExecution
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.Defs
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.OnlineView
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.SaltAvoidance
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedHybrid

/-!
# Output-measurable salt event in the plan-first hybrid

The canonical compiler's joint NARG-string marginal is a fresh uniform salt paired with the supplied
prover messages. Encoded verifier message plans and programming metadata are not part of the event
below. For a fixed capacity forest and hash-root capacity, at most one salt per recorded input can
back the absorbed word. This works for arbitrary salt length, including zero and partial blocks.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.SaltEventProbability

open SaltForest SaltAbsorption CanonicalSpongeState

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

/-- Encoded prover-message units of one round, using only the NARG string's message tuple. -/
def proverMessageRoundUnits (messages : pSpec.Messages) (i : Fin n) : List U :=
  match h : pSpec.dir i with
  | .P_to_V => (Codec.encode ⟨i, h⟩ (messages ⟨i, h⟩)).toList
  | .V_to_P => []

/-- Concatenate the encoded prover messages before a fixed round boundary. -/
def proverMessagePrefix (messages : pSpec.Messages) (i : Fin (n + 1)) : List U :=
  Fin.induction [] (fun j previous => previous ++ proverMessageRoundUnits messages j) i

/-- A salt-and-messages-only superset of prefix replay. The round boundary and root capacity
are fixed parameters, not selected after looking at the sampled salt.

This is the Lean form of the paper's `E_start` ([CO25, Claims 7.6 and 7.7]): the adversary's
trace replays the absorption of the salt followed by a prover-message prefix. -/
def OutputSaltHit
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (root : Vector U (SpongeSize.C U)) (i : Fin (n + 1)) {δ : ℕ}
    (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) : Prop :=
  ∃ input output, (input, output) ∈ trace ∧
    AbsorbTrace trace capacitySegment rateList root
      (nargString.1.toList ++ proverMessagePrefix nargString.2 i) input

variable [VCVCompatible U]

/- The salt sampler is named explicitly throughout, matching `compilePlannedView`. Installing a
`SampleableType U` instance here instead would make the `$ᵗ` notation elaborate to the
element-wise vector sampler, which is equal in law but not definitionally to the one the
compiler actually uses. -/

omit [SpongeUnit U] in
/-- Exact finite salt counting gives the uniform-salt bound for fixed NARG-string prover messages.
The boundary need not be a positive verifier message for this numerical overevent. -/
theorem prEvent_outputSaltHit_uniform_le
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (hForest : CapacityForest trace capacitySegment rateList)
    (root : Vector U (SpongeSize.C U)) (i : Fin (n + 1)) (messages : pSpec.Messages) (δ : ℕ) :
    Pr{let salt ← uniformSample (Vector U δ) (h := (SampleableType.ofFintype _))}[
      OutputSaltHit trace root i (salt, messages)] ≤
      (trace.length : ENNReal) / (Fintype.card U : ENNReal) ^ δ := by
  classical
  have hCard : Fintype.card (Vector U δ) = Fintype.card U ^ δ := by
    rw [Fintype.card_congr Equiv.rootVectorEquivFin, Fintype.card_fun, Fintype.card_fin]
  rw [@SampleableType.prEvent_uniformSample _ (SampleableType.ofFintype _) _ _ _, hCard,
    Nat.cast_pow]
  apply ENNReal.div_le_div_right
  exact_mod_cast card_absorbTrace_salts_le_trace_length hForest root
    (proverMessagePrefix (U := U) messages i)
    (Finset.univ.filter fun salt : Vector U δ => OutputSaltHit trace root i (salt, messages))
    (fun salt hs => (Finset.mem_filter.mp hs).2)

omit [VCVCompatible U] [SpongeUnit U] in
/-- A replayed absorption word fixes its first rate block at a recorded input.
This implication uses no forest or compatibility hypothesis. -/
theorem outputSaltHit_first_block {δ : ℕ}
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (root : Vector U (SpongeSize.C U)) (i : Fin (n + 1))
    (salt : Vector U δ) (messages : pSpec.Messages)
    (h : OutputSaltHit trace root i (salt, messages)) :
    ∃ edge ∈ trace, salt.toList.take (min δ (SpongeSize.R U)) =
      (rateList edge.1).take (min δ (SpongeSize.R U)) := by
  have first {units : List U} {target : CanonicalSpongeState U}
      (ht : AbsorbTrace trace capacitySegment rateList root units target)
      (hm : ∃ output, (target, output) ∈ trace) {k : ℕ}
      (hk : k ≤ units.length) (hr : k ≤ (SpongeSize.R U)) :
      ∃ edge ∈ trace, units.take k = (rateList edge.1).take k := by
    cases ht with
    | done hTail =>
      obtain ⟨output, hm⟩ := hm
      refine ⟨(target, output), hm, ?_⟩
      have hh := congrArg (List.take k) (List.prefix_iff_eq_take.mp hTail)
      simpa only [List.take_take, Nat.min_eq_left hk] using hh
    | @step input output target rest hm _ =>
      exact ⟨(input, output), hm, List.take_append_of_le_length (by simpa [rateList] using hr)⟩
  obtain ⟨input, output, hMem, hTrace⟩ := h
  obtain ⟨edge, he, hh⟩ := first hTrace ⟨output, hMem⟩
    (k := min δ (SpongeSize.R U)) (by simp) (Nat.min_le_right _ _)
  refine ⟨edge, he, ?_⟩
  rwa [List.take_append_of_le_length (by simp)] at hh

omit [SpongeUnit U] in
/-- For an arbitrary fixed trace, the first salt block gives a replay bound.
Salt suffixes are counted explicitly, including empty salts and partial rate blocks. -/
theorem prEvent_outputSaltHit_uniform_firstBlock_le
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (root : Vector U (SpongeSize.C U)) (i : Fin (n + 1)) (messages : pSpec.Messages) (δ : ℕ) :
    Pr{let salt ← uniformSample (Vector U δ) (h := (SampleableType.ofFintype _))}[
      OutputSaltHit trace root i (salt, messages)] ≤
      (trace.length : ENNReal) / (Fintype.card U : ENNReal) ^ (min δ (SpongeSize.R U)) := by
  classical
  let k := min δ (SpongeSize.R U)
  let E := {salt : Vector U δ // OutputSaltHit trace root i (salt, messages)}
  have hex (salt : E) : ∃ edge ∈ trace, salt.1.toList.take k = (rateList edge.1).take k :=
    outputSaltHit_first_block trace root i salt.1 messages salt.2
  let edge (salt : E) := (hex salt).choose
  have hedge (salt : E) : edge salt ∈ trace ∧
      salt.1.toList.take k = (rateList (edge salt).1).take k := (hex salt).choose_spec
  let f : E → (↑trace.toFinset × Vector U (δ - k)) :=
    fun salt => (⟨edge salt, List.mem_toFinset.mpr (hedge salt).1⟩, salt.1.drop k)
  have hf : Function.Injective f := by
    intro a b hab
    have he : edge a = edge b := congrArg (fun z => z.1.val) hab
    have hd : a.1.toList.drop k = b.1.toList.drop k := by
      have hh := congrArg (fun z => z.2.toList) hab
      simpa only [f, Vector.toList_drop] using hh
    have hp : a.1.toList.take k = b.1.toList.take k :=
      (hedge a).2.trans (he ▸ (hedge b).2.symm)
    apply Subtype.ext
    apply Vector.toList_inj.mp
    rw [← List.take_append_drop k a.1.toList, ← List.take_append_drop k b.1.toList, hp, hd]
  have hCardVector (m : ℕ) : Fintype.card (Vector U m) = Fintype.card U ^ m := by
    rw [Fintype.card_congr Equiv.rootVectorEquivFin, Fintype.card_fun, Fintype.card_fin]
  have hc : Fintype.card E ≤ trace.length * Fintype.card U ^ (δ - k) := by
    have hh := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_prod, Fintype.card_coe, hCardVector] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (List.toFinset_card_le trace))
  rw [@SampleableType.prEvent_uniformSample _ (SampleableType.ofFintype _) _ _ _,
    ← Fintype.card_subtype, hCardVector, Nat.cast_pow]
  calc
    _ ≤ ((trace.length * Fintype.card U ^ (δ - k) : ℕ) : ENNReal) /
        (Fintype.card U : ENNReal) ^ δ := ENNReal.div_le_div_right (by exact_mod_cast hc) _
    _ = (trace.length : ENNReal) / (Fintype.card U : ENNReal) ^ k := by
      have hsplit : δ = k + (δ-k) := by dsimp [k]; omega
      have hn : (Fintype.card U : ENNReal) ^ (δ-k) ≠ 0 := by simp
      have ht : (Fintype.card U : ENNReal) ^ (δ-k) ≠ ⊤ := by simp
      have hp : (Fintype.card U : ENNReal) ^ δ =
          (Fintype.card U : ENNReal) ^ k * (Fintype.card U : ENNReal) ^ (δ-k) := by
        rw [← pow_add, ← hsplit]
      rw [Nat.cast_mul, Nat.cast_pow, hp]
      exact ENNReal.mul_div_mul_right _ _ hn ht

variable [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]

/-- With canonical private coins, the forward compiler retains a fresh uniform salt jointly
with the supplied messages. Public queries and the entire subsequent compiler are lossless. -/
theorem evalDist_compilePlannedView_nargString
    (hashImpl : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) ProbComp)
    (forwardImpl : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp)
    (δ : ℕ) (stmt : StmtIn) (view : PlannedVerifierView (pSpec := pSpec) (U := U)) :
    (letI : MeasurableSpace (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) := ⊤
    𝒟[Prod.fst <$> simulateQ (OnlineView.compilerImpl hashImpl forwardImpl)
      (compilePlannedView δ stmt view)] =
      𝒟[(fun salt => (salt, view.1)) <$>
        (uniformSample (Vector U δ) (h := (SampleableType.ofFintype _)))]) := by
  let : MeasurableSpace (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) := ⊤
  simp only [compilePlannedView, ← liftComp_eq_liftM, simulateQ_bind, simulateQ_pure,
    OnlineView.simulateQ_compiler_lift_uniform, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind]
  refine evalDist_bind_congr _ _ _ fun salt => ?_
  simp only [← bind_assoc]
  exact OracleComp.evalDist_bind_const _ _

/-- Joint salted NARG-string marginal of the actual lifted compiler under canonical private
coins. -/
theorem evalDist_dsfsPlannedViewCompiler_nargString
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (δ : ℕ) (stmt : StmtIn) (view : PlannedVerifierView (pSpec := pSpec) (U := U)) :
    (letI : MeasurableSpace (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) := ⊤
    𝒟[Prod.fst <$> simulateQ (QueryImpl.id' unifSpec + publicImpl)
      (dsfsPlannedViewCompiler δ stmt view)] =
      𝒟[(fun salt => (salt, view.1)) <$>
        (uniformSample (Vector U δ) (h := (SampleableType.ofFintype _)))]) := by
  rw [dsfsPlannedViewCompiler, OnlineView.simulateQ_liftForwardToFull]
  exact evalDist_compilePlannedView_nargString _ _ δ stmt view

/-- Sample any planned view before compiling. The joint salt/messages marginal is unchanged
if the entire compiler is replaced by pairing that view's messages with a fresh uniform salt. -/
theorem evalDist_sampledView_compiler_nargString
    (views : ProbComp (PlannedVerifierView (pSpec := pSpec) (U := U)))
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (δ : ℕ) (stmt : StmtIn) :
    (letI : MeasurableSpace (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) := ⊤
    𝒟[Prod.fst <$> (do
      let view ← views
      simulateQ (QueryImpl.id' unifSpec + publicImpl) (dsfsPlannedViewCompiler δ stmt view))] =
      𝒟[do
        let view ← views
        let salt ← uniformSample (Vector U δ) (h := (SampleableType.ofFintype _))
        pure (salt, view.1)]) := by
  let : MeasurableSpace (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) := ⊤
  simp only [map_bind]
  refine evalDist_bind_congr _ _ _ fun view => ?_
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    evalDist_dsfsPlannedViewCompiler_nargString publicImpl δ stmt view

/-- Joint salted NARG-string law of the actual Hybrid 1 plan-first pipeline. -/
theorem evalDist_hyb1PlannedView_compiler_nargString {WitIn StmtOut WitOut : Type}
    (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (δ : ℕ) (stmt : StmtIn) (wit : WitIn) :
    (letI : MeasurableSpace (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) := ⊤
    𝒟[Prod.fst <$> (do
      let view ← hyb1PlannedView (pSpec := pSpec) (U := U)
        (QueryImpl.id' unifSpec) prover stmt wit
      simulateQ (QueryImpl.id' unifSpec + publicImpl) (dsfsPlannedViewCompiler δ stmt view))] =
      𝒟[do
        let view ← hyb1PlannedView (pSpec := pSpec) (U := U)
          (QueryImpl.id' unifSpec) prover stmt wit
        let salt ← uniformSample (Vector U δ) (h := (SampleableType.ofFintype _))
        pure (salt, view.1)]) := evalDist_sampledView_compiler_nargString _ publicImpl δ stmt

/-- Actual tagged iid prover's joint salt/messages law, transported through the direct joint
source-prefix and plan-first compiler laws. Protocol nondegeneracy is used only for source
cursor alignment. -/
theorem evalDist_tagged_prover_nargString {WitIn StmtOut WitOut : Type}
    (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (δ : ℕ) (stmt : StmtIn) (wit : WitIn) (hnd : NondegenerateRounds pSpec) :
    (letI : MeasurableSpace (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) := ⊤
    𝒟[simulateQ (TaggedHybrid.iidImpl publicImpl) (TaggedExecution.prover δ prover stmt wit)] =
      𝒟[do
        let view ← hyb1PlannedView (pSpec := pSpec) (U := U)
          (QueryImpl.id' unifSpec) prover stmt wit
        let salt ← uniformSample (Vector U δ) (h := (SampleableType.ofFintype _))
        pure (salt, view.1)]) := by
  let : MeasurableSpace (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) := ⊤
  rw [TaggedHybrid.simulateQ_iid_eq_record_fst]
  exact ((evalDistEq_iff_evalDist_eq.mpr
    (TaggedHybrid.evalDist_record_prover prover publicImpl δ stmt wit hnd)).map
      Prod.fst).evalDist_eq.trans
    (((evalDistEq_iff_evalDist_eq.mpr
      (VerifierMessageSampling.evalDist_sampledProver prover publicImpl δ stmt wit)).map
      Prod.fst).evalDist_eq.trans
      (evalDist_hyb1PlannedView_compiler_nargString prover publicImpl δ stmt wit))

/-- Output-event bound for the actual tagged iid honest argument prover under any fixed public
handler. The root and prefix forest are fixed before its salt; no independence assumption is
imposed on the final messages, which are handled by the actual joint-law theorem. -/
theorem prEvent_tagged_prover_outputSaltHit_le {WitIn StmtOut WitOut : Type}
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (hForest : CapacityForest trace capacitySegment rateList)
    (root : Vector U (SpongeSize.C U)) (i : Fin (n + 1))
    (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (δ : ℕ) (stmt : StmtIn) (wit : WitIn) (hnd : NondegenerateRounds pSpec) :
    Pr{let nargString ← simulateQ (TaggedHybrid.iidImpl publicImpl)
        (TaggedExecution.prover δ prover stmt wit)}[OutputSaltHit trace root i nargString] ≤
      (trace.length : ENNReal) / (Fintype.card U : ENNReal) ^ δ := by
  rw [(evalDistEq_iff_evalDist_eq.mpr
    (evalDist_tagged_prover_nargString prover publicImpl δ stmt wit hnd)).prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun view => ?_
  simpa only [prEvent_norm] using
    prEvent_outputSaltHit_uniform_le trace hForest root i view.1 δ

/-- First-block replay bound for the actual tagged honest prover and an arbitrary fixed trace.
The plan-first joint law supplies salt independence without a forest assumption. -/
theorem prEvent_tagged_prover_outputSaltHit_firstBlock_le {WitIn StmtOut WitOut : Type}
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (root : Vector U (SpongeSize.C U)) (i : Fin (n + 1))
    (prover : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (δ : ℕ) (stmt : StmtIn) (wit : WitIn) (hnd : NondegenerateRounds pSpec) :
    Pr{let nargString ← simulateQ (TaggedHybrid.iidImpl publicImpl)
        (TaggedExecution.prover δ prover stmt wit)}[OutputSaltHit trace root i nargString] ≤
      (trace.length : ENNReal) / (Fintype.card U : ENNReal) ^ (min δ (SpongeSize.R U)) := by
  rw [(evalDistEq_iff_evalDist_eq.mpr
    (evalDist_tagged_prover_nargString prover publicImpl δ stmt wit hnd)).prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun view => ?_
  simpa only [prEvent_norm] using
    prEvent_outputSaltHit_uniform_firstBlock_le trace root i view.1 δ

end DuplexSpongeFS.ZeroKnowledge.SaltEventProbability

/-!
## Reading actual message updates against a fixed full NARG string

The fixed final message tuple determines both an earlier checkpoint and the message appended
at the next prover round. Its encoded prefix word follows the same round-by-round recursion.
These are deterministic tuple identities, independent of all oracle and sampling semantics.
-/

noncomputable section

open ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.TaggedMessagePrefix

variable {n : ℕ} {pSpec : ProtocolSpec n}

/-- Reading a fixed full-message tuple through an actual prover-message update recovers
both the previous partial tuple and the newly sent message. -/
theorem concat_eq_take_data (i : Fin n) (hDir : pSpec.dir i = .P_to_V)
    (previous : pSpec.MessagesUpTo i.castSucc) (message : pSpec.Message ⟨i, hDir⟩)
    (messages : pSpec.Messages)
    (hMessages : previous.concat hDir message = messages.take i.succ) :
    previous = messages.take i.castSucc ∧ message = messages ⟨i, hDir⟩ := by
  exact ⟨(Messages.take_castSucc_of_take_succ_eq_concat previous hDir message messages
    hMessages.symm).symm,
    (Messages.get_of_take_succ_eq_concat previous hDir message messages hMessages.symm).symm⟩

/-- A verifier-round update retains exactly the earlier restriction of the fixed messages. -/
theorem extend_eq_take_data (i : Fin n) (hDir : pSpec.dir i = .V_to_P)
    (previous : pSpec.MessagesUpTo i.castSucc) (messages : pSpec.Messages)
    (hMessages : previous.extend hDir = messages.take i.succ) :
    previous = messages.take i.castSucc := by
  exact (Messages.take_castSucc_of_take_succ_eq_extend previous hDir messages hMessages.symm).symm

variable {U : Type} [Codec pSpec U]

/-- There are no encoded prover-message units before round zero. -/
@[simp] theorem proverMessagePrefix_zero (messages : pSpec.Messages) :
    SaltEventProbability.proverMessagePrefix (U := U) messages 0 = [] := rfl

/-- At a prover round, the encoded prefix appends the actual fixed NARG-string message. -/
theorem proverMessagePrefix_succ_proverMessage (i : Fin n) (hDir : pSpec.dir i = .P_to_V)
    (messages : pSpec.Messages) :
    SaltEventProbability.proverMessagePrefix (U := U) messages i.succ =
      SaltEventProbability.proverMessagePrefix (U := U) messages i.castSucc ++
        (Codec.encode ⟨i, hDir⟩ (messages ⟨i, hDir⟩)).toList := by
  simp only [SaltEventProbability.proverMessagePrefix, Fin.induction_succ,
    SaltEventProbability.proverMessageRoundUnits]
  split
  · rfl
  · rename_i h
    cases hDir.symm.trans h

/-- A verifier round adds no units to the encoded prover-message prefix. -/
theorem messagePrefix_succ_verifierMessage (i : Fin n) (hDir : pSpec.dir i = .V_to_P)
    (messages : pSpec.Messages) :
    SaltEventProbability.proverMessagePrefix (U := U) messages i.succ =
      SaltEventProbability.proverMessagePrefix (U := U) messages i.castSucc := by
  simp only [SaltEventProbability.proverMessagePrefix, Fin.induction_succ,
    SaltEventProbability.proverMessageRoundUnits]
  split
  · rename_i h
    cases hDir.symm.trans h
  · exact List.append_nil _

end DuplexSpongeFS.ZeroKnowledge.TaggedMessagePrefix
