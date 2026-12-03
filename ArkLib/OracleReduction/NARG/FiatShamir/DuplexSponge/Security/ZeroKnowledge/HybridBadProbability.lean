/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.EvalDist.EvalDistEq

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedCapacity
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.ActualHybrid
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.SaltEventProbability
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.SaltAvoidance
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedInitialization
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedWarmup

/-!
# Quantitative bad-table probability for the actual tagged hybrid

The adversarial prefix is sampled first. Its original table determines a uniform conditional
permutation completion, while the honest compiler's salt remains fresh. A passive capacity
monitor covers internal collisions.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.HybridBadProbability

open PermutationConditioning ProgrammingEndpoints MixedCapacityBounds
open CompletenessError.KilledProgramming

section Generic

variable {α ι : Type} {aux : OracleSpec ι} [Fintype α] [DecidableEq α] [SampleableType α]

/-- Each normal or special query adds one chronological edge. Auxiliary calls add none.
Compatibility of the original table is preserved even after a conflicting special program. -/
theorem hybridWithAux_support_length (auxImpl : QueryImpl aux (OptionT ProbComp)) {A : Type}
    (oa : OracleComp (aux + source α) A) (t : Tables α)
    (ht : Nonempty (Extensions t.original)) {bound : ℕ}
    (hBound : IsQueryBoundP oa (fun q => isSampleQuery q = true) bound)
    (z : A × Tables α)
    (hz : z ∈ support ((simulateQ (withAux auxImpl hybridImpl) oa).run t)) :
    Nonempty (Extensions z.2.original) ∧ z.2.combined.length ≤ t.combined.length + bound := by
  induction oa using OracleComp.inductionOn generalizing t bound with
  | pure a =>
    have heq : z = (a, t) := by
      simpa only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] using hz
    subst z
    exact ⟨ht, Nat.le_add_right _ _⟩
  | query_bind q next ih =>
    have hBound := (isQueryBoundP_query_bind_iff
      (p := fun q => isSampleQuery q = true) q next bound).mp hBound
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    obtain ⟨a, ha, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    cases q with
    | inl q =>
      have hf : ∀ r, IsQueryBoundP (next r) (fun q => isSampleQuery q = true) bound := by
        simp only [isSampleQuery, Bool.false_eq_true,
          not_false_eq_true, true_or, ite_false, true_and] at hBound
        exact hBound
      change a ∈ support ((fun r => (r, t)) <$> auxImpl q) at ha
      rw [support_map] at ha
      obtain ⟨r, _, rfl⟩ := ha
      exact ih r t ht (hf r) hz
    | inr q =>
      have hf : 0 < bound ∧ ∀ r,
          IsQueryBoundP (next r) (fun q => isSampleQuery q = true) (bound - 1) := by
        simp only [isSampleQuery, not_true_eq_false,
          false_or, ite_true] at hBound
        exact hBound
      have hstep := hybridImpl_support_invariants t ht q a ha
      have hrest := ih a.1 a.2 hstep.1 (hf.2 a.1) hz
      exact ⟨hrest.1, by omega⟩

/-- The conditional eager completion proves the honest output law from any compatible
original table. Deferred programming does not condition the base permutation. -/
theorem prEvent_hybridWithAux_eq_conditional (auxImpl : QueryImpl aux ProbComp) {A : Type}
    (oa : OracleComp (aux + source α) A) (t : Tables α)
    (ht : Nonempty (Extensions t.original)) (event : A → Prop) :
    Pr{let z ← (simulateQ (withAux ⟨fun q => liftM (auxImpl q)⟩ hybridImpl) oa).run t}[
      event z.1] =
      Pr{let z ← uniformExtensions t.original ht >>= fun p =>
        eagerHybridFinishWithAux auxImpl p.1 oa t}[event z.1.1] := by
  rw [← EagerProgramming.probEvent_hybrid_finishWithAux auxImpl oa t ht (fun z => event z.1),
    OptionT.prEvent_eq_run,
    (evalDistEq_iff_evalDist_eq.mpr (hybrid_finishWithAux_eq_eager auxImpl oa t ht)).prEvent_eq,
    ← OptionT.prEvent_eq_run]
  exact OptionT.prEvent_lift _ _

omit [Fintype α] [DecidableEq α] in
/-- Forget both chronological tables in a fixed-base eager run. The stateless source still
uses the same fixed permutation for every normal query and IID answers for special queries. -/
theorem eagerHybrid_run_forget_tables (auxImpl : QueryImpl aux ProbComp) {A : Type}
    (p : Equiv.Perm α) (oa : OracleComp (aux + source α) A) (t : Tables α) :
    Prod.fst <$> (simulateQ (withAuxPMF auxImpl (eagerHybridImpl p)) oa).run t =
      simulateQ (ActualHybrid.eagerHybridAnswersWithAux auxImpl p) oa := by
  have h := congrArg (fun d => Prod.fst <$> d)
    (ActualHybrid.eagerHybridWithAux_run_forget_original auxImpl p oa t)
  simpa only [Functor.map_map, Function.comp_def, ActualHybrid.recordEager,
    QueryImpl.fst_map_run_withTraceAppend] using h

omit [Fintype α] in
/-- Installing at completion changes neither the source output nor its event probability. -/
theorem prEvent_eagerHybridFinish_output (auxImpl : QueryImpl aux ProbComp) {A : Type}
    (p : Equiv.Perm α) (oa : OracleComp (aux + source α) A) (t : Tables α)
    (event : A → Prop) :
    Pr{let z ← eagerHybridFinishWithAux auxImpl p oa t}[event z.1.1] =
      Pr{let a ← simulateQ (ActualHybrid.eagerHybridAnswersWithAux auxImpl p) oa}[event a] := by
  have h : eagerHybridFinishWithAux auxImpl p oa t =
      (fun z => (z, install p z.2.programmed)) <$>
        (simulateQ (withAuxPMF auxImpl (eagerHybridImpl p)) oa).run t := by
    rw [eagerHybridFinishWithAux, bind_pure_comp]
  rw [h, prEvent_map, ← eagerHybrid_run_forget_tables auxImpl p oa t, prEvent_map]

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Count only the special programming tag in the generic source. -/
def programQuery : (ι ⊕ ((α ⊕ α) ⊕ α)) → Bool
  | .inl _ => false
  | .inr (.inl _) => false
  | .inr (.inr _) => true

/-- With no special calls the program is unchanged, while normal answers preserve original
compatibility. This needs no capacity separation, forest, or bound on normal calls. -/
theorem hybridWithAux_support_no_program (auxImpl : QueryImpl aux (OptionT ProbComp)) {A : Type}
    (oa : OracleComp (aux + source α) A) (t : Tables α)
    (ht : Nonempty (Extensions t.original))
    (hBound : IsQueryBoundP oa (fun q => programQuery q = true) 0)
    (z : A × Tables α)
    (hz : z ∈ support ((simulateQ (withAux auxImpl hybridImpl) oa).run t)) :
    Nonempty (Extensions z.2.original) ∧ z.2.programmed = t.programmed := by
  induction oa using OracleComp.inductionOn generalizing t with
  | pure a =>
    have heq : z = (a, t) := by
      simpa only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] using hz
    subst z
    exact ⟨ht, rfl⟩
  | query_bind q next ih =>
    have hBound := (isQueryBoundP_query_bind_iff
      (p := fun q => programQuery q = true) q next 0).mp hBound
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    obtain ⟨a, ha, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rcases q with q | (q | x)
    · have hf : ∀ r, IsQueryBoundP (next r) (fun q => programQuery q = true) 0 := by
        simp only [programQuery, Bool.false_eq_true,
          not_false_eq_true, true_or, ite_false, true_and] at hBound
        exact hBound
      change a ∈ support ((fun r => (r, t)) <$> auxImpl q) at ha
      rw [support_map] at ha
      obtain ⟨r, _, rfl⟩ := ha
      exact ih r t ht (hf r) hz
    · have hf : ∀ r, IsQueryBoundP (next r) (fun q => programQuery q = true) 0 := by
        simp only [programQuery, Bool.false_eq_true,
          not_false_eq_true, true_or, ite_false, true_and] at hBound
        exact hBound
      have hstep := hybridImpl_support_invariants t ht (.inl q) a ha
      have hrest := ih a.1 a.2 hstep.1 (hf a.1) hz
      refine ⟨hrest.1, ?_⟩
      rw [hrest.2, hybridNormal_support_state t ht q a ha]
      rfl
    · simp only [programQuery, not_true_eq_false,
        false_or, Nat.lt_irrefl, false_and] at hBound

end Generic

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut Output U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/- `VCVCompatible` no longer exposes `SampleableType` by instance search; install the same
canonical unit and permutation samplers as `ProgrammedSqueeze` and `ActualProgramming`. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

@[reducible] noncomputable local instance sampleableSpongePerm :
    SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  (SampleableType.ofFintype _)

/-- The adversarial public source, with no access to the special programming tag. -/
def publicSource {A : Type}
    (oa : OracleComp (unifSpec + duplexSpongeOracle StmtIn U) A) :
    OracleComp (TaggedGame.source StmtIn U) A :=
  simulateQ TaggedGame.reindex (TaggedGame.embedPublic oa)

/-- No adversarial first-stage public query can append a programmed edge. -/
theorem publicSource_support_programmed {A : Type}
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (oa : OracleComp (unifSpec + duplexSpongeOracle StmtIn U) A)
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (z : A × Tables (CanonicalSpongeState U))
    (hz : z ∈ support ((simulateQ (withAux
      ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩ hybridImpl)
      (publicSource oa)).run t)) : z.2.programmed = t.programmed := by
  apply (hybridWithAux_support_no_program _ (publicSource oa) t ht ?_ z hz).2
  unfold publicSource TaggedGame.embedPublic
  rw [← QueryImpl.simulateQ_compose]
  refine (isQueryBoundP_false oa 0).simulateQ_of_step (fun _ h => h.elim) ?_
  intro q _
  rcases q with q | (q | q)
  all_goals simp [QueryImpl.compose, TaggedGame.reindex, programQuery]

/-- Retain the passive capacity flag and both tables at the end of the adaptive first stage. -/
def monitoredPrefix {A : Type}
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (oa : OracleComp (unifSpec + duplexSpongeOracle StmtIn U) A) :
    OptionT ProbComp (A × Tables (CanonicalSpongeState U) × Bool) :=
  (simulateQ (monitoredWithAux CanonicalSpongeState.capacitySegment
    ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩) (publicSource oa)).run
      (emptyTables, false)

/-- Every supported prefix has a compatible original table, no programmed entries, and at
most the actual first-stage permutation-query budget many chronological original entries. -/
theorem monitoredPrefix_support {A : Type}
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (oa : OracleComp (unifSpec + duplexSpongeOracle StmtIn U) A) {bound : ℕ}
    (hBound : IsQueryBoundP oa (fun q => TaggedGame.publicPermutationQuery q = true) bound)
    (z : A × Tables (CanonicalSpongeState U) × Bool)
    (hz : z ∈ support (monitoredPrefix hashTable oa)) :
    Nonempty (Extensions z.2.1.original) ∧ z.2.1.programmed = [] ∧
      z.2.1.original.length ≤ bound := by
  have ht : Nonempty (Extensions (emptyTables (α := CanonicalSpongeState U)).original) :=
    ⟨⟨Equiv.refl _, by simp [emptyTables]⟩⟩
  have hbase : (z.1, z.2.1) ∈ support ((simulateQ (withAux
      ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩ hybridImpl)
      (publicSource oa)).run emptyTables) := by
    rw [← map_forget_monitoredWithAux CanonicalSpongeState.capacitySegment _ _ _ false,
      support_map]
    exact ⟨z, hz, rfl⟩
  have hp := publicSource_support_programmed hashTable oa emptyTables ht _ hbase
  change z.2.1.programmed = [] at hp
  have hCount := TaggedGame.reindex_bound _ (TaggedGame.embedPublic_bound oa hBound)
  have hCount' : IsQueryBoundP (publicSource oa) (fun q => isSampleQuery q = true) bound := by
    exact (isQueryBoundP_congr_pred (fun q => by cases q <;> exact Iff.rfl)).mp hCount
  have hLen := hybridWithAux_support_length _ (publicSource oa) emptyTables ht hCount' _ hbase
  refine ⟨hLen.1, hp, ?_⟩
  simpa only [Tables.combined, hp, emptyTables, List.append_nil, List.length_nil,
    Nat.zero_add] using hLen.2

/-- A prefix with a false accumulated capacity flag supplies the precise forest required by
the salt counting theorem, even with inverse queries and repeated table entries. -/
theorem monitoredPrefix_support_forest {A : Type}
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (oa : OracleComp (unifSpec + duplexSpongeOracle StmtIn U) A)
    (z : A × Tables (CanonicalSpongeState U) × Bool)
    (hz : z ∈ support (monitoredPrefix hashTable oa)) (hfalse : z.2.2 = false) :
    SaltForest.CapacityForest z.2.1.original CanonicalSpongeState.capacitySegment
      SaltAbsorption.rateList := by
  have ht : Nonempty (Extensions (emptyTables (α := CanonicalSpongeState U)).original) :=
    ⟨⟨Equiv.refl _, by simp [emptyTables]⟩⟩
  exact (monitoredWithAux_support_forest CanonicalSpongeState.capacitySegment
    SaltAbsorption.rateList _ (publicSource oa) emptyTables ht false z hz hfalse).2
      (SaltForest.CapacityForest.nil _ _)

/-- The fixed-base answer marginal is the actual tagged IID handler, not an abstract
assumption about the distribution of the honest prover's final messages. -/
theorem eagerHybrid_reindex {A : Type}
    (realization : DuplexSpongeOracleFamily StmtIn U)
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A) :
    simulateQ (ActualHybrid.eagerHybridAnswersWithAux
      (TaggedGame.auxiliaryImpl realization.1) realization.2)
      (simulateQ TaggedGame.reindex oa) =
      simulateQ (TaggedHybrid.iidImpl (duplexSpongeOracleQueryImpl realization)) oa := by
  calc
    _ = Prod.fst <$> ActualHybrid.recordEager
        (TaggedGame.auxiliaryImpl realization.1) realization.2
        (simulateQ TaggedGame.reindex oa) := by
      rw [ActualHybrid.recordEager, QueryImpl.fst_map_run_withTraceAppend]
    _ = Prod.fst <$> TaggedHybrid.record (duplexSpongeOracleQueryImpl realization) oa := by
      rw [ActualHybrid.recordEager_reindex]
    _ = _ := by rw [← TaggedHybrid.simulateQ_iid_eq_record_fst]

/-- The honest source following the fixed first-stage choice. -/
def honestSource (δ : ℕ) (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    OracleComp (TaggedGame.source StmtIn U) (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :=
  simulateQ TaggedGame.reindex (TaggedExecution.prover δ P stmt wit)

/-- The same passive monitor, starting at the actually sampled prefix tables and flag. -/
def monitoredHonest
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (δ : ℕ) (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) (t : Tables (CanonicalSpongeState U)) (b : Bool) :
    OptionT ProbComp (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
      Tables (CanonicalSpongeState U) × Bool) :=
  (simulateQ (monitoredWithAux CanonicalSpongeState.capacitySegment
    ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩)
    (honestSource δ P stmt wit)).run (t, b)

/-- The actual prover's canonical salt/hash initialization and positive-verifier message loop give
good final tables whenever the capacity monitor remains false and the fixed salt event fails.
The supported loop, its salt, its hash root, and its final prover messages are extracted from this
very execution; none is an additional semantic hypothesis. -/
theorem monitoredHonest_good_of_no_salt
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (δ : ℕ) (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn)
    (j : pSpec.ChallengeIdx) (hFirst : SaltAvoidance.FirstPositiveVerifierMessage (U := U) j)
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (hEmpty : t.programmed = []) (b : Bool)
    (z : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
      Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support (monitoredHonest hashTable δ P stmt wit t b))
    (hFalse : z.2.2 = false)
    (hNoSalt : ¬SaltEventProbability.OutputSaltHit t.original (hashTable stmt) j.1.castSucc z.1) :
    CompletenessError.KilledMass.Good z.2.1 := by
  rw [monitoredHonest, honestSource, TaggedFreshness.simulateQ_reindex_monitor] at hRun
  obtain ⟨final, hLoop, hMessages, hTables⟩ :=
    TaggedInitialization.support_prover_fixed_hash δ P hashTable stmt wit t b z hRun
  have hGood := TaggedWarmup.monitored_run_good_of_no_salt
    ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩ P
    (TaggedInitialization.canonicalStart (hashTable stmt)) rfl rfl z.1.1 (P.input (stmt, wit))
    j hFirst t ht hEmpty b final hLoop
    (by simpa only [hTables] using hFalse)
    (by simpa only [TaggedInitialization.canonicalStart_capacity, hMessages, Prod.mk.eta]
      using hNoSalt)
  simpa only [hTables] using hGood

omit [VCVCompatible U] in
/-- Count only special squeeze calls before the explicit source reindexing. -/
def specialQuery : (TaggedExecution.spec StmtIn U).Domain → Bool
  | .inl _ => false
  | .inr (.inl _) => false
  | .inr (.inr _) => true

omit [VCVCompatible U] in
private theorem coins_no_special {A : Type} (oa : ProbComp A) :
    IsQueryBoundP (TaggedExecution.coins (StmtIn := StmtIn) (U := U) oa)
      (fun q => specialQuery q = true) 0 := by
  apply TaggedBounds.simulateQ_zero
  intro q
  exact ⟨Or.inl (by change ¬(false = true); decide), fun _ => trivial⟩

omit [VCVCompatible U] in
private theorem hash_no_special {A : Type}
    (oa : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) A) :
    IsQueryBoundP (TaggedExecution.hash oa) (fun q => specialQuery q = true) 0 := by
  apply TaggedBounds.simulateQ_zero
  intro q
  exact ⟨Or.inl (by change ¬(false = true); decide), fun _ => trivial⟩

omit [VCVCompatible U] in
private theorem normal_no_special {A : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    IsQueryBoundP (TaggedExecution.normal (StmtIn := StmtIn) oa)
      (fun q => specialQuery q = true) 0 := by
  apply TaggedBounds.simulateQ_zero
  intro q
  exact ⟨Or.inl (by change ¬(false = true); decide), fun _ => trivial⟩

omit [VCVCompatible U] in
private theorem round_no_special (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (hzero : ∀ j : pSpec.ChallengeIdx, verifierMessageSize j = 0)
    (i : Fin n) (state : TaggedExecution.RunState (U := U) P i.castSucc) :
    IsQueryBoundP (TaggedExecution.round P i state) (fun q => specialQuery q = true) 0 := by
  unfold TaggedExecution.round
  split <;> rename_i hdir
  · exact isQueryBoundP_bind (coins_no_special _) (fun msg _ =>
      isQueryBoundP_bind (normal_no_special _) (fun sponge _ =>
        isQueryBoundP_pure _ _ 0))
  · apply isQueryBoundP_bind (m := 0) (coins_no_special _)
    intro receive _
    apply isQueryBoundP_bind (n := 0) (m := 0) ?_
    · intro output _
      exact isQueryBoundP_pure _ _ 0
    · apply IsQueryBoundP.of_imp (p' := fun q => TaggedBounds.permutationQuery q = true)
        (fun q hq => by
          rcases q with q | ((q | q) | q) <;>
            simp_all only [specialQuery, TaggedBounds.permutationQuery, Bool.false_eq_true])
      simpa only [hzero] using TaggedBounds.special_bound (StmtIn := StmtIn)
        (state.2.1.squeeze (verifierMessageSize ⟨i, hdir⟩))
        (DuplexSponge.squeeze_isTotalQueryBound state.2.1 (verifierMessageSize ⟨i, hdir⟩))

/-- Zero-length verifier message rounds make no special calls, including consecutive verifier
message rounds. Salt and all prover-message absorptions remain normal calls. -/
theorem prover_no_special (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec) (stmt : StmtIn) (wit : WitIn)
    (hzero : ∀ j : pSpec.ChallengeIdx, verifierMessageSize j = 0) :
    IsQueryBoundP (TaggedExecution.prover (U := U) δ P stmt wit)
      (fun q => specialQuery q = true) 0 := by
  have hrun (initial : OracleComp (TaggedExecution.spec StmtIn U) (CanonicalDuplexSponge U))
      (hinit : IsQueryBoundP initial (fun q => specialQuery q = true) 0)
      (state : P.PrvState 0) (i : Fin (n + 1)) :
      IsQueryBoundP (TaggedExecution.run P initial state i) (fun q => specialQuery q = true) 0 := by
    induction i using Fin.induction with
    | zero =>
      simp only [TaggedExecution.run, Fin.induction_zero]
      exact isQueryBoundP_bind hinit (fun sponge _ => isQueryBoundP_pure _ _ 0)
    | succ i ih =>
      simp only [TaggedExecution.run, Fin.induction_succ]
      exact isQueryBoundP_bind ih (fun state _ => round_no_special P hzero i state)
  unfold TaggedExecution.prover
  apply isQueryBoundP_bind (m := 0) (coins_no_special _)
  intro salt _
  apply isQueryBoundP_bind (m := 0)
    (hrun (TaggedExecution.initializeSalt stmt salt) ?_ (P.input (stmt, wit)) (Fin.last n))
  · intro result _
    exact isQueryBoundP_pure _ _ 0
  · exact isQueryBoundP_bind (hash_no_special _) (fun sponge _ => normal_no_special _)

/-- The entire adaptive first-stage and honest source has no programming calls when all
verifier message lengths vanish; the adversary itself never has access to that tag. -/
theorem core_no_program {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hzero : ∀ j : pSpec.ChallengeIdx, verifierMessageSize j = 0) :
    IsQueryBoundP (TaggedGame.core δ P adversary) (fun q => programQuery q = true) 0 := by
  unfold TaggedGame.core
  apply TaggedBounds.simulateQ_count_bound _ (fun q => specialQuery q = true) _ ?_
  · apply isQueryBoundP_bind (n := 0) (m := 0) ?_
    · intro choice _
      exact isQueryBoundP_bind (prover_no_special δ P _ _ hzero)
        (fun nargString _ => isQueryBoundP_pure _ _ 0)
    · unfold TaggedGame.embedPublic
      apply TaggedBounds.simulateQ_zero
      intro q
      cases q <;> exact ⟨Or.inl (by change ¬(false = true); decide), fun _ => trivial⟩
  · intro q
    rcases q with q | ((q | q) | q)
    all_goals
      first
      | exact ⟨Or.inl Bool.false_ne_true, fun _ => trivial⟩
      | exact ⟨Or.inr Nat.zero_lt_one, fun _ => trivial⟩

/-- The monitored honest output has the exact conditional fixed-permutation law, independently
of its incoming passive flag. The output event may inspect the entire NARG string. -/
theorem prEvent_monitoredHonest_eq_conditional
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (δ : ℕ) (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) (t : Tables (CanonicalSpongeState U))
    (ht : Nonempty (Extensions t.original)) (b : Bool)
    (event : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ → Prop) :
    Pr{let z ← monitoredHonest hashTable δ P stmt wit t b}[event z.1] =
      Pr{let result ← (uniformExtensions t.original ht >>= fun p =>
        simulateQ (TaggedHybrid.iidImpl (duplexSpongeOracleQueryImpl (hashTable, p.1)))
          (TaggedExecution.prover δ P stmt wit))}[event result] := by
  have heq := congrArg (fun d => Pr{let z ← d}[event z.1])
    (map_forget_monitoredWithAux CanonicalSpongeState.capacitySegment
      ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩
      (honestSource δ P stmt wit) t b)
  simp only [prEvent_map] at heq
  refine heq.trans ?_
  rw [prEvent_hybridWithAux_eq_conditional _ _ t ht]
  exact prEvent_bind_congr (uniformExtensions t.original ht) _ _ _ _ fun p => by
    rw [prEvent_eagerHybridFinish_output, honestSource, eagerHybrid_reindex (hashTable, p.1)]

/-- Retain the actual first-stage snapshot and choose the honest monitor's incoming flag.
Identity carries prefix hits; the constant false function charges only honest-phase hits.
Both choices retain the same honest output and both chronological tables. -/
def splitCoreWithFlag {admissible : StmtIn → WitIn → Prop} (incoming : Bool → Bool) (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    OptionT ProbComp ((({xw : StmtIn × WitIn // admissible xw.1 xw.2} × adversary.State) ×
      Tables (CanonicalSpongeState U) × Bool) ×
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
        Tables (CanonicalSpongeState U) × Bool)) := do
  let snap ← monitoredPrefix hashTable adversary.choose
  let result ← monitoredHonest hashTable δ P snap.1.1.1.1 snap.1.1.1.2
    snap.2.1 (incoming snap.2.2)
  pure (snap, result)

/-- Disintegration retains the actual prefix and supported honest continuation from its exact
state. The incoming flag can depend on the retained prefix flag. -/
theorem mem_support_splitCoreWithFlag_iff {admissible : StmtIn → WitIn → Prop}
    (incoming : Bool → Bool) (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) (z) :
    z ∈ support (splitCoreWithFlag incoming δ P adversary hashTable) ↔
      z.1 ∈ support (monitoredPrefix hashTable adversary.choose) ∧
      z.2 ∈ support (monitoredHonest hashTable δ P z.1.1.1.1.1 z.1.1.1.1.2
        z.1.2.1 (incoming z.1.2.2)) := by
  simp only [splitCoreWithFlag, mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
  constructor
  · rintro ⟨snap, hsnap, result, hresult, rfl⟩
    exact ⟨hsnap, hresult⟩
  · rintro ⟨hsnap, hresult⟩
    exact ⟨z.1, hsnap, z.2, hresult, rfl⟩

/-- Choosing an incoming monitor flag does not change the actual eager hybrid's final
bad-table probability. Completion, passive monitoring and the retained prefix are exact. -/
theorem prEvent_eager_bad_eq_splitWithFlag {admissible : StmtIn → WitIn → Prop}
    (incoming : Bool → Bool) (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    Pr{let z ← eagerHybridWithAux (TaggedGame.auxiliaryImpl hashTable)
        (TaggedGame.core δ P adversary)}[¬CompletenessError.KilledMass.Good z.1.2] =
      Pr{let z ← splitCoreWithFlag incoming δ P adversary hashTable}[
        ¬CompletenessError.KilledMass.Good z.2.2.1] := by
  rw [EagerProgramming.probEvent_eagerHybridWithAux
    (TaggedGame.auxiliaryImpl hashTable) (TaggedGame.core δ P adversary)
    (fun z => ¬CompletenessError.KilledMass.Good z.2)]
  unfold splitCoreWithFlag TaggedGame.core
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  have hPrefix := map_forget_monitoredWithAux CanonicalSpongeState.capacitySegment
    ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩
    (publicSource adversary.choose) emptyTables false
  simp only [publicSource] at hPrefix
  rw [← hPrefix]
  simp only [monitoredPrefix, publicSource, map_eq_bind_pure_comp,
    Function.comp_def, bind_assoc, pure_bind]
  refine prEvent_bind_congr_of_forall (monitoredPrefix hashTable adversary.choose)
    (fun snap => (simulateQ (withAux ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩
      hybridImpl) (honestSource δ P snap.1.1.1.1 snap.1.1.1.2)).run snap.2.1)
    (fun snap => monitoredHonest hashTable δ P snap.1.1.1.1 snap.1.1.1.2
      snap.2.1 (incoming snap.2.2))
    (fun _ z => ¬CompletenessError.KilledMass.Good z.2)
    (fun _ z => ¬CompletenessError.KilledMass.Good z.2.1) ?_
  intro snap
  have hHonest := map_forget_monitoredWithAux CanonicalSpongeState.capacitySegment
    ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩
    (honestSource δ P snap.1.1.1.1 snap.1.1.1.2) snap.2.1 (incoming snap.2.2)
  have h := congrArg (fun d => Pr{let z ← d}[¬CompletenessError.KilledMass.Good z.2]) hHonest
  simpa only [prEvent_map, monitoredHonest, honestSource] using h.symm

/-- Carrying the prefix flag recovers the existing full-core capacity monitor. -/
theorem map_splitCoreWithFlag_id {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    (fun z => ((z.1.1.2, z.2.1), z.2.2)) <$>
        splitCoreWithFlag id δ P adversary hashTable =
      TaggedCapacity.monitoredCore δ P adversary hashTable := by
  simp only [splitCoreWithFlag, monitoredPrefix, monitoredHonest, publicSource, honestSource,
    TaggedCapacity.monitoredCore, TaggedGame.core, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, map_bind, map_pure, id_eq]

/-- The carried-flag capacity estimate charges the complete prefix and honest computation. -/
theorem prEvent_splitCoreWithFlag_id_capacity_le {admissible : StmtIn → WitIn → Prop}
    (δ : ℕ) (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    {prefixBudget : ℕ} (hPrefix : IsQueryBoundP adversary.choose
      (fun q => TaggedGame.publicPermutationQuery q = true) prefixBudget) :
    Pr{let z ← splitCoreWithFlag id δ P adversary hashTable}[z.2.2.2 = true] ≤
      ((TaggedCapacity.budget (pSpec := pSpec) (U := U) prefixBudget δ) ^ 2 : ℕ) /
        (Fintype.card U : ENNReal) ^ (SpongeSize.C U) := by
  have heq := congrArg (fun d => Pr{let z ← d}[z.2.2 = true])
    (map_splitCoreWithFlag_id δ P adversary hashTable)
  simp only [prEvent_map] at heq
  exact (heq.trans_le
    (TaggedCapacity.prEvent_monitoredCore_le δ P adversary hashTable hPrefix)).trans
      (min_le_right _ _)

section

variable [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- If every verifier message length is zero, the actual eager hybrid has no bad table at all.
This includes protocols with no verifier messages and needs no query budget or round-separation
hypothesis: every recorded edge is an original-permutation edge and the program stays empty. -/
theorem prEvent_eager_bad_eq_zero_of_all_zero {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (hzero : ∀ j : pSpec.ChallengeIdx, verifierMessageSize j = 0) :
    Pr{let z ← eagerHybridWithAux (TaggedGame.auxiliaryImpl hashTable)
        (TaggedGame.core δ P adversary)}[¬CompletenessError.KilledMass.Good z.1.2] = 0 := by
  rw [EagerProgramming.probEvent_eagerHybridWithAux
    (TaggedGame.auxiliaryImpl hashTable) (TaggedGame.core δ P adversary)
    (fun z => ¬CompletenessError.KilledMass.Good z.2)]
  refine le_antisymm ((prEvent_mono_of_support _ _ (fun _ => False) fun z hz hbad => ?_).trans
    (prEvent_false _).le) zero_le
  have ht : Nonempty (Extensions (emptyTables (α := CanonicalSpongeState U)).original) :=
    ⟨⟨Equiv.refl _, by simp [emptyTables]⟩⟩
  obtain ⟨hcompat, hprogram⟩ := hybridWithAux_support_no_program
    ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩ (TaggedGame.core δ P adversary)
    emptyTables ht (core_no_program δ P adversary hzero) z hz
  apply hbad
  refine ⟨hcompat, ?_⟩
  rw [hprogram]
  exact ⟨by simp [emptyTables], by simp [emptyTables], by simp [emptyTables],
    by simp [emptyTables]⟩

end

/-- Every supported bad final table is covered by a capacity hit or the first-positive
salt event. A false final flag forces the selected incoming flag to be false. -/
theorem splitCoreWithFlag_bad_implies_union {admissible : StmtIn → WitIn → Prop}
    (incoming : Bool → Bool) (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (j : pSpec.ChallengeIdx) (hFirst : SaltAvoidance.FirstPositiveVerifierMessage (U := U) j)
    {prefixBudget : ℕ} (hPrefix : IsQueryBoundP adversary.choose
      (fun q => TaggedGame.publicPermutationQuery q = true) prefixBudget)
    (z) (hz : z ∈ support (splitCoreWithFlag incoming δ P adversary hashTable))
    (hBad : ¬CompletenessError.KilledMass.Good z.2.2.1) :
    z.2.2.2 = true ∨ (incoming z.1.2.2 = false ∧
      SaltEventProbability.OutputSaltHit z.1.2.1.original (hashTable z.1.1.1.1.1)
        j.1.castSucc z.2.1) := by
  classical
  by_cases hcap : z.2.2.2 = true
  · exact Or.inl hcap
  have hfalse : z.2.2.2 = false := by simpa only [Bool.not_eq_true] using hcap
  obtain ⟨hPrefixRun, hHonestRun⟩ :=
    (mem_support_splitCoreWithFlag_iff incoming δ P adversary hashTable z).mp hz
  obtain ⟨hCompat, hEmpty, _⟩ :=
    monitoredPrefix_support hashTable adversary.choose hPrefix z.1 hPrefixRun
  have hIncoming := (monitoredWithAux_support_forest CanonicalSpongeState.capacitySegment
    SaltAbsorption.rateList ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩
    (honestSource δ P z.1.1.1.1.1 z.1.1.1.1.2) z.1.2.1 hCompat (incoming z.1.2.2) z.2
    hHonestRun hfalse).1
  refine Or.inr ⟨hIncoming, ?_⟩
  by_contra hNoSalt
  exact hBad (monitoredHonest_good_of_no_salt hashTable δ P z.1.1.1.1.1 z.1.1.1.1.2
    j hFirst z.1.2.1 hCompat hEmpty (incoming z.1.2.2) z.2 hHonestRun hfalse hNoSalt)

/-- Bounds for the two events of the same split execution give a single capped union bound.
The replay premise is a global event bound; it need not hold conditionally at each snapshot. -/
theorem prEvent_eager_bad_le_of_split_bounds
    {admissible : StmtIn → WitIn → Prop} (incoming : Bool → Bool) (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    {prefixBudget : ℕ} (hPrefix : IsQueryBoundP adversary.choose
      (fun q => TaggedGame.publicPermutationQuery q = true) prefixBudget)
    (replayError capacityError : ENNReal)
    (hCapacity : Pr{let z ← splitCoreWithFlag incoming δ P adversary hashTable}[z.2.2.2 = true]
      ≤ capacityError)
    (hReplay : ∀ j : pSpec.ChallengeIdx,
      SaltAvoidance.FirstPositiveVerifierMessage (U := U) j →
      Pr{let z ← splitCoreWithFlag incoming δ P adversary hashTable}[
        incoming z.1.2.2 = false ∧ SaltEventProbability.OutputSaltHit z.1.2.1.original
          (hashTable z.1.1.1.1.1) j.1.castSucc z.2.1] ≤ replayError) :
    Pr{let z ← eagerHybridWithAux (TaggedGame.auxiliaryImpl hashTable)
        (TaggedGame.core δ P adversary)}[¬CompletenessError.KilledMass.Good z.1.2] ≤
      min 1 (replayError + capacityError) := by
  rcases firstPositiveVerifierMessage_or_zero (pSpec := pSpec) (U := U) with ⟨j, hj⟩ | hzero
  · rw [prEvent_eager_bad_eq_splitWithFlag incoming]
    refine (prEvent_mono_of_support _ _ _
      (splitCoreWithFlag_bad_implies_union incoming δ P adversary hashTable j hj hPrefix)).trans ?_
    apply le_min (prEvent_le_one _)
    exact ((prEvent_or_le _ _ _).trans (add_le_add hCapacity (hReplay j hj))).trans_eq
      (add_comm _ _)
  · rw [prEvent_eager_bad_eq_zero_of_all_zero δ P adversary hashTable hzero]
    exact zero_le

/-- Conditional replay laws and a capacity estimate compose once through the actual prefix.
The local replay law is required only at supported snapshots with a false incoming flag,
and for permutations extending that exact snapshot. No conditional independence is assumed.
Identity incoming flags admit forest salt or first-message counting; resetting the flag admits
honest-only collision charging and the first-block salt estimate. -/
theorem prEvent_eager_bad_le_of_conditional_replay
    {admissible : StmtIn → WitIn → Prop} (incoming : Bool → Bool) (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    {prefixBudget : ℕ} (hPrefix : IsQueryBoundP adversary.choose
      (fun q => TaggedGame.publicPermutationQuery q = true) prefixBudget)
    (replayError capacityError : ENNReal)
    (hCapacity : Pr{let z ← splitCoreWithFlag incoming δ P adversary hashTable}[z.2.2.2 = true]
      ≤ capacityError)
    (hReplay : ∀ j : pSpec.ChallengeIdx,
      SaltAvoidance.FirstPositiveVerifierMessage (U := U) j →
      ∀ snap ∈ support (monitoredPrefix hashTable adversary.choose),
      incoming snap.2.2 = false → ∀ p : Extensions snap.2.1.original,
      Pr{let result ← (simulateQ (TaggedHybrid.iidImpl
        (duplexSpongeOracleQueryImpl (hashTable, p.1)))
        (TaggedExecution.prover δ P snap.1.1.1.1 snap.1.1.1.2))}[
          SaltEventProbability.OutputSaltHit snap.2.1.original (hashTable snap.1.1.1.1)
            j.1.castSucc result] ≤ replayError) :
    Pr{let z ← eagerHybridWithAux (TaggedGame.auxiliaryImpl hashTable)
        (TaggedGame.core δ P adversary)}[¬CompletenessError.KilledMass.Good z.1.2] ≤
      min 1 (replayError + capacityError) := by
  classical
  apply prEvent_eager_bad_le_of_split_bounds incoming δ P adversary hashTable hPrefix
    replayError capacityError hCapacity
  intro j hj
  unfold splitCoreWithFlag
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun snap hsnap => ?_
  simp only [prEvent_norm]
  by_cases hin : incoming snap.2.2 = false
  · simp only [hin, true_and]
    have ht := (monitoredPrefix_support hashTable adversary.choose hPrefix snap hsnap).1
    rw [prEvent_monitoredHonest_eq_conditional _ _ _ _ _ _ ht]
    exact prEvent_bind_le_of_forall_le _ _ _ (hReplay j hj snap hsnap hin)
  · have hintrue : incoming snap.2.2 = true := by simpa only [Bool.not_eq_false] using hin
    simp only [hintrue, Bool.true_eq_false, false_and]
    exact (prEvent_false _).trans_le zero_le

variable [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]

/-- Quantitative bad-table bound for the actual eager hybrid at every fixed hash table.
The only operational budget is the adversary's actual first-stage permutation-query count.
The fixed protocol has either a first positive verifier message, handled by the actual compiler
inclusion and a single event union, or no programming calls at all. No bad-event, uniformity,
conditional-completion, or totality hypothesis is left to the caller. -/
theorem prEvent_eager_bad_le {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (hnd : NondegenerateRounds pSpec) {prefixBudget : ℕ}
    (hPrefix : IsQueryBoundP adversary.choose
      (fun q => TaggedGame.publicPermutationQuery q = true) prefixBudget) :
    Pr{let z ← eagerHybridWithAux (TaggedGame.auxiliaryImpl hashTable)
        (TaggedGame.core δ P adversary)}[¬CompletenessError.KilledMass.Good z.1.2] ≤
      min 1 ((prefixBudget : ENNReal) / (Fintype.card U : ENNReal) ^ δ +
        ((TaggedCapacity.budget (pSpec := pSpec) (U := U) prefixBudget δ) ^ 2 : ℕ) /
          (Fintype.card U : ENNReal) ^ (SpongeSize.C U)) := by
  apply prEvent_eager_bad_le_of_conditional_replay id δ P adversary hashTable hPrefix
    ((prefixBudget : ENNReal) / (Fintype.card U : ENNReal) ^ δ) _
    (prEvent_splitCoreWithFlag_id_capacity_le δ P adversary hashTable hPrefix)
  intro j _ snap hsnap hfalse p
  obtain ⟨_, _, hlength⟩ := monitoredPrefix_support hashTable adversary.choose hPrefix snap hsnap
  have hforest := monitoredPrefix_support_forest hashTable adversary.choose snap hsnap hfalse
  exact (SaltEventProbability.prEvent_tagged_prover_outputSaltHit_le snap.2.1.original hforest
    (hashTable snap.1.1.1.1) j.1.castSucc P (duplexSpongeOracleQueryImpl (hashTable, p.1))
    δ snap.1.1.1.1 snap.1.1.1.2 hnd).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr hlength) _)

end DuplexSpongeFS.ZeroKnowledge.HybridBadProbability
