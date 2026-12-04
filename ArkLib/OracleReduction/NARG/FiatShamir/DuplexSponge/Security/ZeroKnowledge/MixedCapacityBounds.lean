/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import PolyFun.Control.Monad.Support.Instances
public import VCVio.EvalDist.EvalDistEq

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Permutation.CapacityBounds
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.SaltForest
public import ArkLib.Security.PermutationProgramming.FreshAnswers
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import ArkLib.Security.PermutationProgramming.KilledProgramming

/-!
# Capacity-hit budget for the actual mixed hybrid oracle

Normal answers use the original permutation table, in either direction; every special answer
is a fresh unrestricted uniform state. A passive monitor records capacity hits without killing
or changing the execution. Known normal answers are exempt from the fresh-answer test.

The resulting bound counts normal and special calls but not auxiliary calls. It does not assert
that arbitrary source programs maintain fresh programming inputs: the honest compiler's
capacity-chain and salt-avoidance argument is a separate deterministic obligation.

Transitions are `OptionT ProbComp` computations (the original-table hybrid may discard mass on
an incompatible table), and the monitor's bad-flag probability is a native event.
-/

@[expose] public section

noncomputable section

open OracleSpec OracleComp MeasureTheory

namespace DuplexSpongeFS.ZeroKnowledge.MixedCapacityBounds

open PermutationConditioning RandomPermutation CapacityExposure SaltForest
open DuplexSpongeFS.CapacityBounds (probEvent_uniform_capacity_eq
  probEvent_uniformUnusedOutputs_capacity_le probEvent_uniformUnusedInputs_capacity_le)
open AnswerDomination
open OracleComp.PermutationProgramming.KilledProgramming

variable {State Rate Capacity : Type} [Fintype State] [DecidableEq State] [SampleableType State]

/-- The state supplied by a forward or inverse query. -/
def queryState : (permutationOracle State).Domain → State
  | .inl x => x
  | .inr y => y

/-- The state returned in either query direction. -/
def answerState (q : (permutationOracle State).Domain) :
    (permutationOracle State).Range q → State :=
  match q with
  | .inl _ => id
  | .inr _ => id

/-- A bad capacity answer either equals the current query capacity or occurs at an earlier
endpoint. These sufficient bad events do not characterize programming failure.

This is the paper's capacity-collision event `E_squeeze` for one call ([CO25, Claims 7.6
and 7.8]): the answer is fresh or programmed, and its capacity equals that of its input or of an
earlier endpoint. -/
def CapacityHit (capacity : State → Capacity) (t : Tables State)
    (known answer : State) : Prop :=
  ¬(capacity known ≠ capacity answer ∧ CapacityFresh t.combined capacity (capacity answer))

/-- Test fresh normal answers and every special iid answer. Replayed original-table edges
are exempt even if their endpoint capacities are already present. -/
def BadStep (capacity : State → Capacity) (t : Tables State) (q : (source State).Domain) :
    (source State).Range q → Prop :=
  match q with
  | .inl q => fun a => edge q a ∉ t.original ∧
      CapacityHit capacity t (queryState q) (answerState q a)
  | .inr x => fun y => CapacityHit capacity t x y

/-- A passive cumulative monitor of the actual hybrid. It never freezes or rejects a run. -/
def monitoredImpl (capacity : State → Capacity) :
    QueryImpl (source State) (StateT (Tables State × Bool) (OptionT ProbComp)) := by
  classical
  exact ⟨fun q => StateT.mk fun t => do
    let z ← (hybridImpl q).run t.1
    pure (z.1, (z.2, t.2 || decide (BadStep capacity t.1 q z.1)))⟩

omit [SampleableType State] in
/-- The original-table hybrid normal call has its concrete answer law and chronological update. -/
theorem hybridNormal_eq_answerLaw (t : Tables State)
    (ht : Nonempty (Extensions t.original)) (q : (permutationOracle State).Domain) :
    hybridNormal t q = (liftM ((fun a => (a, t.recordNormal q a)) <$>
      answerLaw t.original ht q) : OptionT ProbComp _) := by
  simp only [hybridNormal, ht, dite_true, Subdistribution.gate_true]

omit [Fintype State] [DecidableEq State] in
/-- The special call really is an iid full-state draw, regardless of its source or old program. -/
theorem hybridProgram_eq_uniform (t : Tables State) (x : State) :
    hybridProgram t x = (liftM ((fun y => (y, t.recordProgram x y)) <$> ($ᵗ State)) :
      OptionT ProbComp _) := Subdistribution.gate_true _ _

omit [SampleableType State] in
/-- The normal-answer marginal equals the existing lazy permutation oracle's marginal. -/
theorem map_fst_lazyImpl_eq_answerLaw (t : Trace State) (q : (permutationOracle State).Domain) :
    Prod.fst <$> (lazyImpl q).run t = answerLaw t.edges t.compatible q := by
  rw [answerLaw_eq_uniformExtensions]
  change Prod.fst <$> ((fun p => (reply p.1 q, record t q p)) <$>
    uniformExtensions t.edges t.compatible) = _
  rw [Functor.map_map]

variable [Finite Rate] [Fintype Capacity]

omit [Fintype State] [DecidableEq State] [SampleableType State] [Fintype Capacity] in
private theorem capacityHit_iff_mem (capacity : State → Capacity) (t : Tables State)
    (known answer : State) [DecidableEq Capacity] :
    CapacityHit capacity t known answer ↔
      capacity answer ∈ forbiddenCapacities t.combined capacity known := by
  rw [CapacityHit, ← notMem_forbiddenCapacities_iff, not_not]

/-- Each fresh answer pays for at most two capacities per previous call and the query
capacity. Removing already-used endpoints cannot increase this event's probability. -/
theorem probEvent_hybridImpl_badStep_le [Nonempty Rate]
    (split : State ≃ Rate × Capacity) (t : Tables State)
    (ht : Nonempty (Extensions t.original)) (q : (source State).Domain)
    (K : ℕ) (hlen : t.combined.length < K) :
    Pr{let z ← (hybridImpl q).run t}[BadStep (fun s => (split s).2) t q z.1] ≤
      ((2 * K - 1 : ℕ) : ENNReal) / Fintype.card Capacity := by
  classical
  cases q with
  | inl q =>
    change Pr{let z ← hybridNormal t q}[BadStep (fun s => (split s).2) t (.inl q) z.1] ≤ _
    rw [hybridNormal_eq_answerLaw t ht q,
      show ∀ mx : ProbComp ((permutationOracle State).Range q × Tables State),
        (liftM mx : OptionT ProbComp _) = OptionT.lift mx from fun _ => rfl,
      OptionT.prEvent_lift, prEvent_map]
    by_cases hknown : ∃ a, edge q a ∈ t.original
    · obtain ⟨a, ha⟩ := hknown
      rw [(evalDistEq_iff_evalDist_eq.mpr
          (answerLaw_eq_pure_of_recorded t.original ht q a ha)).prEvent_eq,
        prEvent_eq_zero_of_forall_mem_support]
      · exact zero_le
      · intro a' ha'
        rw [support_pure, Set.mem_singleton_iff] at ha'
        subst ha'
        simp only [BadStep, ha, not_true_eq_false, false_and, not_false_eq_true]
    · have hupper : Pr{let a ← answerLaw t.original ht q}[
            BadStep (fun s => (split s).2) t (.inl q) a] ≤
          Pr{let a ← answerLaw t.original ht q}[(split (answerState q a)).2 ∈
            forbiddenCapacities t.combined (fun s => (split s).2) (queryState q)] :=
        prEvent_mono _ _ _ fun a ha => (capacityHit_iff_mem _ _ _ _).mp ha.2
      refine hupper.trans ?_
      rw [← map_fst_lazyImpl_eq_answerLaw ⟨t.original, ht⟩ q, prEvent_map]
      cases q with
      | inl x =>
        let fresh : UnusedInputs t.original := ⟨x, by
          intro e he hx
          exact hknown ⟨e.2, by simpa only [edge, hx, Prod.mk.eta] using he⟩⟩
        rw [(evalDistEq_iff_evalDist_eq.mpr
            (lazyImpl_forward_fresh ⟨t.original, ht⟩ fresh)).prEvent_eq,
          prEvent_map]
        refine (probEvent_uniformUnusedOutputs_capacity_le split t.original fresh ht
          (forbiddenCapacities t.combined (fun s => (split s).2) x) ?_).trans ?_
        · intro e he
          apply Finset.mem_insert_of_mem
          exact mem_endpointCapacities.mpr ⟨e, List.mem_append_left _ he,
            Or.inr rfl⟩
        · exact ENNReal.div_le_div_right (Nat.cast_le.mpr
            ((card_forbiddenCapacities_le _ _ _).trans (by omega))) _
      | inr y =>
        let fresh : UnusedOutputs t.original := ⟨y, by
          intro e he hy
          exact hknown ⟨e.1, by simpa only [edge, hy, Prod.mk.eta] using he⟩⟩
        rw [(evalDistEq_iff_evalDist_eq.mpr
            (lazyImpl_inverse_fresh ⟨t.original, ht⟩ fresh)).prEvent_eq,
          prEvent_map]
        refine (probEvent_uniformUnusedInputs_capacity_le split ⟨t.original, ht⟩ fresh
          (forbiddenCapacities t.combined (fun s => (split s).2) y) ?_).trans ?_
        · intro e he
          apply Finset.mem_insert_of_mem
          exact mem_endpointCapacities.mpr ⟨e, List.mem_append_left _ he,
            Or.inl rfl⟩
        · exact ENNReal.div_le_div_right (Nat.cast_le.mpr
            ((card_forbiddenCapacities_le _ _ _).trans (by omega))) _
  | inr x =>
    change Pr{let z ← hybridProgram t x}[BadStep (fun s => (split s).2) t (.inr x) z.1] ≤ _
    rw [hybridProgram_eq_uniform,
      show ∀ mx : ProbComp (State × Tables State),
        (liftM mx : OptionT ProbComp _) = OptionT.lift mx from fun _ => rfl,
      OptionT.prEvent_lift, prEvent_map]
    simp only [BadStep, capacityHit_iff_mem]
    rw [probEvent_uniform_capacity_eq split]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr
      ((card_forbiddenCapacities_le _ _ _).trans (by omega))) _

omit [Finite Rate] [Fintype Capacity] in
/-- A monitored answer always projects to an actual hybrid answer, even after a capacity hit. -/
theorem monitoredImpl_support_base (capacity : State → Capacity) (t : Tables State)
    (b : Bool) (q : (source State).Domain)
    (z : (source State).Range q × Tables State × Bool)
    (hz : z ∈ support ((monitoredImpl capacity q).run (t, b))) :
    (z.1, z.2.1) ∈ support ((hybridImpl q).run t) := by
  classical
  change z ∈ support ((fun a => (a.1, a.2, b || decide (BadStep capacity t q a.1))) <$>
    (hybridImpl q).run t) at hz
  rw [support_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact ha

omit [SampleableType State] [Finite Rate] [Fintype Capacity] in
/-- A supported normal answer records precisely its chronological normal edge. -/
theorem hybridNormal_support_state (t : Tables State) (ht : Nonempty (Extensions t.original))
    (q : (permutationOracle State).Domain) (z : (permutationOracle State).Range q × Tables State)
    (hz : z ∈ support (hybridNormal t q)) : z.2 = t.recordNormal q z.1 := by
  simp only [hybridNormal, ht, dite_true] at hz
  exact (Subdistribution.gate_state_of_mem_support _ _ _ _ hz).symm

omit [Fintype State] [DecidableEq State] [Finite Rate] [Fintype Capacity] in
/-- A supported special answer records precisely its chronological programmed edge. -/
theorem hybridProgram_support_state (t : Tables State) (x : State) (z : State × Tables State)
    (hz : z ∈ support (hybridProgram t x)) : z.2 = t.recordProgram x z.1 :=
  (Subdistribution.gate_state_of_mem_support _ _ _ _ hz).symm

omit [Finite Rate] [Fintype Capacity] in
/-- A false monitored flag implies both a previously false flag and a safe current capacity
answer. The underlying answer is in the support of the unchanged hybrid transition. -/
theorem monitoredImpl_support_not_bad (capacity : State → Capacity) (t : Tables State)
    (b : Bool) (q : (source State).Domain)
    (z : (source State).Range q × Tables State × Bool)
    (hz : z ∈ support ((monitoredImpl capacity q).run (t, b))) (hfalse : z.2.2 = false) :
    b = false ∧ ¬BadStep capacity t q z.1 ∧
      (z.1, z.2.1) ∈ support ((hybridImpl q).run t) := by
  classical
  change z ∈ support ((fun a => (a.1, a.2, b || decide (BadStep capacity t q a.1))) <$>
    (hybridImpl q).run t) at hz
  rw [support_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  have hb := Bool.or_eq_false_iff.mp hfalse
  exact ⟨hb.1, decide_eq_false_iff_not.mp hb.2, ha⟩

omit [Fintype State] [DecidableEq State] [SampleableType State] [Finite Rate] [Fintype Capacity] in
/-- A normal capacity-safe answer preserves the original-table forest. Inverse and repeated
queries are included; programmed edges only enlarge the forbidden set. -/
theorem normal_not_bad_preserves_forest {Label : Type} (capacity : State → Capacity)
    (rate : State → List Label) (t : Tables State) (q : (permutationOracle State).Domain)
    (a : (permutationOracle State).Range q)
    (hforest : CapacityForest t.original capacity rate)
    (hgood : ¬BadStep capacity t (.inl q) a) :
    CapacityForest (t.recordNormal q a).original capacity rate := by
  classical
  have hc : CapacityForest (edge q a :: t.original) capacity rate := by
    by_cases hknown : edge q a ∈ t.original
    · exact hforest.cons_of_mem hknown
    · have hs : capacity (queryState q) ≠ capacity (answerState q a) ∧
          CapacityFresh t.combined capacity (capacity (answerState q a)) :=
        not_not.mp (fun h => hgood ⟨hknown, h⟩)
      have hfresh : CapacityFresh t.original capacity (capacity (answerState q a)) :=
        fun e he => hs.2 e (List.mem_append_left _ he)
      cases q with
      | inl x => exact hforest.cons x a hs.1 (Or.inr hfresh)
      | inr y => exact hforest.cons a y hs.1.symm (Or.inl hfresh)
  apply hc.of_subset
  intro e he
  simp only [Tables.recordNormal, List.mem_append, List.mem_singleton] at he
  exact he.elim (List.mem_cons_of_mem _) (fun h => h ▸ List.mem_cons_self ..)

omit [Finite Rate] [Fintype Capacity] in
/-- Every reachable hybrid step preserves original-table compatibility and adds exactly one
edge to the two tables together, including replayed normal edges. -/
theorem hybridImpl_support_invariants (t : Tables State)
    (ht : Nonempty (Extensions t.original)) (q : (source State).Domain)
    (z : (source State).Range q × Tables State)
    (hz : z ∈ support ((hybridImpl q).run t)) :
    Nonempty (Extensions z.2.original) ∧ z.2.combined.length = t.combined.length + 1 := by
  classical
  cases q with
  | inl q =>
    change z ∈ support (hybridNormal t q) at hz
    rw [hybridNormal_eq_answerLaw t ht q] at hz
    replace hz := MonadAttach.support_liftM_subset (m := ProbComp) (n := OptionT ProbComp) _ hz
    rw [support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    rw [answerLaw_eq_uniformExtensions, support_map] at ha
    obtain ⟨p, _, rfl⟩ := ha
    refine ⟨⟨DualTable.recordExtension t.original p _
      ((reply_eq_iff p.1 q _).mp rfl)⟩, ?_⟩
    simp only [Tables.recordNormal, Tables.combined, List.length_append,
      List.length_singleton]
    omega
  | inr x =>
    change z ∈ support (hybridProgram t x) at hz
    rw [hybridProgram_eq_uniform] at hz
    replace hz := MonadAttach.support_liftM_subset (m := ProbComp) (n := OptionT ProbComp) _ hz
    rw [support_map] at hz
    obtain ⟨y, _, rfl⟩ := hz
    refine ⟨ht, ?_⟩
    simp only [Tables.recordProgram, Tables.combined, List.length_append,
      List.length_singleton, Nat.add_assoc]

section Auxiliary

variable {ι : Type} {spec : OracleSpec ι}

omit [Finite Rate] [Fintype Capacity] in
/-- Auxiliary-first monitor: auxiliary calls change neither tables nor the accumulated flag. -/
def monitoredWithAux (capacity : State → Capacity) (aux : QueryImpl spec (OptionT ProbComp)) :
    QueryImpl (spec + source State) (StateT (Tables State × Bool) (OptionT ProbComp)) where
  toFun
  | .inl q => StateT.mk fun t => (fun a => (a, t)) <$> aux q
  | .inr q => monitoredImpl capacity q

omit [Finite Rate] [Fintype Capacity] in
/-- Forgetting the passive flag recovers the actual hybrid execution exactly, for arbitrary
adaptive source computations and auxiliary handlers. -/
theorem map_forget_monitoredWithAux (capacity : State → Capacity)
    (aux : QueryImpl spec (OptionT ProbComp))
    {β : Type} (oa : OracleComp (spec + source State) β) (t : Tables State) (b : Bool) :
    (fun z => (z.1, z.2.1)) <$> (simulateQ (monitoredWithAux capacity aux) oa).run (t, b) =
      (simulateQ (withAux aux hybridImpl) oa).run t := by
  classical
  apply map_run_simulateQ_eq_of_query_map_eq
    (monitoredWithAux capacity aux) (withAux aux hybridImpl) Prod.fst
  intro q s
  cases q <;> simp [monitoredWithAux, withAux, monitoredImpl, Prod.map]

omit [Fintype State] [DecidableEq State] [SampleableType State] [Finite Rate] [Fintype Capacity] in
/-- Count both normal permutation calls and special iid calls, but not auxiliary queries. -/
def isSampleQuery : (ι ⊕ ((State ⊕ State) ⊕ State)) → Bool
  | .inl _ => false
  | .inr _ => true

omit [Finite Rate] [Fintype Capacity] in
/-- With no monitored hit, the original-table capacity forest is preserved on every supported
execution. Thus one monitor can cover the adversarial prefix forest and later mixed endpoints. -/
theorem monitoredWithAux_support_forest {Label : Type} (capacity : State → Capacity)
    (rate : State → List Label) (aux : QueryImpl spec (OptionT ProbComp)) {β : Type}
    (oa : OracleComp (spec + source State) β) (t : Tables State)
    (ht : Nonempty (Extensions t.original)) (b : Bool) (z : β × Tables State × Bool)
    (hz : z ∈ support ((simulateQ (monitoredWithAux capacity aux) oa).run (t, b)))
    (hfalse : z.2.2 = false) :
    b = false ∧ (CapacityForest t.original capacity rate →
      CapacityForest z.2.1.original capacity rate) := by
  have h := simulateQ_run_preservesInv (monitoredWithAux capacity aux)
    (fun s => Nonempty (Extensions s.1.original) ∧ (s.2 = false → b = false ∧
      (CapacityForest t.original capacity rate → CapacityForest s.1.original capacity rate)))
    ?_ oa (t, b) ⟨ht, fun hb => ⟨hb, id⟩⟩ _ hz
  · exact h.2 hfalse
  · intro q state hs next hnext
    cases q with
    | inl q =>
      change next ∈ support ((fun a => (a, state)) <$> aux q) at hnext
      rw [support_map] at hnext
      obtain ⟨_, _, rfl⟩ := hnext
      exact hs
    | inr q =>
      have hbase := monitoredImpl_support_base capacity state.1 state.2 q next hnext
      refine ⟨(hybridImpl_support_invariants state.1 hs.1 q _ hbase).1, ?_⟩
      intro hfalse
      obtain ⟨hOld, hgood, _⟩ :=
        monitoredImpl_support_not_bad capacity state.1 state.2 q next hnext hfalse
      obtain ⟨hb, hforest⟩ := hs.2 hOld
      refine ⟨hb, fun hf => ?_⟩
      cases q with
      | inl q =>
        have he : next.2.1 = state.1.recordNormal q next.1 :=
          hybridNormal_support_state state.1 hs.1 q _ hbase
        exact he.symm ▸ normal_not_bad_preserves_forest capacity rate state.1 q next.1
          (hforest hf) hgood
      | inr x =>
        have he : next.2.1 = state.1.recordProgram x next.1 :=
          hybridProgram_support_state state.1 x _ hbase
        exact he.symm ▸ hforest hf

/-- Charge each call against its chronological table length, rather than the final length.
The numerator sums 2(K-n)+1, ..., 2K-1 over at most n monitored calls. -/
theorem probEvent_monitoredWithAux_le [Nonempty Rate]
    (aux : QueryImpl spec (OptionT ProbComp)) {β : Type}
    (split : State ≃ Rate × Capacity) (oa : OracleComp (spec + source State) β)
    (t : Tables State) (ht : Nonempty (Extensions t.original)) (K n : ℕ)
    (hBound : IsQueryBoundP oa (fun q => isSampleQuery q = true) n)
    (hLen : t.combined.length + n ≤ K) :
    Pr{let z ← (simulateQ (monitoredWithAux (fun s => (split s).2) aux) oa).run (t, false)}[
      z.2.2 = true] ≤
      ((n * (2 * K - n) : ℕ) : ENNReal) / Fintype.card Capacity := by
  classical
  induction oa using OracleComp.inductionOn generalizing t n with
  | pure b =>
    change Pr{let z ← (pure (b, t, false) : OptionT ProbComp _)}[z.2.2 = true] ≤ _
    rw [OptionT.prEvent_eq_run]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun o ho => ?_).trans_le zero_le
    simp only [OptionT.run_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    simp only [Option.elim_some, Bool.false_eq_true, not_false_eq_true]
  | query_bind q f ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases q with
    | inl q =>
      have hf : ∀ r, IsQueryBoundP (f r) (fun q => isSampleQuery q = true) n := by
        have h := (isQueryBoundP_query_bind_iff
          (p := fun q => isSampleQuery q = true) (.inl q) f n).mp hBound
        simp only [isSampleQuery, Bool.false_eq_true, not_false_eq_true,
          true_or, ite_false, true_and] at h
        exact h
      change Pr{let z ← ((fun a => (a, t, false)) <$> aux q) >>=
          (fun z => (simulateQ (monitoredWithAux (fun s => (split s).2) aux)
            (f z.1)).run z.2)}[z.2.2 = true] ≤ _
      rw [bind_map_left]
      exact prEvent_bind_le_of_forall_le _ _ _ fun r => ih r t ht n (hf r) hLen
    | inr q =>
      have hf : 0 < n ∧ ∀ r,
          IsQueryBoundP (f r) (fun q => isSampleQuery q = true) (n - 1) := by
        have h := (isQueryBoundP_query_bind_iff
          (p := fun q => isSampleQuery q = true) (.inr q) f n).mp hBound
        simp only [isSampleQuery, not_true_eq_false, false_or, ite_true] at h
        exact h
      change Pr{let z ← (do
          let z ← (hybridImpl q).run t
          pure (z.1, z.2, false || decide (BadStep (fun s => (split s).2) t q z.1))) >>=
            (fun z => (simulateQ (monitoredWithAux (fun s => (split s).2) aux)
              (f z.1)).run z.2)}[z.2.2 = true] ≤ _
      have hb := prEvent_bind_le_prEvent_add_of_support ((hybridImpl q).run t)
        (fun z => (simulateQ (monitoredWithAux (fun s => (split s).2) aux)
          (f z.1)).run (z.2, decide (BadStep (fun s => (split s).2) t q z.1)))
        (fun z => BadStep (fun s => (split s).2) t q z.1) (fun z => z.2.2 = true)
        (by
          intro z hz hgood
          obtain ⟨hcompat, hlength⟩ := hybridImpl_support_invariants t ht q z hz
          simpa only [decide_eq_false hgood] using
            ih z.1 z.2 hcompat (n - 1) (hf.2 z.1) (by omega))
      simp only [bind_assoc, pure_bind, Bool.false_or] at hb ⊢
      refine hb.trans ?_
      have hnK : n ≤ K := by omega
      have hstep := probEvent_hybridImpl_badStep_le split t ht q (K - n + 1) (by omega)
      refine (add_le_add hstep le_rfl).trans_eq ?_
      simp only [div_eq_mul_inv]
      rw [← add_mul, ← Nat.cast_add]
      congr 2
      have hn : n - 1 + 1 = n := by omega
      have hk : K - n + n = K := Nat.sub_add_cancel hnK
      have ha : 2 * K - n + n = 2 * K := Nat.sub_add_cancel (by omega)
      have hb : 2 * K - (n - 1) + (n - 1) = 2 * K :=
        Nat.sub_add_cancel (by omega)
      have hs : 2 * (K - n + 1) - 1 + 1 = 2 * (K - n + 1) := by omega
      nlinarith

end Auxiliary

end DuplexSpongeFS.ZeroKnowledge.MixedCapacityBounds
