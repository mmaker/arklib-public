/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Permutation.KilledProgramming
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Permutation.Subdistribution
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Eager endpoints of the dual-table programming experiment

Normal hybrid queries inspect one fixed base permutation in either direction. Programming
queries draw independent uniform targets and defer all swaps until termination. Real queries,
including programming-tagged queries, inspect one fixed permutation. The endpoint equalities
retain the output, both chronological tables, and the entire final permutation.

The auxiliary-query variants accept arbitrary total `ProbComp` handlers, lifted query-by-query
into `OptionT ProbComp`. Auxiliary calls leave both tables unchanged and do not inspect the
hidden permutation. Their queries, answers, and subsequent tagged queries may be fully adaptive.

No freshness condition is imposed on the hybrid program: conflicting programs keep their
original sequential-swap semantics. These generic oracle equalities do not identify a DSFS
compiler with the tagged source, or estimate the probability of loss of freshness.

The lazy endpoints are `OptionT ProbComp` computations, while the eager endpoints are total
`ProbComp` computations. Endpoint equalities compare the full run laws, failure included, under
the discrete σ-algebra. Totality is the native losslessness event `Pr{let _ ← mx}[True] = 1`.
The uniform eager permutation sampler is an instance argument.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec MeasureTheory

namespace DuplexSpongeFS.ZeroKnowledge.ProgrammingEndpoints

open PermutationConditioning
open CompletenessError.KilledProgramming

variable {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]

/-- Eager hybrid: only normal queries inspect the base permutation; every programming
target is a new independent uniform sample, even when its source or target repeats. -/
def eagerHybridImpl (p : Equiv.Perm α) : QueryImpl (source α) (StateT (Tables α) ProbComp) where
  toFun
  | .inl q => StateT.mk fun t =>
      pure (RandomPermutation.reply p q, t.recordNormal q (RandomPermutation.reply p q))
  | .inr x => StateT.mk fun t =>
      (fun y => (y, t.recordProgram x y)) <$> ($ᵗ α)

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Eager real oracle: both tags inspect the very same permutation. -/
def eagerRealImpl (p : Equiv.Perm α) : QueryImpl (source α) (StateT (Tables α) ProbComp) where
  toFun
  | .inl q => StateT.mk fun t =>
      pure (RandomPermutation.reply p q, t.recordNormal q (RandomPermutation.reply p q))
  | .inr x => StateT.mk fun t => pure (p x, t.recordProgram x (p x))

omit [Fintype α] [DecidableEq α] [SampleableType α] in
private theorem record_original (t : Tables α) (q : (permutationOracle α).Domain)
    (p : Extensions t.original) :
    Nonempty (Extensions (t.recordNormal q (RandomPermutation.reply p.1 q)).original) :=
  ⟨DualTable.recordExtension t.original p _ ((RandomPermutation.reply_eq_iff p.1 q _).mp rfl)⟩

omit [Fintype α] [DecidableEq α] [SampleableType α] in
private theorem record_combined (t : Tables α) (q : (permutationOracle α).Domain)
    (p : Extensions t.combined) :
    Nonempty (Extensions (t.recordNormal q (RandomPermutation.reply p.1 q)).combined) := by
  refine ⟨extensionsEquivOfMemIff (t.combined ++ [_]) _
    (fun e => by simp only [Tables.combined, Tables.recordNormal, List.mem_append,
      List.mem_singleton]; tauto)
    (DualTable.recordExtension t.combined p _ ((RandomPermutation.reply_eq_iff p.1 q _).mp rfl))⟩

omit [Fintype α] [DecidableEq α] [SampleableType α] in
private theorem program_combined (t : Tables α) (x : α) (p : Extensions t.combined) :
    Nonempty (Extensions (t.recordProgram x (p.1 x)).combined) := by
  simpa only [Tables.combined, Tables.recordProgram, List.append_assoc] using
    (⟨DualTable.recordExtension t.combined p (x, p.1 x) rfl⟩ :
      Nonempty (Extensions (t.combined ++ [(x, p.1 x)])))

omit [SampleableType α] in
/-- Full-completion disintegration is insensitive to the position at which the exposed
constraint is recorded. This changes only the constraint representation, never swap order. -/
private theorem bind_observe (trace : List (α × α)) (ht : Nonempty (Extensions trace))
    (q : (permutationOracle α).Domain)
    (next : (permutationOracle α).Range q → List (α × α))
    (hm : ∀ a e, e ∈ next a ↔ e ∈ trace ∨ e = RandomPermutation.edge q a)
    (hn : ∀ p : Extensions trace, Nonempty (Extensions (next (RandomPermutation.reply p.1 q))))
    {β : Type} [MeasurableSpace β]
    (k : (permutationOracle α).Range q → Equiv.Perm α → ProbComp β) :
    𝒟[uniformExtensions trace ht >>= fun p =>
      uniformExtensions (next (RandomPermutation.reply p.1 q)) (hn p) >>=
        fun p' => k (RandomPermutation.reply p.1 q) p'.1] =
      𝒟[uniformExtensions trace ht >>= fun p => k (RandomPermutation.reply p.1 q) p.1] := by
  refine Eq.trans ?_ (DualTable.bind_uniformExtensions_recordNormal ⟨trace, ht⟩ q k)
  refine evalDist_bind_congr _ _ _ fun p => ?_
  have hu := uniformPermutations_congr (next (RandomPermutation.reply p.1 q))
    (DualTable.recordNormal ⟨trace, ht⟩ q p).edges (hn p)
    (DualTable.recordNormal ⟨trace, ht⟩ q p).compatible (by
      intro e
      simpa only [DualTable.recordNormal, List.mem_append, List.mem_singleton] using
        hm (RandomPermutation.reply p.1 q) e)
  simpa only [uniformPermutations, bind_map_left] using
    ((evalDistEq_iff_evalDist_eq.mpr hu).bind_left (k (RandomPermutation.reply p.1 q))).evalDist_eq

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- A lifted total computation has the law of the computation itself. -/
private theorem evalDist_liftM {A : Type} [MeasurableSpace A] (mx : ProbComp A) :
    𝒟[(liftM mx : OptionT ProbComp A)] = 𝒟[mx] :=
  OptionT.evalDist_lift mx

/-- No ordinary or programmed edges are present at the start of either experiment. -/
def emptyTables : Tables α := ⟨[], []⟩

omit [Fintype α] [DecidableEq α] [SampleableType α] in
private theorem empty_compatible : Nonempty (Extensions ([] : List (α × α))) :=
  ⟨⟨Equiv.refl α, by simp⟩⟩

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- A computation whose successful-output law is that of a total computation is lossless. -/
private theorem prEvent_true_of_evalDist_eq {A : Type} {mx : OptionT ProbComp A}
    {my : ProbComp A} (h : (letI : MeasurableSpace A := ⊤; 𝒟[mx] = 𝒟[my])) :
    Pr{let _ ← mx}[True] = 1 := by
  let : MeasurableSpace A := ⊤
  rw [prEvent_true_eq_evalDist_apply_univ, h, ← prEvent_true_eq_evalDist_apply_univ,
    OracleComp.prEvent_true_eq_one]

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Lift a total first draw while comparing continuation laws in the underlying monad. -/
private theorem bind_lift_eq {A B : Type} [MeasurableSpace B]
    (mx : ProbComp A) (f : A → OptionT ProbComp B) (g : A → ProbComp B)
    (h : ∀ a, 𝒟[f a] = 𝒟[g a]) :
    𝒟[(liftM mx : OptionT ProbComp A) >>= f] = 𝒟[mx >>= g] := by
  have hl (a : A) : 𝒟[f a] = 𝒟[(liftM (g a) : OptionT ProbComp B)] :=
    (h a).trans (evalDist_liftM (g a)).symm
  rw [evalDist_bind_congr _ _ _ hl, ← liftM_bind, evalDist_liftM]

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- One source query followed by its continuation, with completion deferred to termination. -/
private theorem finish_query_bind {ι β : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT (Tables α) (OptionT ProbComp)))
    (complete : Tables α → OptionT ProbComp (Equiv.Perm α)) (q : spec.Domain)
    (next : spec.Range q → OracleComp spec β) (t : Tables α) :
    finish impl complete ((liftM (OracleSpec.query q) : OracleComp spec _) >>= next) t =
      (impl q).run t >>= fun z => finish impl complete (next z.1) z.2 := by
  simp only [finish, simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]

section Auxiliary

variable {ι : Type} {aux : OracleSpec ι}

omit [Fintype α] [DecidableEq α] [SampleableType α] in
private theorem withAux_query_inr (auxImpl : QueryImpl aux (OptionT ProbComp))
    (impl : QueryImpl (source α) (StateT (Tables α) (OptionT ProbComp)))
    (q : (source α).Domain) :
    withAux auxImpl impl (.inr q) = impl q := rfl

private theorem hybridImpl_normal_query (q : (permutationOracle α).Domain) :
    hybridImpl (.inl q) = StateT.mk (fun t => hybridNormal t q) := rfl

omit [SampleableType α] in
private theorem realImpl_normal_query (q : (permutationOracle α).Domain) :
    realImpl (.inl q) = StateT.mk (fun t => realNormal t q) := rfl

private theorem hybridImpl_program_query (x : α) :
    hybridImpl (.inr x) = StateT.mk (fun t => hybridProgram t x) := rfl

omit [SampleableType α] in
private theorem realImpl_program_query (x : α) :
    realImpl (.inr x) = StateT.mk (fun t => realProgram t x) := rfl

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Total counterpart of `CompletenessError.KilledProgramming.withAux`.
The fixed auxiliary handler leaves both tables unchanged and is independent of the permutation. -/
def withAuxPMF (auxImpl : QueryImpl aux ProbComp)
    (impl : QueryImpl (source α) (StateT (Tables α) ProbComp)) :
    QueryImpl (aux + source α) (StateT (Tables α) ProbComp) where
  toFun
  | .inl q => StateT.mk fun t => do
      let a ← auxImpl q
      pure (a, t)
  | .inr q => impl q

/-- Eager hybrid completion with the same auxiliary handler as the lazy experiment. -/
def eagerHybridFinishWithAux (auxImpl : QueryImpl aux ProbComp) {β : Type} (p : Equiv.Perm α)
    (oa : OracleComp (aux + source α) β) (t : Tables α) :
    ProbComp ((β × Tables α) × Equiv.Perm α) := do
  let z ← (simulateQ (withAuxPMF auxImpl (eagerHybridImpl p)) oa).run t
  pure (z, install p z.2.programmed)

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Eager real completion with auxiliary calls that do not alter the fixed permutation. -/
def eagerRealFinishWithAux (auxImpl : QueryImpl aux ProbComp) {β : Type} (p : Equiv.Perm α)
    (oa : OracleComp (aux + source α) β) (t : Tables α) :
    ProbComp ((β × Tables α) × Equiv.Perm α) := do
  let z ← (simulateQ (withAuxPMF auxImpl (eagerRealImpl p)) oa).run t
  pure (z, p)

/-- Successful-output form of the hybrid eager/lazy equality with auxiliary queries. -/
private theorem hybrid_finishWithAux_eq_eager_aux (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (oa : OracleComp (aux + source α) β) (t : Tables α)
    (ht : Nonempty (Extensions t.original)) :
    (letI : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
    𝒟[finish (withAux ⟨fun q => liftM (auxImpl q)⟩ hybridImpl) hybridCompletion oa t] =
      𝒟[uniformExtensions t.original ht >>= fun p =>
        eagerHybridFinishWithAux auxImpl p.1 oa t]) := by
  classical
  let : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
  induction oa using OracleComp.inductionOn generalizing t with
  | pure b =>
    simp only [finish, simulateQ_pure, StateT.run_pure, pure_bind, hybridCompletion, ht,
      dite_true, eagerHybridFinishWithAux, uniformPermutations, Functor.map_map]
    rw [bind_pure_comp, ← liftM_map, evalDist_liftM, Functor.map_map, map_eq_bind_pure_comp]
    rfl
  | query_bind q next ih =>
    cases q with
    | inl q =>
      simp only [finish_query_bind, withAux, StateT.run_mk, bind_assoc, pure_bind]
      refine (bind_lift_eq _ _ _ fun a => ih a t ht).trans ?_
      refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
      refine evalDist_bind_congr _ _ _ fun p => ?_
      simp only [eagerHybridFinishWithAux, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        withAuxPMF, StateT.run_mk, bind_assoc, pure_bind]
      rfl
    | inr q =>
      cases q with
      | inl q =>
        simp only [finish_query_bind, withAux_query_inr, hybridImpl_normal_query, StateT.run_mk,
          hybridNormal, ht, dite_true, Subdistribution.gate_true,
          AnswerDomination.answerLaw_eq_uniformExtensions, Functor.map_map,
          liftM_map, bind_map_left]
        refine (bind_lift_eq _ _ _ fun (p : Extensions t.original) =>
          ih (RandomPermutation.reply p.1 q) _ (record_original t q p)).trans ?_
        refine (bind_observe t.original ht q (fun a => (t.recordNormal q a).original)
          (fun a e => by simp [Tables.recordNormal]) (record_original t q)
          (fun a p => eagerHybridFinishWithAux auxImpl p (next a) (t.recordNormal q a))).trans ?_
        refine evalDist_bind_congr _ _ _ fun p => ?_
        simp only [eagerHybridFinishWithAux, simulateQ_bind, simulateQ_spec_query,
          StateT.run_bind, withAuxPMF, eagerHybridImpl, StateT.run_mk, pure_bind]
      | inr x =>
        simp only [finish_query_bind, withAux_query_inr, hybridImpl_program_query, StateT.run_mk,
          hybridProgram, Subdistribution.gate_true, liftM_map, bind_map_left]
        refine (bind_lift_eq ($ᵗ α) _ _ fun (y : α) => ih y (t.recordProgram x y) ht).trans ?_
        refine (OracleComp.evalDist_bind_bind_swap ($ᵗ α) (uniformExtensions t.original ht)
          (fun y p => eagerHybridFinishWithAux auxImpl p.1 (next y) (t.recordProgram x y))).trans ?_
        refine evalDist_bind_congr _ _ _ fun p => ?_
        simp only [eagerHybridFinishWithAux, simulateQ_bind, simulateQ_spec_query,
          StateT.run_bind, withAuxPMF, eagerHybridImpl, StateT.run_mk, bind_map_left, bind_assoc]
        rfl

/-- Exact hybrid eager/lazy equality with arbitrary interleaved total auxiliary queries.
Only the original table constrains the base permutation; the program need not be fresh. The
run laws agree, failure included. -/
theorem hybrid_finishWithAux_eq_eager (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (oa : OracleComp (aux + source α) β) (t : Tables α)
    (ht : Nonempty (Extensions t.original)) :
    (letI : MeasurableSpace (Option ((β × Tables α) × Equiv.Perm α)) := ⊤
    𝒟[(finish (withAux ⟨fun q => liftM (auxImpl q)⟩ hybridImpl) hybridCompletion oa t).run] =
      𝒟[(liftM (uniformExtensions t.original ht >>= fun p =>
        eagerHybridFinishWithAux auxImpl p.1 oa t) : OptionT ProbComp _).run]) := by
  refine OptionT.evalDist_run_eq_of_evalDistEq (evalDistEq_iff_evalDist_eq.mpr ?_)
  let : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
  rw [evalDist_liftM]
  exact hybrid_finishWithAux_eq_eager_aux auxImpl oa t ht

omit [SampleableType α] in
/-- Successful-output form of the real eager/lazy equality with auxiliary queries. -/
private theorem real_finishWithAux_eq_eager_aux (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (oa : OracleComp (aux + source α) β) (t : Tables α)
    (ht : Nonempty (Extensions t.combined)) :
    (letI : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
    𝒟[finish (withAux ⟨fun q => liftM (auxImpl q)⟩ realImpl) realCompletion oa t] =
      𝒟[uniformExtensions t.combined ht >>= fun p =>
        eagerRealFinishWithAux auxImpl p.1 oa t]) := by
  classical
  let : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
  induction oa using OracleComp.inductionOn generalizing t with
  | pure b =>
    simp only [finish, simulateQ_pure, StateT.run_pure, pure_bind, realCompletion, ht,
      dite_true, eagerRealFinishWithAux, uniformPermutations]
    rw [bind_pure_comp, ← liftM_map, evalDist_liftM, Functor.map_map, map_eq_bind_pure_comp]
    rfl
  | query_bind q next ih =>
    cases q with
    | inl q =>
      simp only [finish_query_bind, withAux, StateT.run_mk, bind_assoc, pure_bind]
      refine (bind_lift_eq _ _ _ fun a => ih a t ht).trans ?_
      refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
      refine evalDist_bind_congr _ _ _ fun p => ?_
      simp only [eagerRealFinishWithAux, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        withAuxPMF, StateT.run_mk, bind_assoc, pure_bind]
      rfl
    | inr q =>
      cases q with
      | inl q =>
        simp only [finish_query_bind, withAux_query_inr, realImpl_normal_query, StateT.run_mk,
          realNormal, ht, dite_true, Subdistribution.gate_true,
          AnswerDomination.answerLaw_eq_uniformExtensions, Functor.map_map,
          liftM_map, bind_map_left]
        refine (bind_lift_eq _ _ _ fun (p : Extensions t.combined) =>
          ih (RandomPermutation.reply p.1 q) _ (record_combined t q p)).trans ?_
        refine (bind_observe t.combined ht q (fun a => (t.recordNormal q a).combined)
          (fun a e => by
            simp only [Tables.combined, Tables.recordNormal, List.mem_append, List.mem_singleton]
            tauto) (record_combined t q)
          (fun a p => eagerRealFinishWithAux auxImpl p (next a) (t.recordNormal q a))).trans ?_
        refine evalDist_bind_congr _ _ _ fun p => ?_
        simp only [eagerRealFinishWithAux, simulateQ_bind, simulateQ_spec_query,
          StateT.run_bind, withAuxPMF, eagerRealImpl, StateT.run_mk, pure_bind]
      | inr x =>
        simp only [finish_query_bind, withAux_query_inr, realImpl_program_query, StateT.run_mk,
          realProgram, ht, dite_true, Subdistribution.gate_true,
          AnswerDomination.answerLaw_eq_uniformExtensions, Functor.map_map,
          liftM_map, bind_map_left]
        refine (bind_lift_eq _ _ _ fun (p : Extensions t.combined) =>
          ih (p.1 x) _ (program_combined t x p)).trans ?_
        refine (bind_observe t.combined ht (.inl x) (fun a => (t.recordProgram x a).combined)
          (fun a e => by
            simp only [Tables.combined, Tables.recordProgram, List.mem_append, List.mem_singleton,
              RandomPermutation.edge]
            tauto) (program_combined t x)
          (fun a p => eagerRealFinishWithAux auxImpl p (next a) (t.recordProgram x a))).trans ?_
        refine evalDist_bind_congr _ _ _ fun p => ?_
        simp only [eagerRealFinishWithAux, simulateQ_bind, simulateQ_spec_query,
          StateT.run_bind, withAuxPMF, eagerRealImpl, StateT.run_mk, pure_bind]
        rfl

/-- Eager hybrid with common auxiliary queries and one uniformly sampled base permutation. -/
def eagerHybridWithAux [SampleableType (Equiv.Perm α)] (auxImpl : QueryImpl aux ProbComp)
    {β : Type} (oa : OracleComp (aux + source α) β) :
    ProbComp ((β × Tables α) × Equiv.Perm α) :=
  ($ᵗ (Equiv.Perm α)) >>= fun p => eagerHybridFinishWithAux auxImpl p oa emptyTables

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Eager real experiment with common auxiliary queries and one uniform permutation. -/
def eagerRealWithAux [SampleableType (Equiv.Perm α)] (auxImpl : QueryImpl aux ProbComp)
    {β : Type} (oa : OracleComp (aux + source α) β) :
    ProbComp ((β × Tables α) × Equiv.Perm α) :=
  ($ᵗ (Equiv.Perm α)) >>= fun p => eagerRealFinishWithAux auxImpl p oa emptyTables

/-- Empty-table hybrid endpoint equality with auxiliary queries. The complete joint law
retains all bad programs with their original total swap semantics. -/
theorem hybrid_finishWithAux_empty [SampleableType (Equiv.Perm α)]
    (auxImpl : QueryImpl aux ProbComp) {β : Type} (oa : OracleComp (aux + source α) β) :
    (letI : MeasurableSpace (Option ((β × Tables α) × Equiv.Perm α)) := ⊤
    𝒟[(finish (withAux ⟨fun q => liftM (auxImpl q)⟩ hybridImpl) hybridCompletion oa
      emptyTables).run] =
      𝒟[(liftM (eagerHybridWithAux auxImpl oa) : OptionT ProbComp _).run]) := by
  refine OptionT.evalDist_run_eq_of_evalDistEq (evalDistEq_iff_evalDist_eq.mpr ?_)
  let : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
  rw [evalDist_liftM, hybrid_finishWithAux_eq_eager_aux auxImpl oa emptyTables empty_compatible]
  exact RandomPermutation.uniformExtensions_empty_bind _
    (fun p => eagerHybridFinishWithAux auxImpl p oa emptyTables)

omit [SampleableType α] in
/-- Empty-table real endpoint equality with auxiliary queries, retaining the full permutation. -/
theorem real_finishWithAux_empty [SampleableType (Equiv.Perm α)]
    (auxImpl : QueryImpl aux ProbComp) {β : Type} (oa : OracleComp (aux + source α) β) :
    (letI : MeasurableSpace (Option ((β × Tables α) × Equiv.Perm α)) := ⊤
    𝒟[(finish (withAux ⟨fun q => liftM (auxImpl q)⟩ realImpl) realCompletion oa
      emptyTables).run] =
      𝒟[(liftM (eagerRealWithAux auxImpl oa) : OptionT ProbComp _).run]) := by
  refine OptionT.evalDist_run_eq_of_evalDistEq (evalDistEq_iff_evalDist_eq.mpr ?_)
  let : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
  rw [evalDist_liftM, real_finishWithAux_eq_eager_aux auxImpl oa emptyTables empty_compatible]
  exact RandomPermutation.uniformExtensions_empty_bind _
    (fun p => eagerRealFinishWithAux auxImpl p oa emptyTables)

/-- A total auxiliary handler and compatible original constraints make the hybrid endpoint
total. There is no freshness or compatibility requirement on programmed edges. -/
theorem hybrid_finishWithAux_neverFail (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (oa : OracleComp (aux + source α) β) (t : Tables α)
    (ht : Nonempty (Extensions t.original)) :
    Pr{let _ ← (finish (withAux ⟨fun q => liftM (auxImpl q)⟩ hybridImpl)
      hybridCompletion oa t)}[True] = 1 :=
  prEvent_true_of_evalDist_eq (hybrid_finishWithAux_eq_eager_aux auxImpl oa t ht)

/-- Totality premise for `CompletenessError.KilledMass.tvDist_finishWithAux_le_bad`. Arbitrary
total auxiliary queries cannot introduce failure into a compatible-original hybrid prefix. -/
theorem hybrid_prefixWithAux_neverFail (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (oa : OracleComp (aux + source α) β) (t : Tables α)
    (ht : Nonempty (Extensions t.original)) :
    Pr{let _ ← (simulateQ (withAux ⟨fun q => liftM (auxImpl q)⟩ hybridImpl) oa).run t}[
      True] = 1 :=
  le_antisymm (prEvent_le_one _) ((hybrid_finishWithAux_neverFail auxImpl oa t ht).symm.le.trans
    (prEvent_true_bind_le _ _))

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Stateless real answers: the supplied auxiliary law, both directions of `p` on normal
queries, and `p` on special queries. No internal table is observable through this interface. -/
def eagerRealAnswersWithAux (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm α) :
    QueryImpl (aux + source α) ProbComp where
  toFun
  | .inl q => auxImpl q
  | .inr (.inl q) => pure (RandomPermutation.reply p q)
  | .inr (.inr x) => pure (p x)

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Erasing the real oracle's recording state yields exactly its stateless answer semantics. -/
theorem eagerRealWithAux_run_forget_tables (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (p : Equiv.Perm α) (oa : OracleComp (aux + source α) β) (t : Tables α) :
    Prod.fst <$> (simulateQ (withAuxPMF auxImpl (eagerRealImpl p)) oa).run t =
      simulateQ (eagerRealAnswersWithAux auxImpl p) oa := by
  have h := OracleComp.run'_simulateQ_eq_of_query_map_eq
    (withAuxPMF auxImpl (eagerRealImpl p))
    ((eagerRealAnswersWithAux auxImpl p).liftTarget (StateT Unit ProbComp))
    (fun _ => ()) (fun q s => by
      rcases q with q | (q | x) <;>
        simp [withAuxPMF, eagerRealImpl, eagerRealAnswersWithAux, QueryImpl.liftTarget,
          Functor.map_map]) oa t
  simpa [StateT.run'_eq] using h

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- The fixed-permutation real finish retains only the source output and that same permutation
after its internal tables are projected away. -/
theorem eagerRealFinishWithAux_forget_tables (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (p : Equiv.Perm α) (oa : OracleComp (aux + source α) β) (t : Tables α) :
    (fun z => (z.1.1, z.2)) <$> eagerRealFinishWithAux auxImpl p oa t =
      (fun b => (b, p)) <$> simulateQ (eagerRealAnswersWithAux auxImpl p) oa := by
  rw [← eagerRealWithAux_run_forget_tables auxImpl p oa t]
  simp only [eagerRealFinishWithAux, Functor.map_map, bind_pure_comp]

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Forget the real endpoint's tables: draw one uniform permutation, evaluate the source
against its explicit stateless answers and the common auxiliary law, then retain `(output,p)`. -/
theorem eagerRealWithAux_forget_tables [SampleableType (Equiv.Perm α)]
    (auxImpl : QueryImpl aux ProbComp) {β : Type} (oa : OracleComp (aux + source α) β) :
    (fun z => (z.1.1, z.2)) <$> eagerRealWithAux auxImpl oa =
      ($ᵗ (Equiv.Perm α)) >>= fun p =>
        (fun b => (b, p)) <$> simulateQ (eagerRealAnswersWithAux auxImpl p) oa := by
  simp only [eagerRealWithAux, map_bind, eagerRealFinishWithAux_forget_tables]

end Auxiliary

end DuplexSpongeFS.ZeroKnowledge.ProgrammingEndpoints

namespace DuplexSpongeFS.ZeroKnowledge.ProgrammingEndpoints

open OracleComp OracleSpec ProgrammingEndpoints

/-- Mapping a source output preserves its complete eager programming table and permutation. -/
theorem eagerHybridWithAux_map {α β ι : Type} [Finite α] [DecidableEq α]
    [SampleableType α] [SampleableType (Equiv.Perm α)] {aux : OracleSpec ι}
    (impl : QueryImpl aux ProbComp) {A : Type}
    (oa : OracleComp (aux + CompletenessError.KilledProgramming.source α) A)
    (f : A → β) :
    eagerHybridWithAux impl (f <$> oa) =
      (fun z => ((f z.1.1, z.1.2), z.2)) <$> eagerHybridWithAux impl oa := by
  simp [eagerHybridWithAux, eagerHybridFinishWithAux, simulateQ_map, StateT.run_map,
    map_bind]

end DuplexSpongeFS.ZeroKnowledge.ProgrammingEndpoints
