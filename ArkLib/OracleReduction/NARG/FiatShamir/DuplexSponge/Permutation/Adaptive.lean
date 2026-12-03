/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Sponge
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Permutation.Conditioning
public import VCVio.OracleComp.EvalDist.Measure

/-!
# Adaptive lazy sampling of a permutation

A compatible list of forward edges records the answers to both forward and inverse queries.
The lazy oracle samples a uniform compatible completion at each call and records the new edge.
At termination another uniform compatible completion is installed. The eager/lazy bridge keeps
this entire final permutation, not just the answers exposed during execution.

All handlers are `ProbComp`-valued. Equalities of laws are stated for `𝒟[·]` under the discrete
σ-algebra on the observed outputs. Statements that sample one uniform eager permutation take its
sampler as an instance argument; `SampleableType.ofFintype` supplies one.
The lazy probabilistic handler uses the classically constructed uniform sampler over compatible
permutation completions; its eager handler and trace updates remain computable.

-/

@[expose] public section

section

open OracleSpec OracleComp MeasureTheory

namespace OracleComp.RandomPermutation

open PermutationConditioning OracleComp.UniformPreimage

variable {α : Type} [Fintype α] [DecidableEq α]

/-- No constraints have been exposed initially. This also works for the empty state type. -/
def emptyTrace : Trace α := ⟨[], ⟨⟨Equiv.refl α, by simp⟩⟩⟩

omit [Fintype α] [DecidableEq α] in
/-- **The dual table is a partial function.**  Compatibility (`Trace.compatible`) is exactly the
statement that some permutation realizes every recorded edge, so a recorded input determines its
output.  This is an invariant *by construction*: no reachability induction is needed. -/
theorem traceEdges_functional (t : Trace α) {x y y' : α}
    (h : (x, y) ∈ t.edges) (h' : (x, y') ∈ t.edges) : y = y' := by
  obtain ⟨p⟩ := t.compatible
  exact (p.2 (x, y) h).symm.trans (p.2 (x, y') h')

omit [Fintype α] [DecidableEq α] in
/-- **The dual table is a partial injection.**  Dual of `traceEdges_functional`: a recorded output
determines its input, so the backward direction is a partial function too. -/
theorem traceEdges_injective (t : Trace α) {x x' y : α}
    (h : (x, y) ∈ t.edges) (h' : (x', y) ∈ t.edges) : x = x' := by
  obtain ⟨p⟩ := t.compatible
  exact p.1.injective ((p.2 (x, y) h).trans (p.2 (x', y) h').symm)

omit [Fintype α] [DecidableEq α] in
/-- Every completion of a trace answers a recorded forward query by the recorded output. -/
theorem reply_eq_of_mem_edges_forward (t : Trace α) {x y : α} (h : (x, y) ∈ t.edges)
    (p : Extensions t.edges) : reply p.1 (Sum.inl x) = y := p.2 (x, y) h

omit [Fintype α] [DecidableEq α] in
/-- Every completion of a trace answers a recorded backward query by the recorded input. -/
theorem reply_eq_of_mem_edges_inverse (t : Trace α) {x y : α} (h : (x, y) ∈ t.edges)
    (p : Extensions t.edges) : reply p.1 (Sum.inr y) = x :=
  p.1.symm_apply_eq.mpr (p.2 (x, y) h).symm

section Auxiliary

variable {ι : Type} {spec : OracleSpec ι}

/-- Add an auxiliary probabilistic oracle (in particular, private randomness) without altering
the permutation trace. Its queries may be interleaved adaptively with either direction. -/
noncomputable def lazyImplWith (aux : QueryImpl spec ProbComp) :
    QueryImpl (permutationOracle α + spec) (StateT (Trace α) ProbComp) where
  toFun
  | .inl q => lazyImpl q
  | .inr q => StateT.mk fun t => (fun r => (r, t)) <$> aux q

/-- The same auxiliary oracle alongside one fixed permutation. -/
def eagerImplWith (aux : QueryImpl spec ProbComp) (p : Equiv.Perm α) :
    QueryImpl (permutationOracle α + spec) (StateT (List (α × α)) ProbComp) where
  toFun
  | .inl q => StateT.mk fun t => pure (reply p q, edge q (reply p q) :: t)
  | .inr q => StateT.mk fun t => (fun r => (r, t)) <$> aux q

/-- Eager execution, with auxiliary randomness, retaining the final edge trace. -/
def eagerRunWith (aux : QueryImpl spec ProbComp) (p : Equiv.Perm α) {β : Type}
    (oa : OracleComp (permutationOracle α + spec) β) (t : List (α × α)) :
    ProbComp (β × List (α × α)) := (simulateQ (eagerImplWith aux p) oa).run t

/-- Lazy execution with auxiliary randomness and final uniform completion installation. -/
noncomputable def lazyRunWith (aux : QueryImpl spec ProbComp) {β : Type}
    (oa : OracleComp (permutationOracle α + spec) β) (t : Trace α) :
    ProbComp ((β × List (α × α)) × Equiv.Perm α) :=
  (simulateQ (lazyImplWith aux) oa).run t >>= fun bt =>
    uniformExtensions bt.2.edges bt.2.compatible >>= fun p =>
      pure ((bt.1, bt.2.edges), p.1)

/-- Exact adaptive eager/lazy equality in the presence of an auxiliary probabilistic oracle.
No independence is assumed for exposed answers; only the sampler specified by the handlers is
used. The whole final permutation remains in the joint result. -/
theorem lazyRunWith_eq_eagerRunWith (aux : QueryImpl spec ProbComp) {β : Type}
    (oa : OracleComp (permutationOracle α + spec) β) (t : Trace α) :
    (letI : MeasurableSpace ((β × List (α × α)) × Equiv.Perm α) := ⊤
    𝒟[lazyRunWith aux oa t] = 𝒟[uniformExtensions t.edges t.compatible >>=
      fun p => (fun z => (z, p.1)) <$> eagerRunWith aux p.1 oa t.edges]) := by
  let : MeasurableSpace ((β × List (α × α)) × Equiv.Perm α) := ⊤
  induction oa using OracleComp.inductionOn generalizing t with
  | pure b =>
    simp only [lazyRunWith, eagerRunWith, simulateQ_pure, StateT.run_pure, pure_bind,
      map_pure]
  | query_bind q f ih =>
    cases q with
    | inl q =>
      have hlazy : lazyRunWith aux
          ((liftM (OracleSpec.query (Sum.inl q)) :
            OracleComp (permutationOracle α + spec) _) >>= f) t =
          uniformExtensions t.edges t.compatible >>= fun p =>
            lazyRunWith aux (f (reply p.1 q)) (record t q p) := by
        simp only [lazyRunWith, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
          lazyImplWith, lazyImpl, sampleExtensions, StateT.run_mk, bind_map_left, bind_assoc]
      rw [hlazy, evalDist_bind_congr _ _ _ fun p => ih (reply p.1 q) (record t q p)]
      refine (bind_uniformExtensions_record t q (fun r p =>
        (fun z => (z, p)) <$> eagerRunWith aux p (f r) (edge q r :: t.edges))).trans ?_
      refine evalDist_bind_congr _ _ _ fun p => ?_
      simp only [eagerRunWith, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        eagerImplWith, StateT.run_mk, pure_bind]
    | inr q =>
      have hlazy : lazyRunWith aux
          ((liftM (OracleSpec.query (Sum.inr q)) :
            OracleComp (permutationOracle α + spec) _) >>= f) t =
          aux q >>= fun r => lazyRunWith aux (f r) t := by
        simp only [lazyRunWith, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
          lazyImplWith, StateT.run_mk, bind_map_left, bind_assoc]
        rfl
      rw [hlazy]
      refine (evalDist_bind_congr _ _ _ fun r => ih r t).trans ?_
      refine (OracleComp.evalDist_bind_bind_swap (aux q)
        (uniformExtensions t.edges t.compatible) _).trans ?_
      refine evalDist_bind_congr _ _ _ fun p => ?_
      simp only [eagerRunWith, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        eagerImplWith, StateT.run_mk, bind_map_left, map_bind]
      rfl

/-- Empty-trace specialization: one uniform eager permutation versus the concrete lazy oracle,
allowing adaptively interleaved private random choices. -/
theorem lazyRunWith_empty_eq_uniform [SampleableType (Equiv.Perm α)]
    (aux : QueryImpl spec ProbComp) {β : Type}
    (oa : OracleComp (permutationOracle α + spec) β) :
    (letI : MeasurableSpace ((β × List (α × α)) × Equiv.Perm α) := ⊤
    𝒟[lazyRunWith aux oa emptyTrace] = 𝒟[($ᵗ (Equiv.Perm α)) >>=
      fun p => (fun z => (z, p)) <$> eagerRunWith aux p oa []]) := by
  let : MeasurableSpace ((β × List (α × α)) × Equiv.Perm α) := ⊤
  rw [lazyRunWith_eq_eagerRunWith]
  exact uniformExtensions_empty_bind _ (fun p => (fun z => (z, p)) <$> eagerRunWith aux p oa [])

end Auxiliary

/-! ## Explicit fresh-answer samplers -/

/-- Record a fresh input/output pair. Every such pair has a compatible completion. -/
def recordFresh (t : Trace α) (x : UnusedInputs t.edges) (y : UnusedOutputs t.edges) :
    Trace α := ⟨(x.1, y.1) :: t.edges, extensions_cons_nonempty t.edges x y t.compatible⟩

/-- A fresh forward query is exactly a uniform unused-output draw, with the edge then recorded.
This equality concerns the actual handler, including its state update. -/
theorem lazyImpl_forward_fresh (t : Trace α) (x : UnusedInputs t.edges) :
    (letI : MeasurableSpace (α × Trace α) := ⊤
    letI : MeasurableSpace ((permutationOracle α).Range (.inl x.1) × Trace α) := ⊤;
    𝒟[(lazyImpl (.inl x.1)).run t] =
      𝒟[(fun y => (y.1, recordFresh t x y)) <$> uniformUnusedOutputs t.edges x t.compatible]) := by
  let : MeasurableSpace (α × Trace α) := ⊤
  let : MeasurableSpace ((permutationOracle α).Range (.inl x.1) × Trace α) := ⊤
  have h := ((evalDistEq_iff_evalDist_eq.mpr
    (map_answer_uniformExtensions t.edges x t.compatible)).map
    (fun y => (y.1, recordFresh t x y))).evalDist_eq
  rw [Functor.map_map] at h
  exact h

/-- A fresh inverse query is exactly a uniform unused-input draw, with the forward edge recorded. -/
theorem lazyImpl_inverse_fresh (t : Trace α) (y : UnusedOutputs t.edges) :
    (letI : MeasurableSpace (α × Trace α) := ⊤
    letI : MeasurableSpace ((permutationOracle α).Range (.inr y.1) × Trace α) := ⊤;
    𝒟[(lazyImpl (.inr y.1)).run t] =
      𝒟[(fun x => (x.1, recordFresh t x y)) <$> uniformUnusedInputs t y]) := by
  let : MeasurableSpace (α × Trace α) := ⊤
  let : MeasurableSpace ((permutationOracle α).Range (.inr y.1) × Trace α) := ⊤
  have h := ((evalDistEq_iff_evalDist_eq.mpr (map_inverseAnswer_uniformExtensions t y)).map
    (fun x => (x.1, recordFresh t x y))).evalDist_eq
  rw [Functor.map_map] at h
  exact h

end OracleComp.RandomPermutation
