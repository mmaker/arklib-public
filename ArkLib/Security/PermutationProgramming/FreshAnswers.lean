/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Security.PermutationProgramming.Conditioning
public import ArkLib.Security.PermutationProgramming.Oracle

/-!
# Fresh answers of a lazy permutation

Sampling a compatible permutation and recording its answer has the same law, at a fresh input
or output, as uniformly sampling an unused endpoint and extending the recorded trace.
-/

@[expose] public section

open OracleSpec OracleComp MeasureTheory

namespace OracleComp.RandomPermutation

open PermutationConditioning OracleComp.UniformPreimage

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Uniform sampling among permutations compatible with a recorded trace.
This uses the abstract finite sampler; it is not an efficient random-sampling backend. -/
noncomputable def sampleExtensions (t : Trace α) : ProbComp (Extensions t.edges) :=
  uniformExtensions t.edges t.compatible

/-- The actual lazy oracle: draw a uniform compatible completion, answer in the requested
direction, and append the normalized edge. No freshness premise is required. -/
noncomputable def lazyImpl : QueryImpl ((α →ₒ α) + (α →ₒ α)) (StateT (Trace α) ProbComp) where
  toFun q := StateT.mk fun t =>
    (fun p => (reply p.1 q, record t q p)) <$> sampleExtensions t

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
