/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.MeasureRelational
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Identical-until-bad relational `simulateQ` for heterogeneous states

`VCVio.ProgramLogic.Relational.SimulateQ` offers two families of `simulateQ` rules.

* `relTriple_simulateQ_run` couples two handlers with *different* state types `σ₁`, `σ₂`, but
  demands that every oracle step reproduce the answer exactly — there is no room for a bad
  event.
* `measureETVDist_simulateQ_run_le_prEvent_bad` allows a bad event, but forces both handlers to
  share **one** state type `σ` and to agree off the bad set.

In the rule below relational judgments are `RelTriple` couplings, distances are
`discreteTVDist`, and events are `Pr{…}[…]`.

This file covers a game hop that both changes the shape of the simulator state and tolerates a
failure event.

## Main results

* `relTriple_simulateQ_run_upToBad` — the induction: if the two handlers admit, at every
  `R`-related pair of non-bad states, a one-step coupling whose postcondition is
  `bad ∨ (equal answers ∧ R)`, and if `bad` is monotone along the left handler, then the whole
  simulations are coupled by the same postcondition.
* `OracleComp.MeasureRelational.ofReal_discreteTVDist_map_le_prEvent_of_relTriple` turns the
  resulting coupling into a total-variation bound by the probability of the bad part.

## Design notes

The bad flag is a predicate `bad : σ₁ → Prop` on the **left** state only; the right game is
unconstrained.  A `Bool`-valued flag carried in the state (the `σ₁ = τ × Bool` idiom of
`QueryImpl.withProgramming`) is the special case `bad := fun s => s.2 = true`.

Both games are simulated into the same target monad `OracleComp spec'`, since total-variation
distance is only defined between computations of one monad. `OracleComp` carries no failure
mass, so the successful-output distance `discreteTVDist` is the full total-variation distance.

Upstreaming candidate for `VCVio.ProgramLogic.Relational.SimulateQ`.
-/

@[expose] public section

open OracleSpec ENNReal OracleComp.MeasureRelational

namespace OracleComp.ProgramLogic.Relational

/-! ## The identical-until-bad `simulateQ` rule -/

section UpToBad

variable {ι : Type} {spec : OracleSpec ι} {ι' : Type} {spec' : OracleSpec ι'}
  [AnswerMeasure spec'] [∀ t, Finite (spec'.Range t)] {α β γ σ₁ σ₂ : Type}

/-- **Identical until bad, heterogeneous states.**

Two stateful handlers of `spec` with unrelated state types `σ₁`, `σ₂` are simulated over the
same computation `oa`.  A monotone bad predicate `bad` on the left state and an invariant `R`
between the two states are given, together with:

* `h_mono`: once the left state is bad it stays bad along the left handler;
* `h_step`: from any `R`-related pair of states with the left one non-bad, one oracle step of
  the two handlers can be coupled so that either the left state turns bad, or the two answers
  coincide and `R` is restored.

Then the two full simulations are coupled by the same postcondition: either the left run has
gone bad, or the outputs agree and `R` still holds.

The proof is the usual induction on `oa`; in a branch where the left state has already gone
bad, the postcondition is discharged by `relTriple_of_forall_mem_support_left` together with
`simulateQ_run_preserves_inv_of_query`, so no relation between the two runs is needed there. -/
theorem relTriple_simulateQ_run_upToBad
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec')))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec')))
    (bad : σ₁ → Prop) (R : σ₁ → σ₂ → Prop)
    (h_mono : ∀ (t : spec.Domain) (s : σ₁), bad s →
      ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_step : ∀ (t : spec.Domain) (s : σ₁) (s' : σ₂), ¬ bad s → R s s' →
      RelTriple ((impl₁ t).run s) ((impl₂ t).run s')
        (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R p₁.2 p₂.2)))
    (oa : OracleComp spec α) (s₁ : σ₁) (s₂ : σ₂) (hs : R s₁ s₂) (hbad : ¬ bad s₁) :
    RelTriple ((simulateQ impl₁ oa).run s₁) ((simulateQ impl₂ oa).run s₂)
      (fun p₁ p₂ => bad p₁.2 ∨ (p₁.1 = p₂.1 ∧ R p₁.2 p₂.2)) := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact relTriple_pure_pure (Or.inr ⟨rfl, hs⟩)
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    refine relTriple_bind (h_step t s₁ s₂ hbad hs) ?_
    rintro ⟨u₁, s₁'⟩ ⟨u₂, s₂'⟩ hpost
    dsimp only at hpost ⊢
    by_cases hb : bad s₁'
    · refine relTriple_post_mono
        (MeasureRelational.relTriple_of_forall_mem_support_left _ _
          (P := fun p : α × σ₁ => bad p.2)
          (simulateQ_run_preserves_inv_of_query impl₁ bad h_mono (oa u₁) s₁' hb))
        (fun p₁ p₂ hp => Or.inl hp)
    · rcases hpost with hbb | ⟨heq, hR'⟩
      · exact absurd hbb hb
      · subst heq
        exact ih u₁ s₁' s₂' hR' hb

end UpToBad

end OracleComp.ProgramLogic.Relational
