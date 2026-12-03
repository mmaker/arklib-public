/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.MeasureRelational
public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind
public import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# Labelled query costs through stateful simulation

Two implementations may have different one-step total-variation costs at finitely many query
labels. If the source makes at most `k i` queries with label `i`, its two joint output/state
laws differ by at most `Σ_i k i · ε i`. Queries with no label have exactly equal implementations.
This retains separate budgets and costs through adaptive source continuations.

The proof combines native bind contraction with the pointwise continuation bound. A labelled
query consumes one unit of its own residual budget, and an unlabelled query preserves every
budget. The uniform selective theorem is the single-label specialization; its original output
and joint output/state interfaces remain available. These native `discreteTVDist` bounds keep
all state correlations, including phase boundaries and inherited caches.
-/

@[expose] public section

open OracleSpec MeasureTheory
open scoped ENNReal

namespace OracleComp.ProgramLogic.Relational

variable {ι : Type} {spec : OracleSpec ι}
  {ι' : Type} {spec' : OracleSpec ι'}
  [UniformAnswerMeasure spec']
  {α : Type} {σ : Type}

/-- Finite disjoint query labels charge their own one-step variation and query budget.
The joint answer/state bound retains state correlations through adaptive continuations. -/
theorem discreteTVDist_simulateQ_run_le_sum_queryBounds
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec')))
    (label : spec.Domain → Option κ) (ε : κ → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (h_tv : ∀ t i, label t = some i → ∀ s : σ,
      discreteTVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε i)
    (h_eq : ∀ t, label t = none → ∀ s : σ, (impl₁ t).run s = (impl₂ t).run s)
    (oa : OracleComp spec α) {k : κ → ℕ}
    (h_qb : ∀ i, IsQueryBoundP oa (fun t => label t = some i) (k i)) (s₀ : σ) :
    discreteTVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤
      ∑ i, (k i : ℝ) * ε i := by
  classical
  induction oa using OracleComp.inductionOn generalizing k s₀ with
  | pure x =>
    simpa using Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => mul_nonneg (Nat.cast_nonneg (k i)) (hε i))
  | query_bind t cont ih =>
    let remaining : κ → ℕ := fun i => if label t = some i then k i - 1 else k i
    have rest (a : spec.Range t) (i : κ) :
        IsQueryBoundP (cont a) (fun t => label t = some i) (remaining i) := by
      have hquery := h_qb i
      rw [isQueryBoundP_query_bind_iff] at hquery
      exact hquery.2 a
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    have hbind : discreteTVDist
        ((impl₁ t).run s₀ >>= fun p => (simulateQ impl₁ (cont p.1)).run p.2)
        ((impl₂ t).run s₀ >>= fun p => (simulateQ impl₂ (cont p.1)).run p.2) ≤
        discreteTVDist ((impl₁ t).run s₀) ((impl₂ t).run s₀) +
          ∑ i, (remaining i : ℝ) * ε i := by
      refine (discreteTVDist.triangle _ ((impl₂ t).run s₀ >>= fun p =>
        (simulateQ impl₁ (cont p.1)).run p.2) _).trans (add_le_add
          (discreteTVDist.bind_le _ _ _) ?_)
      exact discreteTVDist.bind_bind_le_of_forall_le _ _ _
        (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hε i))
        (fun p => ih p.1 (rest p.1) p.2)
    refine hbind.trans ?_
    cases hl : label t with
    | none =>
      simp only [remaining, hl, reduceCtorEq, ite_false]
      rw [h_eq t hl s₀, discreteTVDist.self, zero_add]
    | some i =>
      have hpos : 0 < k i := by
        have hquery := h_qb i
        rw [isQueryBoundP_query_bind_iff] at hquery
        exact hquery.1.resolve_left (by simp [hl])
      have hsum : ∑ j, (remaining j : ℝ) * ε j =
          (∑ j ∈ Finset.univ.erase i, (k j : ℝ) * ε j) + (k i - 1 : ℕ) * ε i := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        congr 1
        · apply Finset.sum_congr rfl
          intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          simp [remaining, hl, hj.symm]
        · simp [remaining, hl]
      refine (add_le_add (h_tv t i hl s₀) le_rfl).trans (le_of_eq ?_)
      rw [hsum]
      calc
        ε i + ((∑ j ∈ Finset.univ.erase i, (k j : ℝ) * ε j) + (k i - 1 : ℕ) * ε i)
            = (∑ j ∈ Finset.univ.erase i, (k j : ℝ) * ε j) +
                (1 + (k i - 1 : ℕ)) * ε i := by rw [add_mul, one_mul]; ac_rfl
        _ = ∑ j, (k j : ℝ) * ε j := by
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hpos]
          exact Finset.sum_erase_add _ _ (Finset.mem_univ i)

/-- **Selective ε-perturbed `simulateQ` bound, no bad event, joint `(output, state)` form.**

If two `StateT σ`-carried implementations of `spec` are `ε`-close at every state on the
charged queries `S` and pointwise equal off `S`, then simulating any computation making at
most `qS` charged queries yields joint output-and-state distributions within `qS · ε`.  The
joint form is what threads through a phase boundary (e.g. the prover→verifier hand-off of a
hybrid game). -/
theorem discreteTVDist_simulateQ_run_le_queryBound_mul_slack
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec')))
    {ε : ℝ} (hε : 0 ≤ ε)
    (S : ι → Prop) [DecidablePred S]
    (h_tv : ∀ (t : ι), S t → ∀ (s : σ),
      discreteTVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε)
    (h_eq : ∀ (t : ι), ¬ S t → ∀ (s : σ),
      (impl₁ t).run s = (impl₂ t).run s)
    (oa : OracleComp spec α) {qS : ℕ}
    (h_qb : OracleComp.IsQueryBoundP oa S qS) (s₀ : σ) :
    discreteTVDist ((simulateQ impl₁ oa).run s₀) ((simulateQ impl₂ oa).run s₀) ≤ qS * ε := by
  classical
  let label : spec.Domain → Option Unit := fun t => if S t then some () else none
  simpa using discreteTVDist_simulateQ_run_le_sum_queryBounds impl₁ impl₂ label
    (fun _ => ε) (fun _ => hε)
    (by rintro t ⟨⟩ ht s; exact h_tv t (by simpa [label] using ht) s)
    (fun t ht s => h_eq t (by simpa [label] using ht) s)
    oa (fun _ => by simpa [label] using h_qb) s₀

/-- **Selective ε-perturbed `simulateQ` bound, no bad event.**

If two `StateT σ`-carried implementations of `spec` are `ε`-close at every state on the
charged queries `S` and pointwise equal off `S`, then simulating any computation making at
most `qS` charged queries yields output distributions within `qS · ε`. -/
theorem discreteTVDist_simulateQ_run'_le_queryBound_mul_slack
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec')))
    {ε : ℝ} (hε : 0 ≤ ε)
    (S : ι → Prop) [DecidablePred S]
    (h_tv : ∀ (t : ι), S t → ∀ (s : σ),
      discreteTVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε)
    (h_eq : ∀ (t : ι), ¬ S t → ∀ (s : σ),
      (impl₁ t).run s = (impl₂ t).run s)
    (oa : OracleComp spec α) {qS : ℕ}
    (h_qb : OracleComp.IsQueryBoundP oa S qS) (s₀ : σ) :
    discreteTVDist ((simulateQ impl₁ oa).run' s₀) ((simulateQ impl₂ oa).run' s₀) ≤ qS * ε :=
  (discreteTVDist.map_le _ _ Prod.fst).trans
    (discreteTVDist_simulateQ_run_le_queryBound_mul_slack impl₁ impl₂ hε S h_tv h_eq oa h_qb s₀)

end OracleComp.ProgramLogic.Relational

/-!
# Successful relational simulation under a guard

For stateful interpretations with semantic failure, a successful per-query coupling composes
through a common source computation. The source's zero-budget query bound restricts the step
obligation to its actual query guard. Both full final states remain related, and the common
answer is retained inside the original StateT/OptionT transformer order.
-/

open OracleSpec OracleComp OracleComp.MeasureRelational

namespace OracleComp.ProgramLogic.Relational

variable {ι κ₂ κ₃ S₂ S₃ : Type} {src : OracleSpec ι}
  {dst₂ : OracleSpec κ₂} {dst₃ : OracleSpec κ₃}
  [AnswerMeasure dst₂] [AnswerMeasure dst₃]
  [∀ t, Finite (dst₂.Range t)] [∀ t, Finite (dst₃.Range t)]

/-- The two interpretations succeed with the same answer and their full final states related. -/
def SuccessfulResultRelation (R : S₂ → S₃ → Prop) {A : Type}
    (a : Option (A × S₂)) (b : Option (A × S₃)) : Prop :=
  ∃ v s₂ s₃, a = some (v, s₂) ∧ b = some (v, s₃) ∧ R s₂ s₃

/-- Successful per-query couplings compose through an arbitrary common oracle computation.
The states and possible semantic failure stay inside their original transformer order. -/
theorem relTriple_simulateQ_stateT_optionT_of_success
    (impl₂ : QueryImpl src (StateT S₂ (OptionT (OracleComp dst₂))))
    (impl₃ : QueryImpl src (StateT S₃ (OptionT (OracleComp dst₃))))
    (R : S₂ → S₃ → Prop) (G : src.Domain → Prop) [DecidablePred G]
    (hquery : ∀ q, G q → ∀ s₂ s₃, R s₂ s₃ →
      RelTriple (((impl₂ q).run s₂).run) (((impl₃ q).run s₃).run)
        (SuccessfulResultRelation R))
    {A : Type} (P : OracleComp src A) (hP : IsQueryBoundP P (fun q => ¬ G q) 0)
    (s₂ : S₂) (s₃ : S₃) (hs : R s₂ s₃) :
    RelTriple (((simulateQ impl₂ P).run s₂).run)
      (((simulateQ impl₃ P).run s₃).run) (SuccessfulResultRelation R) := by
  induction P using OracleComp.inductionOn generalizing s₂ s₃ with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, OptionT.run_pure]
    exact relTriple_pure_pure ⟨a, s₂, s₃, rfl, rfl, hs⟩
  | query_bind q cont ih =>
    have ⟨hG, hrest⟩ : G q ∧ ∀ a, IsQueryBoundP (cont a) (fun q => ¬ G q) 0 := by
      simpa using hP
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      OptionT.run_bind, Option.elimM]
    refine relTriple_bind (hquery q hG s₂ s₃ hs) ?_
    rintro o₂ o₃ ⟨a, n₂, n₃, rfl, rfl, hn⟩
    simp only [Option.elim_some]
    exact ih a (hrest a) n₂ n₃ hn

end OracleComp.ProgramLogic.Relational
