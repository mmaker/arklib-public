/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.Joint

/-!
# Couplings from explicit joint computations, without countability

`OracleComp.MeasureRelational.relTriple_of_joint` asks for `Countable α` and
`Countable β`, so that every set of pairs is measurable for the product of the discrete
σ-algebras.  When the joint computation runs over finite response types its support is finite,
and that is enough: the support is a measurable set (a finite union of singletons) of full
mass.  `relTriple_of_joint_of_finite` is that version, for arbitrary output types.
-/

@[expose] public section

open MeasureTheory ExpectationWP OracleSpec

universe u v w

open OracleComp.ProgramLogic.Relational

namespace OracleComp.MeasureRelational

variable {ι₁ : Type u} {ι₂ : Type v} {ι₃ : Type w}
  {spec₁ : OracleSpec.{u, 0} ι₁} {spec₂ : OracleSpec.{v, 0} ι₂} {spec₃ : OracleSpec.{w, 0} ι₃}
  [AnswerMeasure spec₁] [AnswerMeasure spec₂] [AnswerMeasure spec₃]
  {α β : Type}

/-- **A coupling from an explicit joint computation over finite response types.**  As
`relTriple_of_joint`, with the countability of the output types replaced by the finiteness of the
joint computation's response types. -/
theorem relTriple_of_joint_of_finite [∀ t, Finite (spec₁.Range t)] [∀ t, Finite (spec₂.Range t)]
    [∀ t, Finite (spec₃.Range t)]
    {oa : OracleComp spec₁ α} {ob : OracleComp spec₂ β} (oc : OracleComp spec₃ (α × β))
    (hfst : Prod.fst <$> oc =ᵈ oa) (hsnd : Prod.snd <$> oc =ᵈ ob)
    {R : α → β → Prop} (hsupp : ∀ z ∈ support oc, R z.1 z.2) :
    RelTriple oa ob R := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  refine relTriple_iff_relWP.2 ⟨⟨𝒟[oc], ⟨?_, ?_⟩⟩, ?_⟩
  · rw [Measure.fst, ← hfst.evalDist_eq, evalDist_map _ measurable_fst]
  · rw [Measure.snd, ← hsnd.evalDist_eq, evalDist_map _ measurable_snd]
  · have hmeas : MeasurableSet (support oc) :=
      (PFunctor.FreeM.support_finite oc).measurableSet
    exact (evalDist.ae_of_forall_mem_support oc (· ∈ support oc) hmeas fun _ h => h).mono
      fun z hz => hsupp z hz

end OracleComp.MeasureRelational
