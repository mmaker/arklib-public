/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.EvalDist.DiscreteTVDist
public import VCVio.EvalDist.EvalDistEq
public import VCVio.ProgramLogic.Relational.Basic

/-!
# Relational triples for oracle computations

VCVio's `OracleComp.ProgramLogic.Relational.RelTriple mx my R` asks for a coupling of the two output
measures, under the discrete σ-algebras, satisfying `R` almost everywhere. This file adds:

* `relTriple_of_forall_mem_support_left` — a trivial product coupling;
* `relTriple_glue` — gluing two couplings along a shared middle computation;
* `ofReal_discreteTVDist_map_le_prEvent_of_relTriple` — a coupling bounds the total variation of two
  post-processings by the probability of the event on which they may disagree.
-/

@[expose] public section

open MeasureTheory ExpectationWP OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

universe u v w

/-- Two quantities that are each within `e` of the other differ by at most `e`. -/
theorem ENNReal.absDiff_le_of_le_add {a b e : ℝ≥0∞} (h₁ : a ≤ b + e) (h₂ : b ≤ a + e) :
    ENNReal.absDiff a b ≤ e := by
  exact ENNReal.absDiff_le_iff.mpr ⟨h₁, h₂⟩

namespace OracleComp.MeasureRelational

variable {ι₁ : Type u} {ι₂ : Type v} {ι₃ : Type w}
  {spec₁ : OracleSpec.{u, 0} ι₁} {spec₂ : OracleSpec.{v, 0} ι₂} {spec₃ : OracleSpec.{w, 0} ι₃}
  {α β γ δ ω : Type}

/-- Marginal form of a coupling: the first marginal of an event is the joint mass of its
preimage. -/
theorem coupling_fst_apply {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (c : Measure.Coupling μ ν) {s : Set X}
    (hs : MeasurableSet s) : μ s = c.joint (Prod.fst ⁻¹' s) :=
  (congrArg (· s) c.isCoupling.fst_eq).symm.trans (Measure.fst_apply hs)

/-- Marginal form of a coupling: the second marginal of an event is the joint mass of its
preimage. -/
theorem coupling_snd_apply {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (c : Measure.Coupling μ ν) {s : Set Y}
    (hs : MeasurableSet s) : ν s = c.joint (Prod.snd ⁻¹' s) :=
  (congrArg (· s) c.isCoupling.snd_eq).symm.trans (Measure.snd_apply hs)

section Finite

variable [AnswerMeasure spec₁] [AnswerMeasure spec₂]
  [∀ t, Finite (spec₁.Range t)] [∀ t, Finite (spec₂.Range t)]

/-- If every reachable output of `mx` satisfies `P`, then `mx` and any `my` are related by
`fun a _ => P a`: the independent product coupling witnesses it. -/
theorem relTriple_of_forall_mem_support_left (mx : OracleComp spec₁ α) (my : OracleComp spec₂ β)
    {P : α → Prop} (h : ∀ a ∈ support mx, P a) : RelTriple mx my (fun a _ => P a) :=
  relTriple_post_mono (relTriple_prod (Q := fun _ => True) h fun _ _ => trivial) fun _ _ hp => hp.1

/-- **A coupling bounds total variation.** If two post-processing maps agree on every pair
allowed by the coupling's postcondition whose left output avoids `E`, the two post-processed
computations are within `Pr[E]` of each other. -/
theorem ofReal_discreteTVDist_map_le_prEvent_of_relTriple
    {mx : OracleComp spec₁ α} {my : OracleComp spec₁ β} {R : α → β → Prop} (h : RelTriple mx my R)
    (f : α → γ) (g : β → γ) (E : α → Prop) (hR : ∀ a b, R a b → ¬ E a → f a = g b) :
    ENNReal.ofReal (discreteTVDist (f <$> mx) (g <$> my)) ≤ Pr{let x ← mx}[E x] := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  let : MeasurableSpace γ := ⊤
  obtain ⟨c, hc⟩ := relTriple_iff_relWP.1 h
  have hle : Measure.statEDist 𝒟[f <$> mx] 𝒟[g <$> my] ≤ Pr{let x ← mx}[E x] := by
    rw [prEvent_eq_evalDist_of_discrete, coupling_fst_apply c MeasurableSet.of_discrete,
      evalDist_map_of_discrete, evalDist_map_of_discrete]
    refine iSup_le fun s => ?_
    rw [Measure.map_apply Measurable.of_discrete s.2, Measure.map_apply Measurable.of_discrete s.2,
      coupling_fst_apply c MeasurableSet.of_discrete,
      coupling_snd_apply c MeasurableSet.of_discrete]
    refine ENNReal.absDiff_le_of_le_add ?_ ?_
    · refine (measure_mono_ae (hc.mono fun z hz hzs => ?_)).trans (measure_union_le _ _)
      by_cases hE : E z.1
      · exact Or.inr hE
      · exact Or.inl (show g z.2 ∈ s.1 from hR z.1 z.2 hz hE ▸ hzs)
    · refine (measure_mono_ae (hc.mono fun z hz hzs => ?_)).trans
        ((measure_union_le _ _).trans_eq (by rfl))
      by_cases hE : E z.1
      · exact Or.inr hE
      · exact Or.inl (show f z.1 ∈ s.1 from (hR z.1 z.2 hz hE).symm ▸ hzs)
  exact ENNReal.ofReal_toReal_le.trans hle

end Finite

section Uniform

variable [UniformAnswerMeasure spec₁] [UniformAnswerMeasure spec₂]
  [∀ t, Finite (spec₁.Range t)] [∀ t, Finite (spec₂.Range t)]

/-- **Gluing of couplings along a shared middle.** Two relational judgments sharing their middle
computation compose into one judgment between the two ends, with the relational composite as
postcondition. The three computations may live over different oracle specifications.

The witness disintegrates both couplings through the middle output: conditionally on a
reachable middle value `y`, the two ends are drawn independently from their conditional laws. -/
theorem relTriple_glue [UniformAnswerMeasure spec₃] [∀ t, Finite (spec₃.Range t)]
    {ma : OracleComp spec₁ α} {mb : OracleComp spec₂ β} {mc : OracleComp spec₃ γ}
    {P : α → β → Prop} {Q : β → γ → Prop}
    (h₁ : RelTriple ma mb P) (h₂ : RelTriple mb mc Q) :
    RelTriple ma mc (fun x z => ∃ y, P x y ∧ Q y z) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  let : MeasurableSpace γ := ⊤
  obtain ⟨c₁, hc₁⟩ := relTriple_iff_relWP.1 h₁
  obtain ⟨c₂, hc₂⟩ := relTriple_iff_relWP.1 h₂
  let T : Set β := support mb
  have hT : T.Countable := (support_finite mb).countable
  have hνT : ∀ᵐ y ∂𝒟[mb], y ∈ T :=
    evalDist.ae_of_forall_mem_support mb _ MeasurableSet.of_discrete fun _ h => h
  have hpos : ∀ y ∈ T, 𝒟[mb] {y} ≠ 0 := fun y hy =>
    ((mem_support_iff_evalDist_singleton_pos mb y).1 hy).ne'
  have hfin : ∀ y, 𝒟[mb] {y} ≠ ⊤ := fun y => measure_ne_top _ _
  -- the middle marginals of the two couplings
  have hm₁ : ∀ y, c₁.joint (Set.univ ×ˢ {y}) = 𝒟[mb] {y} := fun y => by
    rw [coupling_snd_apply c₁ (measurableSet_singleton y), Set.univ_prod]
  have hm₂ : ∀ y, c₂.joint ({y} ×ˢ Set.univ) = 𝒟[mb] {y} := fun y => by
    rw [coupling_fst_apply c₂ (measurableSet_singleton y), Set.prod_univ]
  -- conditional laws of the two ends given the middle value
  let K₁ : β → Measure α := fun y =>
    (𝒟[mb] {y})⁻¹ • (c₁.joint.restrict (Set.univ ×ˢ {y})).map Prod.fst
  let K₂ : β → Measure γ := fun y =>
    (𝒟[mb] {y})⁻¹ • (c₂.joint.restrict ({y} ×ˢ Set.univ)).map Prod.snd
  have hK₁ : ∀ y (A : Set α), K₁ y A = (𝒟[mb] {y})⁻¹ * c₁.joint (A ×ˢ {y}) := by
    intro y A
    simp only [K₁, smul_apply, smul_eq_mul]
    rw [Measure.map_apply measurable_fst MeasurableSet.of_discrete,
      Measure.restrict_apply (measurable_fst MeasurableSet.of_discrete),
      ← Set.prod_univ, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
  have hK₂ : ∀ y (C : Set γ), K₂ y C = (𝒟[mb] {y})⁻¹ * c₂.joint ({y} ×ˢ C) := by
    intro y C
    simp only [K₂, smul_apply, smul_eq_mul]
    rw [Measure.map_apply measurable_snd MeasurableSet.of_discrete,
      Measure.restrict_apply (measurable_snd MeasurableSet.of_discrete),
      ← Set.univ_prod, Set.prod_inter_prod, Set.univ_inter, Set.inter_univ]
  have hcancel : ∀ y ∈ T, ∀ x : ℝ≥0∞, (𝒟[mb] {y})⁻¹ * x * 𝒟[mb] {y} = x := by
    intro y hy x
    rw [mul_comm _ x, mul_assoc, ENNReal.inv_mul_cancel (hpos y hy) (hfin y), mul_one]
  -- disintegration of the two ends through the middle
  have disintegrate {X : Type} [MeasurableSpace X] (μ : Measure X)
      (c : Measure.Coupling μ 𝒟[mb]) (K : β → Measure X)
      (hK : ∀ y A, K y A = (𝒟[mb] {y})⁻¹ * c.joint (A ×ˢ {y})) :
      𝒟[mb].bind K = μ := by
    have hcT : ∀ᵐ z ∂c.joint, z ∈ Set.univ ×ˢ T :=
      c.isCoupling.ae_mem_prod MeasurableSet.univ hT.measurableSet
        (Filter.Eventually.of_forall fun _ => trivial) hνT
    ext A hA
    rw [Measure.bind_apply hA Measurable.of_discrete.aemeasurable, coupling_fst_apply c hA,
      show ∫⁻ y, K y A ∂𝒟[mb] = ∫⁻ y in T, K y A ∂𝒟[mb] by
        rw [Measure.restrict_eq_self_of_ae_mem hνT], lintegral_countable _ hT]
    calc ∑' y : T, K y A * 𝒟[mb] {(y : β)}
        = ∑' y : T, c.joint (A ×ˢ {(y : β)}) := tsum_congr fun y => by
          rw [hK, hcancel y y.2]
      _ = c.joint (⋃ y ∈ T, A ×ˢ {y}) :=
          (measure_biUnion hT (fun y _ y' _ hne => Set.disjoint_prod.2
            (Or.inr (Set.disjoint_singleton.2 hne)))
            fun y _ => hA.prod (measurableSet_singleton y)).symm
      _ = c.joint (Prod.fst ⁻¹' A) := measure_congr (hcT.mono fun z hz => by
          simp only [Set.mem_prod] at hz
          simp [hz.2])
  have hD₁ : 𝒟[mb].bind K₁ = 𝒟[ma] := disintegrate _ c₁ K₁ hK₁
  have hD₂ : 𝒟[mb].bind K₂ = 𝒟[mc] := disintegrate _ c₂.swap K₂ fun y C => by
    simpa only [Measure.Coupling.swap, Measure.map_apply measurable_swap
      (MeasurableSet.of_discrete.prod (measurableSet_singleton y)), Set.preimage_swap_prod]
      using hK₂ y C
  -- the conditional laws are probability measures on reachable middle values
  have hprob₁ : ∀ y ∈ T, IsProbabilityMeasure (K₁ y) := fun y hy =>
    ⟨by rw [hK₁, hm₁, ENNReal.inv_mul_cancel (hpos y hy) (hfin y)]⟩
  have hprob₂ : ∀ y ∈ T, IsProbabilityMeasure (K₂ y) := fun y hy =>
    ⟨by rw [hK₂, hm₂, ENNReal.inv_mul_cancel (hpos y hy) (hfin y)]⟩
  -- the two end postconditions hold conditionally
  have hP : ∀ y, ∀ᵐ x ∂K₁ y, P x y := fun y => by
    rw [ae_iff, hK₁]
    refine mul_eq_zero_of_right _ (measure_mono_null (fun z hz => ?_) (ae_iff.1 hc₁))
    simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hz ⊢
    rw [hz.2]
    exact hz.1
  have hQ : ∀ y, ∀ᵐ z ∂K₂ y, Q y z := fun y => by
    rw [ae_iff, hK₂]
    refine mul_eq_zero_of_right _ (measure_mono_null (fun z hz => ?_) (ae_iff.1 hc₂))
    simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hz ⊢
    rw [hz.1]
    exact hz.2
  have hsupp₁ : ∀ y, ∀ᵐ x ∂K₁ y, x ∈ support ma := fun y => by
    have hma : 𝒟[ma] {x | x ∉ support ma} = 0 := ae_iff.1
      (evalDist.ae_of_forall_mem_support ma _ MeasurableSet.of_discrete fun _ h => h)
    rw [ae_iff, hK₁]
    refine mul_eq_zero_of_right _ (measure_mono_null (fun z hz => ?_)
      ((coupling_fst_apply c₁ MeasurableSet.of_discrete).symm.trans hma))
    exact hz.1
  have hsupp₂ : ∀ y, ∀ᵐ z ∂K₂ y, z ∈ support mc := fun y => by
    have hmc : 𝒟[mc] {z | z ∉ support mc} = 0 := ae_iff.1
      (evalDist.ae_of_forall_mem_support mc _ MeasurableSet.of_discrete fun _ h => h)
    rw [ae_iff, hK₂]
    refine mul_eq_zero_of_right _ (measure_mono_null (fun z hz => ?_)
      ((coupling_snd_apply c₂ MeasurableSet.of_discrete).symm.trans hmc))
    exact hz.2
  have hstep : ∀ y ∈ T, ∀ y' ∈ T, y = y' →
      CouplingPost (K₁ y) (K₂ y') (fun x z => ∃ y, P x y ∧ Q y z) := by
    rintro y hy _ - rfl
    have := hprob₁ y hy
    have := hprob₂ y hy
    refine ⟨⟨(K₁ y).prod (K₂ y), Measure.IsCoupling.prod _ _⟩, ?_⟩
    have hpair : ∀ᵐ z ∂(K₁ y).prod (K₂ y), z ∈ {a | P a y} ×ˢ {c | Q y c} :=
      (Measure.IsCoupling.prod _ _).ae_mem_prod
        MeasurableSet.of_discrete MeasurableSet.of_discrete (hP y) (hQ y)
    exact hpair.mono fun _ hz => ⟨y, hz.1, hz.2⟩
  have hfinal := (couplingPost_refl_of_ae_mem_countable 𝒟[mb] hT hνT).bind_of_countable_of_ae_mem
    hT hT (support_finite ma).countable (support_finite mc).countable hνT hνT
    Measurable.of_discrete Measurable.of_discrete
    (fun y _ => hsupp₁ y) (fun y _ => hsupp₂ y) hstep
  rw [hD₁, hD₂] at hfinal
  exact relTriple_iff_relWP.2 hfinal

end Uniform

end OracleComp.MeasureRelational
