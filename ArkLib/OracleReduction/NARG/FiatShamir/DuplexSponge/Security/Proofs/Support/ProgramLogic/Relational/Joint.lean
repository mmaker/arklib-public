/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.EvalDist.EvalDistEq

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.MeasureRelational
public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind

/-!
# Couplings from explicit joint computations

Constructors for VCVio's discrete coupling judgment `RelTriple`:

* `relTriple_of_joint` — a coupling exhibited by an explicit joint computation over pairs, whose two
  marginals are the laws of the two sides and whose support satisfies the postcondition;
* `relTriple_and_support` — every coupling only relates reachable outcomes, so the postcondition
  may be strengthened by the two support memberships for free;
* `relTriple_of_map_evalDistEq` — a deterministic observation with the target law supplies a
  coupling on the observation's graph;
* `relTriple_of_map` — a coupling of deterministic observations lifts through the original fibers,
  retaining the correlations between each observation and its hidden state.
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

/-- **A coupling from an explicit joint computation.**  If `oc` is a computation over pairs whose
two marginals have the laws of `oa` and `ob` (under the discrete σ-algebras), and every reachable
pair of `oc` satisfies `R`, then `oa` and `ob` are coupled by `R`. -/
theorem relTriple_of_joint [∀ t, Finite (spec₁.Range t)] [∀ t, Finite (spec₂.Range t)]
    [∀ t, Countable (spec₃.Range t)] [Countable α] [Countable β]
    {oa : OracleComp spec₁ α} {ob : OracleComp spec₂ β} (oc : OracleComp spec₃ (α × β))
    (hfst : Prod.fst <$> oc =ᵈ oa) (hsnd : Prod.snd <$> oc =ᵈ ob)
    {R : α → β → Prop} (hsupp : ∀ z ∈ support oc, R z.1 z.2) :
    RelTriple oa ob R := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  refine relTriple_iff_relWP.2 ⟨⟨𝒟[oc], ⟨?_, ?_⟩⟩, ?_⟩
  · rw [Measure.fst, ← hfst.evalDist_eq, evalDist_map _ measurable_fst]
  · rw [Measure.snd, ← hsnd.evalDist_eq, evalDist_map _ measurable_snd]
  · exact evalDist.ae_of_forall_mem_support oc (fun z => R z.1 z.2) MeasurableSet.of_discrete
      hsupp

/-- **A coupling only relates reachable outcomes.**  Strengthening the postcondition by the two
support memberships is free, because each marginal of a coupling is concentrated on the support
of the corresponding computation. -/
theorem relTriple_and_support [∀ t, Finite (spec₁.Range t)] [∀ t, Finite (spec₂.Range t)]
    {oa : OracleComp spec₁ α} {ob : OracleComp spec₂ β}
    {R : α → β → Prop}
    (h : RelTriple oa ob R) :
    RelTriple oa ob (fun x y => x ∈ support oa ∧ y ∈ support ob ∧ R x y) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  obtain ⟨c, hc⟩ := relTriple_iff_relWP.1 h
  refine relTriple_iff_relWP.2 ⟨c, ?_⟩
  have hP : ∀ᵐ a ∂𝒟[oa], a ∈ support oa :=
    evalDist.ae_of_forall_mem_support oa _ MeasurableSet.of_discrete fun _ h => h
  have hQ : ∀ᵐ b ∂𝒟[ob], b ∈ support ob :=
    evalDist.ae_of_forall_mem_support ob _ MeasurableSet.of_discrete fun _ h => h
  have hprod := c.isCoupling.ae_mem_prod MeasurableSet.of_discrete MeasurableSet.of_discrete hP hQ
  exact (hprod.and hc).mono fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩

end OracleComp.MeasureRelational

namespace OracleComp.MeasureRelational

section Graph

variable {ι₁ : Type u} {ι₂ : Type v}
  {spec₁ : OracleSpec.{u, 0} ι₁} {spec₂ : OracleSpec.{v, 0} ι₂}
  [UniformAnswerMeasure spec₁] [UniformAnswerMeasure spec₂]
  [∀ t, Finite (spec₁.Range t)] [∀ t, Finite (spec₂.Range t)] {α β : Type}

/-- **A marginal law is a coupling.** If `f <$> oa` has the law of `ob`, then `oa` and `ob`
are related by the diagonal coupling "sample `oa`, take `f` of it": its first marginal is `oa`
by construction and its second is `f <$> oa`, whose law is `ob`'s.
The joint measure is the pushforward of the original computation along `a ↦ (a, f a)`. -/
lemma relTriple_of_map_evalDistEq {f : α → β} {oa : OracleComp spec₁ α}
    {ob : OracleComp spec₂ β} (h : (f <$> oa : OracleComp spec₁ β) =ᵈ ob) :
    RelTriple oa ob (fun a b => f a = b) := by
  refine relTriple_of_evalDistEq_right h ?_
  have diagonal : RelTriple oa oa (fun a b => f ((id : α → α) a) = f b) :=
    relTriple_post_mono (relTriple_refl oa) (fun x y hxy => congrArg f hxy)
  simpa using relTriple_map (R := fun a b => f a = b) (f := (id : α → α)) (g := f) diagonal

/-- A coupling of deterministic observations lifts through the original fibers. All hidden
state correlations are retained; no conditional independence assumption is used. -/
lemma relTriple_of_map {γ δ : Type} {ma : OracleComp spec₁ α} {mb : OracleComp spec₂ β}
    {f : α → γ} {g : β → δ} {R : γ → δ → Prop}
    (h : RelTriple (f <$> ma) (g <$> mb) R) :
    RelTriple ma mb (fun a b => R (f a) (g b)) := by
  have hl : RelTriple ma (f <$> ma) (fun a x => f a = x) :=
    MeasureRelational.relTriple_of_map_evalDistEq .rfl
  have hr : RelTriple (g <$> mb) mb (fun y b => g b = y) := by
    simpa using relTriple_map (R := fun y b => g b = y)
      (f := g) (g := id)
      (relTriple_post_mono (relTriple_refl mb)
        (fun x y hxy => congrArg g hxy.symm))
  refine relTriple_post_mono
    (MeasureRelational.relTriple_glue (MeasureRelational.relTriple_glue hl h) hr) ?_
  rintro a b ⟨y, ⟨x, hax, hxy⟩, hby⟩
  exact hax ▸ hby ▸ hxy

end Graph

end OracleComp.MeasureRelational

namespace OracleComp.MeasureRelational

/-- Retain the actual left prefix and endpoint in a coupling. If the two endpoint observations
have the same law on a good prefix, disagreement is allowed only off that good event. -/
lemma relTriple_bind_on_good_observation {A B C D : Type}
    (walk : ProbComp A) (left : A → ProbComp B) (right : ProbComp C)
    (good : A → Prop) (observeLeft : B → D) (observeRight : C → D)
    (agree : ∀ a, good a → observeLeft <$> left a =ᵈ observeRight <$> right) :
    RelTriple (walk >>= fun a => (fun b => (a, b)) <$> left a) right
      (fun ab c => ¬ good ab.1 ∨ observeLeft ab.2 = observeRight c) := by
  classical
  have initialCoupling : RelTriple walk
      (pure () : ProbComp Unit) (fun _ _ => True) :=
    OracleComp.MeasureRelational.relTriple_of_forall_mem_support_left _ _ (fun _ _ => trivial)
  have joint : RelTriple
      (walk >>= fun a => (fun b => (a, b)) <$> left a) (id <$> right)
      (fun ab c => ¬ good ab.1 ∨ observeLeft ab.2 = observeRight c) := by
    simpa only [pure_bind] using relTriple_bind
      initialCoupling (fun a _ _ => by
      by_cases accepted : good a
      · have replies : RelTriple (left a) right
            (fun b c => observeLeft b = observeRight c) :=
          OracleComp.MeasureRelational.relTriple_of_map
            (relTriple_eqRel_of_evalDistEq (agree a accepted))
        exact relTriple_map (f := fun b => (a, b)) (g := id)
          (R := fun ab c => ¬ good ab.1 ∨ observeLeft ab.2 = observeRight c)
          (relTriple_post_mono replies (fun _ _ h => Or.inr h))
      · exact relTriple_map (f := fun b => (a, b)) (g := id)
          (R := fun ab c => ¬ good ab.1 ∨ observeLeft ab.2 = observeRight c)
          (relTriple_post_mono
            (OracleComp.MeasureRelational.relTriple_of_forall_mem_support_left (left a) right
              (P := fun _ => True) (fun _ _ => trivial))
            (fun _ _ _ => Or.inl accepted)))
  simpa using joint

/-- A total left-only prefix costs at most its bad-event probability when the subsequent
observations agree in law on every good prefix. The prefix is the original native draw. -/
lemma ofReal_discreteTVDist_map_bind_le_bad {A B C D : Type}
    (walk : ProbComp A) (left : A → ProbComp B) (right : ProbComp C)
    (good : A → Prop) (observeLeft : B → D) (observeRight : C → D)
    (agree : ∀ a, good a → observeLeft <$> left a =ᵈ observeRight <$> right) :
    ENNReal.ofReal (discreteTVDist (observeLeft <$> (walk >>= left))
      (observeRight <$> right)) ≤ Pr{let a ← walk}[¬ good a] := by
  let instrumented := walk >>= fun a => (fun b => (a, b)) <$> left a
  have full :=
    relTriple_bind_on_good_observation walk left right good observeLeft observeRight agree
  have bound := OracleComp.MeasureRelational.ofReal_discreteTVDist_map_le_prEvent_of_relTriple full
    (fun ab => observeLeft ab.2) observeRight (fun ab => ¬ good ab.1)
    (fun ab c h accepted => h.resolve_left accepted)
  have output : (fun ab : A × B => observeLeft ab.2) <$> instrumented =
      observeLeft <$> (walk >>= left) := by
    simp [instrumented, map_bind, Functor.map_map]
  have first : (letI : MeasurableSpace A := ⊤;
      𝒟[Prod.fst <$> instrumented] = 𝒟[walk]) := by
    let : MeasurableSpace A := ⊤
    simp only [instrumented, map_bind, Functor.map_map]
    change 𝒟[walk >>= fun a => (fun _ => a) <$> left a] = 𝒟[walk]
    have h : 𝒟[walk >>= fun a => (fun _ => a) <$> left a] =
        𝒟[walk >>= fun a => pure a] := by
      apply evalDist_bind_congr
      intro a
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using
        OracleComp.evalDist_bind_const (left a) (pure a)
    simpa using h
  have event : Pr{let ab ← instrumented}[¬ good ab.1] = Pr{let a ← walk}[¬ good a] := by
    rw [← prEvent_map instrumented Prod.fst (fun a => ¬ good a)]
    exact (evalDistEq_iff_evalDist_eq.mpr first).prEvent_eq _
  change ENNReal.ofReal (discreteTVDist
    ((fun ab : A × B => observeLeft ab.2) <$> instrumented) (observeRight <$> right)) ≤
      Pr{let ab ← instrumented}[¬ good ab.1] at bound
  rwa [output, event] at bound

end OracleComp.MeasureRelational
