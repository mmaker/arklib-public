/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.EvalDist.EvalDistEq

public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.FiniteSupport
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Permutation.Subdistribution
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.MeasureRelational

/-!
# Retained execution in the DSFS hybrid proof

Compare the laws of retained executions by restricting each game to its good event.
The comparison preserves the successful outputs and tracks discarded mass through `OptionT`.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

open OracleComp.ProgramLogic.Relational

namespace OracleComp.Subdistribution

/-! ## Exact terminal restriction and native common mass -/

variable {E G Ω S T A ι σ : Type} {spec : OracleSpec ι}

/-- Artificially discard rejected executions, retaining the entire original observed value.
In particular an original Option-valued result remains an inner value. -/
def retain {α β : Type} (p : ProbComp α) (good : α → Prop) [DecidablePred good]
    (observe : α → β) : OptionT ProbComp β :=
  OptionT.mk ((fun a => if good a then some (observe a) else none) <$> p)

/-- Exact event mass of the retained subcomputation; there is no normalization. -/
theorem retain_event {α β : Type} (p : ProbComp α) (good : α → Prop) [DecidablePred good]
    (observe : α → β) (event : β → Prop) :
    Pr{let b ← retain p good observe}[event b] =
      Pr{let a ← p}[good a ∧ event (observe a)] := by
  rw [OptionT.prEvent_eq_run]
  change Pr{let value ← (fun a => if good a then some (observe a) else none) <$> p}[
    value.elim False event] = _
  rw [prEvent_map]
  exact prEvent_congr p _ _ fun a => by by_cases h : good a <;> simp [h]

/-- The only added failure is rejection by the original bad event. -/
theorem retain_failure {α β : Type} (p : ProbComp α) (good : α → Prop) [DecidablePred good]
    (observe : α → β) :
    Pr{let o ← (retain p good observe).run}[o = none] = Pr{let a ← p}[¬good a] := by
  change Pr{let o ← (fun a => if good a then some (observe a) else none) <$> p}[o = none] = _
  rw [prEvent_map]
  exact prEvent_congr p _ _ fun a => by by_cases h : good a <;> simp [h]

/-- Observing a retained execution is the same artificial killing followed by observation. -/
theorem map_retain {α β : Type} (p : ProbComp α) (good : α → Prop) [DecidablePred good]
    (observe : α → β) : observe <$> retain p good id = retain p good observe := by
  apply OptionT.ext
  rw [OptionT.run_map]
  change (Option.map observe) <$> ((fun a => if good a then some a else none) <$> p) =
    (fun a => if good a then some (observe a) else none) <$> p
  rw [Functor.map_map]
  congr 1
  funext a
  by_cases h : good a <;> simp [h]

/-- Total original steps lifted without altering their answer/state values. Semantic abort,
if present, must be represented inside those values rather than as this artificial OptionT. -/
def liftedHandler (impl : QueryImpl spec (StateT σ ProbComp)) :
    QueryImpl spec (StateT σ (OptionT ProbComp)) :=
  ⟨fun q => StateT.mk fun s => OptionT.lift ((impl q).run s)⟩

/-- Lifting changes no native output/state measure. -/
theorem lifted_run_measure (impl : QueryImpl spec (StateT σ ProbComp)) {α : Type}
    (oa : OracleComp spec α) (s : σ) :
    (letI : MeasurableSpace (α × σ) := ⊤;
      𝒟[(simulateQ (liftedHandler impl) oa).run s] =
        𝒟[(simulateQ impl oa).run s]) := by
  let : MeasurableSpace (α × σ) := ⊤
  exact evalDist_simulateQ_run_congr (liftedHandler impl) impl
    (fun q s => evalDistEq_iff_evalDist_eq.mpr <| by
      let : MeasurableSpace (spec.Range q × σ) := ⊤
      change 𝒟[OptionT.lift ((impl q).run s)] = _
      exact OptionT.evalDist_lift _) oa s

/-- If `ghost` and `real` are coupled so that `ghost` is bad or its observation equals the
`real` output, then the good `ghost` mass at `w` is at most the `real` mass at `w`. -/
theorem good_output_le_of_coupling (ghost : ProbComp G) (real : ProbComp Ω)
    (bad : G → Prop) (observe : G → Ω)
    (coupled : RelTriple ghost real
      (fun g r => bad g ∨ observe g = r)) (w : Ω) :
    Pr{let g ← ghost}[¬bad g ∧ observe g = w] ≤ Pr{let r ← real}[r = w] := by
  let : MeasurableSpace G := ⊤
  let : MeasurableSpace Ω := ⊤
  obtain ⟨joint, hrel⟩ := relTriple_iff_relWP.1 coupled
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
    OracleComp.MeasureRelational.coupling_fst_apply joint MeasurableSet.of_discrete,
    OracleComp.MeasureRelational.coupling_snd_apply joint MeasurableSet.of_discrete]
  apply measure_mono_ae
  filter_upwards [hrel] with pair hp hg
  rcases hp with hb | ho
  · exact False.elim (hg.1 hb)
  · exact ho.symm.trans hg.2

/-- **Domination.** If `eager` and `ghost` have the same unnormalized good-output law and
`ghost` is coupled to `real` up to `badG`, then the distance between the observed `eager` and
`real` is at most the probability of `badE` in `eager`. -/
theorem discreteTVDist_le_eager_bad (eager : ProbComp E) (ghost : ProbComp G) (real : ProbComp Ω)
    (badE : E → Prop) (badG : G → Prop) [DecidablePred badE] [DecidablePred badG]
    (observeE : E → Ω) (observeG : G → Ω)
    (good_law : retain eager (fun e => ¬badE e) observeE =ᵈ retain ghost (fun g => ¬badG g)
      observeG)
    (ghost_real : RelTriple ghost real
      (fun g r => badG g ∨ observeG g = r)) :
    discreteTVDist (observeE <$> eager) real ≤ (Pr{let e ← eager}[badE e]).toReal := by
  let common := retain eager (fun e => ¬badE e) observeE
  have left_dom (w : Ω) :
      Pr{let y ← common}[y = w] ≤
        Pr{let y ← (liftM (observeE <$> eager) : OptionT ProbComp Ω)}[y = w] := by
    change _ ≤ Pr{let y ← OptionT.lift (observeE <$> eager)}[y = w]
    rw [OptionT.prEvent_lift, prEvent_map]
    exact (retain_event eager (fun e => ¬badE e) observeE (fun y => y = w)).le.trans
      (prEvent_mono eager _ _ fun _ h => h.2)
  have right_dom (w : Ω) :
      Pr{let y ← common}[y = w] ≤
        Pr{let y ← (liftM real : OptionT ProbComp Ω)}[y = w] := by
    change _ ≤ Pr{let y ← OptionT.lift real}[y = w]
    rw [OptionT.prEvent_lift]
    have h := good_law.prEvent_eq (fun y => y = w)
    change Pr{let y ← retain eager (fun e => ¬badE e) observeE}[y = w] = _ at h
    rw [h, retain_event]
    exact good_output_le_of_coupling ghost real badG observeG ghost_real w
  have h := Subdistribution.discreteTVDist_le_failure_of_common
    (liftM (observeE <$> eager)) (liftM real) common left_dom right_dom
  rw [OptionT.discreteTVDist_run_liftM] at h
  simpa only [common, retain_failure, not_not] using h

lemma evalDist_eq_of_run_eq {A : Type} (mx my : OptionT ProbComp A) (equal : mx.run =ᵈ my.run) :
    (letI : MeasurableSpace A := ⊤; 𝒟[mx] = 𝒟[my]) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (Option A) := ⊤
  apply evalDist_eq_of_prEvent_eq_eq _ _
    (OptionT.support_finite_of_run _ (support_finite _))
    (OptionT.support_finite_of_run _ (support_finite _))
  intro value
  rw [OptionT.prEvent_eq_run, OptionT.prEvent_eq_run]
  exact equal.prEvent_eq _

/-- A total stochastic observation transports the unnormalized restriction along a
supported event equivalence. Its own samples and the original result remain correlated. -/
lemma retain_bind_observe {A B : Type} (p : ProbComp A) (F : A → ProbComp B)
    (goodA : A → Prop) (goodB : B → Prop) [DecidablePred goodA] [DecidablePred goodB]
    (compatible : ∀ a b, b ∈ support (F a) → (goodB b ↔ goodA a)) :
    (letI : MeasurableSpace B := ⊤;
      𝒟[retain p goodA id >>= fun a => OptionT.lift (F a)] =
        𝒟[retain (p >>= F) goodB id]) := by
  let : MeasurableSpace B := ⊤
  have full : (letI : MeasurableSpace (Option B) := ⊤;
      𝒟[((retain p goodA id >>= fun a => OptionT.lift (F a)) : OptionT ProbComp _).run] =
        𝒟[(retain (p >>= F) goodB id).run]) := by
    let : MeasurableSpace (Option B) := ⊤
    simp only [retain, OptionT.run_bind, OptionT.run_mk, OptionT.run_lift,
      Option.elimM, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    apply evalDist_bind_congr_of_support
    intro a _
    by_cases good : goodA a
    · simp only [good, ite_true, Option.elim_some]
      apply evalDist_bind_congr_of_support
      intro b hb
      rw [Function.comp_apply, ite_eq_left ((compatible a b hb).mpr good)]
      rfl
    · simp only [good, ite_false, Option.elim_none]
      symm
      calc
        _ = 𝒟[F a >>= fun _ => pure (none : Option B)] := by
          apply evalDist_bind_congr_of_support
          intro b hb
          rw [Function.comp_apply, ite_eq_right (fun h => good ((compatible a b hb).mp h))]
        _ = _ := OracleComp.evalDist_bind_const _ _
  exact evalDist_eq_of_run_eq _ _ (evalDistEq_iff_evalDist_eq.mpr full)


/-- Restrict a partial native law without changing any retained coordinate. -/
def restrictPartial {A : Type} (mx : OptionT ProbComp A) (good : A → Prop)
    [DecidablePred good] : OptionT ProbComp A := do
  let a ← mx
  if good a then pure a else failure

lemma restrictPartial_measure {A : Type} (mx : OptionT ProbComp A) (good : A → Prop)
    [DecidablePred good] :
    (letI : MeasurableSpace A := ⊤;
      𝒟[restrictPartial mx good] = (𝒟[mx]).restrict {a | good a}) := by
  let : MeasurableSpace A := ⊤
  ext T hT
  rw [OptionT.evalDist_apply]
  have run : (restrictPartial mx good).run =
      (fun o => o.bind (fun a => if good a then some a else none)) <$> mx.run := by
    simp only [restrictPartial, OptionT.run_bind, Option.elimM,
      map_eq_bind_pure_comp]
    apply bind_congr
    intro o
    cases o with
    | none => rfl
    | some a => by_cases h : good a <;> simp [h]
  rw [run, evalDist_map_apply _ Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.restrict_apply hT, OptionT.evalDist_apply]
  congr 1
  ext o
  cases o with
  | none => simp
  | some a => by_cases h : good a <;> simp [h]

/-- A partial kernel discards exactly the source bad mass, using the joint target readout. -/
def maskedKernel {S T : Type} (K : S → ProbComp T) (goodT : T → Prop) [DecidablePred goodT]
    (s : S) : OptionT ProbComp T := retain (K s) goodT id

/-- Successful native steps are guarded after the query; an actual native abort may already
be represented by OptionT failure in the concrete direct-native implementation. -/
def retainedHandler {ι T : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT T ProbComp)) (good : T → Prop) [DecidablePred good] :
    QueryImpl spec (StateT T (OptionT ProbComp)) :=
  ⟨fun q => StateT.mk fun t => retain ((impl q).run t) (fun z => good z.2) id⟩

/-- The source handler need not be killed: a zero-mass kernel on bad states absorbs all
future bad source executions. This is a local statement and retains the whole answer/state law. -/
theorem masked_kernel {ι S T : Type} {spec : OracleSpec ι}
    (source : QueryImpl spec (StateT S ProbComp))
    (target : QueryImpl spec (StateT T ProbComp)) (K : S → ProbComp T)
    (goodS : S → Prop) (goodT : T → Prop) [DecidablePred goodT]
    (compatible : ∀ s t, t ∈ support (K s) → (goodT t ↔ goodS s))
    (absorbing : ∀ q s, ¬goodS s → ∀ z ∈ support ((source q).run s), ¬goodS z.2)
    (q : spec.Domain) (s : S)
    (clean : goodS s → (source q).run s >>= (fun z => K z.2 >>= fun t => pure (z.1, t)) =ᵈ
      K s >>= fun t => (target q).run t) :
    (letI : MeasurableSpace (spec.Range q × T) := ⊤;
      𝒟[(liftedHandler source q).run s >>= fun z =>
        maskedKernel K goodT z.2 >>= fun t => pure (z.1, t)] =
      𝒟[maskedKernel K goodT s >>= fun t => (retainedHandler target goodT q).run t]) := by
  let : MeasurableSpace (spec.Range q × T) := ⊤
  have full : (letI : MeasurableSpace (Option (spec.Range q × T)) := ⊤;
      𝒟[((liftedHandler source q).run s >>= fun z =>
        maskedKernel K goodT z.2 >>= fun t => pure (z.1, t)).run] =
      𝒟[(maskedKernel K goodT s >>= fun t => (retainedHandler target goodT q).run t).run]) := by
    let : MeasurableSpace (Option (spec.Range q × T)) := ⊤
    have finish (a : spec.Range q) (t : T) :
        (if goodT t then some t else none).elim (pure none)
          (fun x => (pure (some (a, x)) : ProbComp _)) =
          pure (if goodT t then some (a, t) else none) := by
      by_cases accepted : goodT t <;> simp [accepted]
    simp only [liftedHandler, retainedHandler, maskedKernel, retain, StateT.run_mk,
      OptionT.run_lift, OptionT.run_bind, OptionT.run_mk,
      OptionT.run_pure, Option.elimM, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply, id_eq, Option.elim_some, finish]
    by_cases hs : goodS s
    · have projected := ((clean hs).map
        (fun z : spec.Range q × T => if goodT z.2 then some z else none)).evalDist_eq
      calc
        _ = 𝒟[K s >>= fun t => (target q).run t >>= fun z =>
            pure (if goodT z.2 then some z else none)] := by
          simpa only [map_bind, map_pure, bind_map_left, Option.elim_some,
            map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using projected
        _ = _ := by
          apply evalDist_bind_congr_of_support
          intro t ht
          rw [ite_eq_left ((compatible s t ht).mpr hs)]
          rfl
    · have left : 𝒟[(source q).run s >>= fun z => K z.2 >>= fun t =>
          pure (if goodT t then some (z.1, t) else none)] =
        𝒟[(pure (none : Option (spec.Range q × T)) : ProbComp _)] := by
        calc
          _ = 𝒟[(source q).run s >>= fun _ => pure (none : Option (spec.Range q × T))] := by
            apply evalDist_bind_congr_of_support
            intro z hz
            calc
              _ = 𝒟[K z.2 >>= fun _ => pure (none : Option (spec.Range q × T))] := by
                apply evalDist_bind_congr_of_support
                intro t ht
                rw [ite_eq_right (fun h => absorbing q s hs z hz ((compatible z.2 t ht).mp h))]
              _ = _ := OracleComp.evalDist_bind_const _ _
          _ = _ := OracleComp.evalDist_bind_const _ _
      refine left.trans ?_
      symm
      calc
        _ = 𝒟[K s >>= fun _ => pure (none : Option (spec.Range q × T))] := by
          apply evalDist_bind_congr_of_support
          intro t ht
          rw [ite_eq_right (fun h => hs ((compatible s t ht).mp h))]
          rfl
        _ = _ := OracleComp.evalDist_bind_const _ _
  exact evalDist_eq_of_run_eq _ _ (evalDistEq_iff_evalDist_eq.mpr full)


theorem restrictPartial_good {A : Type} (mx : OptionT ProbComp A) (good : A → Prop)
    [DecidablePred good] {a : A} (ha : a ∈ support (restrictPartial mx good)) : good a := by
  simp only [restrictPartial, mem_support_bind_iff] at ha
  obtain ⟨b,_,hb⟩ := ha
  by_cases h : good b
  · simp only [h, ite_true, mem_support_pure_iff] at hb
    exact hb ▸ h
  · simp [h] at hb

def guardedPartialHandler {ι S : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT S (OptionT ProbComp)))
    (good : S → Prop) [DecidablePred good] : QueryImpl spec (StateT S (OptionT ProbComp)) :=
  ⟨fun q => StateT.mk fun s => restrictPartial ((impl q).run s) (fun z => good z.2)⟩

/-- Guarded native execution is exactly the original terminal-good joint submeasure.
The only hypothesis concerns local successful state transitions; native abort is already failure.
The initial guard handles zero-query computations from a bad initial state. -/
theorem guardedPartial_run_measure {ι S A : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT S (OptionT ProbComp)))
    (good : S → Prop) [DecidablePred good]
    (absorbing : ∀ q s, ¬good s → ∀ z ∈ support ((impl q).run s), ¬good z.2)
    (P : OracleComp spec A) (s : S) :
    (letI : MeasurableSpace (A × S) := ⊤;
      𝒟[if good s then (simulateQ (guardedPartialHandler impl good) P).run s else failure] =
        (𝒟[(simulateQ impl P).run s]).restrict {z | good z.2}) := by
  let : MeasurableSpace (A × S) := ⊤
  by_cases hs : good s
  · rw [ite_eq_left hs]
    have equal := evalDist_simulateQ_run_restrict_eq_of_good
      (guardedPartialHandler impl good) impl good
      (fun q s => by
        let : MeasurableSpace (spec.Range q × S) := ⊤
        rw [show (guardedPartialHandler impl good q).run s = restrictPartial ((impl q).run s)
          (fun z => good z.2) from rfl, restrictPartial_measure,
          Measure.restrict_restrict MeasurableSet.of_discrete]
        simp) absorbing P s
    have all_good :
        ∀ z ∈ support ((simulateQ (guardedPartialHandler impl good) P).run s), good z.2 := by
      intro z hz
      exact simulateQ_run_preservesInv (guardedPartialHandler impl good) good
        (fun q s _ z hz => restrictPartial_good ((impl q).run s) (fun z => good z.2) hz)
        P s hs _ hz
    have almost : ∀ᵐ z ∂𝒟[(simulateQ (guardedPartialHandler impl good) P).run s], good z.2 :=
      evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete all_good
    have unchanged :
        (𝒟[(simulateQ (guardedPartialHandler impl good) P).run s]).restrict {z | good z.2} =
          𝒟[(simulateQ (guardedPartialHandler impl good) P).run s] :=
      Measure.restrict_eq_self_of_ae_mem almost
    exact unchanged.symm.trans equal
  · rw [ite_eq_right hs]
    rw [show 𝒟[(failure : OptionT ProbComp (A × S))] = 0 from by simp]
    ext T hT
    rw [Measure.restrict_apply hT]
    change 0 = 𝒟[(simulateQ impl P).run s] (T ∩ {z | good z.2})
    symm
    apply evalDist.apply_eq_zero_of_disjoint_support _ (hT.inter MeasurableSet.of_discrete)
    intro z hz good_z
    exact simulateQ_run_preservesInv impl (fun s => ¬good s) absorbing P s hs _ hz good_z.2


/-- Restriction commutes with adaptive bind when rejected values cannot become accepted. -/
lemma restrictPartial_bind {A B : Type} (mx : OptionT ProbComp A) (f : A → OptionT ProbComp B)
    (goodA : A → Prop) (goodB : B → Prop) [DecidablePred goodA] [DecidablePred goodB]
    (absorbing : ∀ a ∈ support mx, ¬goodA a → ∀ b ∈ support (f a), ¬goodB b) :
    (letI : MeasurableSpace B := ⊤;
      𝒟[restrictPartial mx goodA >>= fun a => restrictPartial (f a) goodB] =
      𝒟[restrictPartial (mx >>= f) goodB]) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  rw [show restrictPartial (mx >>= f) goodB = mx >>= fun a => restrictPartial (f a) goodB by
    simp only [restrictPartial, bind_assoc]]
  rw [show restrictPartial mx goodA = mx >>= fun a => if goodA a then pure a else failure from rfl,
    bind_assoc]
  change 𝒟[mx >>= fun a => (if goodA a then pure a else failure) >>= fun a =>
      restrictPartial (f a) goodB] = 𝒟[mx >>= fun a => restrictPartial (f a) goodB]
  apply evalDist_bind_congr_ae _ _ _ Measurable.of_discrete Measurable.of_discrete
  apply evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete
  intro a ha
  by_cases h : goodA a
  · simp [h]
  · simp only [h, ite_false, failure_bind]
    rw [restrictPartial_measure]
    have zero : 𝒟[f a] {b | goodB b} = 0 :=
      evalDist.apply_eq_zero_of_disjoint_support _ MeasurableSet.of_discrete
        (fun b hb hg => absorbing a ha h b hb hg)
    rw [Measure.restrict_eq_zero.mpr zero]
    simp


end OracleComp.Subdistribution
