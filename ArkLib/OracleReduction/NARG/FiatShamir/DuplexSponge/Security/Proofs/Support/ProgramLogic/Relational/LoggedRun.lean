/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.OracleComp.SimSemantics.StateT.Measure

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.MeasureRelational
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-!
# Logged stateful interpretation and relational inductions through simulator towers

`loggedRun impl s X` interprets an oracle computation `X` first through `loggingOracle`
(recording the raw query log) and then through a stateful implementation `impl` from an
initial state `s`, producing the (value, raw log, final state) triple in the base monad.
This is the common outer shape of the hybrid-game phases of [CO25, §5.8]
(`(simulateQ impl ((simulateQ loggingOracle X).run)).run s`).

Relational judgments are VCVio's couplings, `RelTriple`.
The relational lemmas `relTriple_loggedRun_inj_stateT_optionT` (one inner `StateT` layer plus a
target-spec injection, with a query guard) and `relTriple_loggedRun_stateT₂_optionT` (two inner
`StateT` layers) couple two such towers over a *common* source computation interpreted by two
different inner implementations, maintaining: equal simulator outputs, a `filterMap`-translation
relation between the raw logs, and fixed handler states.

Upstreaming candidate for `VCVio.ProgramLogic.Relational`.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleSpec OracleComp OracleComp.MeasureRelational

namespace OracleComp.ProgramLogic.Relational

variable {ι ιT : Type} {spec : OracleSpec ι} {specT : OracleSpec ιT} {σ : Type} {α β : Type}

/-- Interpret `X` under `loggingOracle` and then a stateful implementation `impl` from initial
state `s`. -/
def loggedRun (impl : QueryImpl spec (StateT σ (OracleComp specT))) (s : σ)
    (X : OracleComp spec α) : OracleComp specT ((α × QueryLog spec) × σ) :=
  (simulateQ impl ((simulateQ loggingOracle X).run)).run s

@[simp]
lemma loggedRun_pure (impl : QueryImpl spec (StateT σ (OracleComp specT))) (s : σ) (x : α) :
    loggedRun impl s (pure x) = pure ((x, []), s) := by
  simp [loggedRun, List.empty_eq]

/-- Mapping a source result preserves its full chronological log and final handler state. -/
lemma loggedRun_map (impl : QueryImpl spec (StateT σ (OracleComp specT))) (s : σ)
    (f : α → β) (X : OracleComp spec α) :
    loggedRun impl s (f <$> X) =
      (fun r => ((f r.1.1, r.1.2), r.2)) <$> loggedRun impl s X := by
  simp only [loggedRun, simulateQ_map, WriterT.run_map, StateT.run_map]

lemma loggedRun_bind (impl : QueryImpl spec (StateT σ (OracleComp specT))) (s : σ)
    (A : OracleComp spec α) (B : α → OracleComp spec β) :
    loggedRun impl s (A >>= B) = loggedRun impl s A >>= fun r =>
      (fun r' => ((r'.1.1, r.1.2 ++ r'.1.2), r'.2)) <$> loggedRun impl r.2 (B r.1.1) := by
  simp only [loggedRun, simulateQ_bind, WriterT.run_bind', simulateQ_map, StateT.run_bind,
    StateT.run_map]
  refine bind_congr fun r => ?_
  simp [Prod.map]

/-- Forgetting the query log commutes with stateful interpretation. -/
lemma loggedRun_fst (impl : QueryImpl spec (StateT σ (OracleComp specT)))
    (X : OracleComp spec α) (s : σ) :
    (fun r => (r.1.1, r.2)) <$>
      (simulateQ impl ((simulateQ loggingOracle X).run)).run s = (simulateQ impl X).run s := by
  have h := congrArg (fun Y => (simulateQ impl Y).run s)
    (loggingOracle.fst_map_run_simulateQ X)
  simpa only [simulateQ_map, StateT.run_map] using h

/-- A supported logged execution can only return values supported by the source computation.
Neither forgetting the handler state nor forgetting the log introduces new values. -/
lemma mem_support_of_mem_support_loggedRun
    (impl : QueryImpl spec (StateT σ (OracleComp specT))) (s : σ)
    (X : OracleComp spec α) {r : (α × QueryLog spec) × σ}
    (hr : r ∈ support (loggedRun impl s X)) : r.1.1 ∈ support X := by
  have hlog : r.1 ∈ support ((simulateQ loggingOracle X).run) :=
    mem_support_of_mem_support_simulateQ_run impl _ s hr
  rw [← loggingOracle.fst_map_run_simulateQ X, support_map]
  exact ⟨r.1, hlog, rfl⟩

lemma loggedRun_query (impl : QueryImpl spec (StateT σ (OracleComp specT))) (s : σ)
    (t : spec.Domain) :
    loggedRun impl s (liftM (OracleSpec.query (spec := spec) t) : OracleComp spec (spec.Range t))
      = (impl t).run s >>= fun r => pure ((r.1, [⟨t, r.1⟩]), r.2) := by
  simp only [loggedRun, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    loggingOracle, QueryImpl.run_withLogging_apply, QueryImpl.id'_apply,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]

/-! ## Exact composition through a logged handler

The joint state retains the inner state, chronological query log and outer state.
For abortable inner handlers, the outer state and log sit below `OptionT`, so queries
performed before a semantic abort remain observable.
-/

section LoggedComposition

variable {ι κ η M S A : Type} {src : OracleSpec ι} {mid : OracleSpec κ}
  {target : OracleSpec η}

/-- Compose an inner stateful handler with a logged outer handler, retaining both states
and appending each query fragment to the chronological log. -/
def composeLogged (inner : QueryImpl src (StateT M (OracleComp mid)))
    (outer : QueryImpl mid (StateT S (OracleComp target))) :
    QueryImpl src (StateT (M × QueryLog mid × S) (OracleComp target)) :=
  ⟨fun q => StateT.mk fun initial => do
    let result ← loggedRun outer initial.2.2 ((inner q).run initial.1)
    pure (result.1.1.1, result.1.1.2, initial.2.1 ++ result.1.2, result.2)⟩

theorem simulateQ_composeLogged_run (inner : QueryImpl src (StateT M (OracleComp mid)))
    (outer : QueryImpl mid (StateT S (OracleComp target)))
    (P : OracleComp src A) (m : M) (log : QueryLog mid) (s : S) :
    (simulateQ (composeLogged inner outer) P).run (m, log, s) =
      (fun r => (r.1.1.1, r.1.1.2, log ++ r.1.2, r.2)) <$>
        loggedRun outer s ((simulateQ inner P).run m) := by
  induction P using OracleComp.inductionOn generalizing m log s with
  | pure a => simp
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      loggedRun_bind, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    have hcompose : ((composeLogged inner outer q).run (m, log, s)) =
        (do
          let result ← loggedRun outer s ((inner q).run m)
          pure (result.1.1.1, result.1.1.2, log ++ result.1.2, result.2)) := rfl
    rw [hcompose]
    simp only [bind_assoc, pure_bind]
    apply bind_congr
    intro result
    rw [ih]
    simp only [map_eq_bind_pure_comp]
    apply bind_congr
    intro final
    simp only [List.append_assoc, Function.comp_apply]

variable {ι κ η Q M S A : Type} {src : OracleSpec ι} {mid : OracleSpec κ}
  {target : OracleSpec η}

end LoggedComposition

/-- A computation making no `p`-queries at all satisfies the zero-budget `p`-bound.  Used to
instantiate guard-restricted relational inductions with the trivial guard `G := fun _ => True`. -/
lemma isQueryBoundP_zero_of_forall_not {p : ι → Prop} [DecidablePred p]
    (h : ∀ t, ¬ p t) (oa : OracleComp spec α) : IsQueryBoundP oa p 0 := by
  exact (isQueryBoundP_congr_pred (fun t => iff_false_intro (h t))).mpr
    (isQueryBoundP_false oa 0)

/-- `OptionT.run` of a `liftM`-headed bind is the plain base-monad bind: a lifted computation
cannot abort, so the `OptionT` short-circuit on the head is vacuous.  Used to turn an
`AbortComp` game skeleton whose statements are all lifted base-monad runs into a bind chain in
the base monad (where the `relTriple_simRun_*` calculus applies). -/
lemma optionT_run_liftM_bind (A : OracleComp spec α) (K : α → OptionT (OracleComp spec) β) :
    OptionT.run ((liftM A : OptionT (OracleComp spec) α) >>= K)
      = A >>= fun a => OptionT.run (K a) := by
  exact OptionT.run_bind_lift A K

/-- `StateT.run'` as an explicit `Prod.fst`-map of `StateT.run`, in the shape consumed by
`relTriple_map`. -/
lemma stateT_run'_eq_map {M : Type → Type} [Monad M] {σ' : Type}
    (x : StateT σ' M α) (s : σ') : x.run' s = Prod.fst <$> x.run s := rfl

section Structural

variable {ιW₂ ιW₃ ιT₂ ιT₃ : Type}
  {specW₂ : OracleSpec ιW₂} {specW₃ : OracleSpec ιW₃}
  {specT₂ : OracleSpec ιT₂} {specT₃ : OracleSpec ιT₃}
  [AnswerMeasure specT₂] [AnswerMeasure specT₃]
  [∀ t, Finite (specT₂.Range t)] [∀ t, Finite (specT₃.Range t)]
  {σ₂ σ₃ : Type}
  {impl₂ : QueryImpl specW₂ (StateT σ₂ (OracleComp specT₂))}
  {impl₃ : QueryImpl specW₃ (StateT σ₃ (OracleComp specT₃))}
  {tr : ((t : specW₂.Domain) × specW₂.Range t) → Option ((t : specW₃.Domain) × specW₃.Range t)}
  {c₂ : σ₂} {c₃ : σ₃}

/-- `pure` rule for the log-translation relation between two `loggedRun` towers. -/
lemma relTriple_loggedRun_pure {α β : Type} {R : α → β → Prop} {x : α} {y : β} (h : R x y) :
    RelTriple (loggedRun impl₂ c₂ (pure x)) (loggedRun impl₃ c₃ (pure y))
      (fun r₂ r₃ => R r₂.1.1 r₃.1.1 ∧ r₃.1.2 = r₂.1.2.filterMap tr ∧
        r₂.2 = c₂ ∧ r₃.2 = c₃) := by
  simp only [loggedRun_pure]
  exact relTriple_pure_pure ⟨h, by simp, rfl, rfl⟩

/-- A query coupling lifts to logged execution when the answered entries translate and the
handlers restore their initial states. This separates the answer coupling from log bookkeeping. -/
lemma relTriple_loggedRun_query
    (q₂ : specW₂.Domain) (q₃ : specW₃.Domain)
    {R : specW₂.Range q₂ → specW₃.Range q₃ → Prop}
    (h : RelTriple ((impl₂ q₂).run c₂) ((impl₃ q₃).run c₃)
      (fun a b => R a.1 b.1 ∧ tr ⟨q₂, a.1⟩ = some ⟨q₃, b.1⟩ ∧
        a.2 = c₂ ∧ b.2 = c₃)) :
    RelTriple
      (loggedRun impl₂ c₂ (liftM (OracleSpec.query (spec := specW₂) q₂)))
      (loggedRun impl₃ c₃ (liftM (OracleSpec.query (spec := specW₃) q₃)))
      (fun r₂ r₃ => R r₂.1.1 r₃.1.1 ∧ r₃.1.2 = r₂.1.2.filterMap tr ∧
        r₂.2 = c₂ ∧ r₃.2 = c₃) := by
  rw [loggedRun_query, loggedRun_query]
  refine relTriple_bind h ?_
  rintro ⟨a, s₂⟩ ⟨b, s₃⟩ ⟨hab, htr, hs₂, hs₃⟩
  exact relTriple_pure_pure ⟨hab, by simp [htr], hs₂, hs₃⟩

/-- `bind` rule for the log-translation relation between two `loggedRun` towers: the head
computations must restore the handler states and translate their log fragments, and then so
must every pair of continuations selected by the head's output relation.  The `filterMap`
translation composes over the appended log fragments (`List.filterMap_append`). -/
lemma relTriple_loggedRun_bind {α β γ γ' : Type}
    {A₂ : OracleComp specW₂ α} {A₃ : OracleComp specW₃ β}
    {K₂ : α → OracleComp specW₂ γ} {K₃ : β → OracleComp specW₃ γ'}
    {R : α → β → Prop} {S : γ → γ' → Prop}
    (hA : RelTriple (loggedRun impl₂ c₂ A₂) (loggedRun impl₃ c₃ A₃)
      (fun r₂ r₃ => R r₂.1.1 r₃.1.1 ∧ r₃.1.2 = r₂.1.2.filterMap tr ∧
        r₂.2 = c₂ ∧ r₃.2 = c₃))
    (hK : ∀ a b, R a b →
      RelTriple (loggedRun impl₂ c₂ (K₂ a)) (loggedRun impl₃ c₃ (K₃ b))
        (fun r₂ r₃ => S r₂.1.1 r₃.1.1 ∧ r₃.1.2 = r₂.1.2.filterMap tr ∧
          r₂.2 = c₂ ∧ r₃.2 = c₃)) :
    RelTriple (loggedRun impl₂ c₂ (A₂ >>= K₂)) (loggedRun impl₃ c₃ (A₃ >>= K₃))
      (fun r₂ r₃ => S r₂.1.1 r₃.1.1 ∧ r₃.1.2 = r₂.1.2.filterMap tr ∧
        r₂.2 = c₂ ∧ r₃.2 = c₃) := by
  rw [loggedRun_bind, loggedRun_bind]
  refine relTriple_bind hA ?_
  rintro ⟨⟨a, w₂⟩, s₂⟩ ⟨⟨b, w₃⟩, s₃⟩ ⟨hab, hw, hs₂, hs₃⟩
  dsimp only at hab hw hs₂ hs₃ ⊢
  subst hs₂ hs₃
  refine relTriple_map (relTriple_post_mono (hK a b hab) ?_)
  rintro ⟨⟨x, v₂⟩, t₂⟩ ⟨⟨y, v₃⟩, t₃⟩ ⟨hxy, hv, ht₂, ht₃⟩
  dsimp only at hxy hv ht₂ ht₃ ⊢
  exact ⟨hxy, by simp [hw, hv, List.filterMap_append], ht₂, ht₃⟩

/-- `pure` rule for a plain (non-logging) stateful interpretation with a read-only state. -/
lemma relTriple_simRun_pure {α β : Type} {R : α → β → Prop} {x : α} {y : β} (h : R x y) :
    RelTriple ((simulateQ impl₂ (pure x : OracleComp specW₂ α)).run c₂)
      ((simulateQ impl₃ (pure y : OracleComp specW₃ β)).run c₃)
      (fun r₂ r₃ => R r₂.1 r₃.1 ∧ r₂.2 = c₂ ∧ r₃.2 = c₃) := by
  simp only [simulateQ_pure, StateT.run_pure]
  exact relTriple_pure_pure ⟨h, rfl, rfl⟩

/-- `bind` rule for a plain (non-logging) stateful interpretation with a read-only state. -/
lemma relTriple_simRun_bind {α β γ γ' : Type}
    {A₂ : OracleComp specW₂ α} {A₃ : OracleComp specW₃ β}
    {K₂ : α → OracleComp specW₂ γ} {K₃ : β → OracleComp specW₃ γ'}
    {R : α → β → Prop} {S : γ → γ' → Prop}
    (hA : RelTriple ((simulateQ impl₂ A₂).run c₂) ((simulateQ impl₃ A₃).run c₃)
      (fun r₂ r₃ => R r₂.1 r₃.1 ∧ r₂.2 = c₂ ∧ r₃.2 = c₃))
    (hK : ∀ a b, R a b →
      RelTriple ((simulateQ impl₂ (K₂ a)).run c₂) ((simulateQ impl₃ (K₃ b)).run c₃)
        (fun r₂ r₃ => S r₂.1 r₃.1 ∧ r₂.2 = c₂ ∧ r₃.2 = c₃)) :
    RelTriple ((simulateQ impl₂ (A₂ >>= K₂)).run c₂)
      ((simulateQ impl₃ (A₃ >>= K₃)).run c₃)
      (fun r₂ r₃ => S r₂.1 r₃.1 ∧ r₂.2 = c₂ ∧ r₃.2 = c₃) := by
  simp only [simulateQ_bind, StateT.run_bind]
  refine relTriple_bind hA ?_
  rintro ⟨a, s₂⟩ ⟨b, s₃⟩ ⟨hab, hs₂, hs₃⟩
  dsimp only at hab hs₂ hs₃ ⊢
  subst hs₂ hs₃
  exact hK a b hab

end Structural

section RelationalInductions

variable {ιS ιN₂ ιN₃ ιW₂ ιW₃ ιT₂ ιT₃ : Type}
  {specS : OracleSpec ιS} {specN₂ : OracleSpec ιN₂} {specN₃ : OracleSpec ιN₃}
  {specW₂ : OracleSpec ιW₂} {specW₃ : OracleSpec ιW₃}
  {specT₂ : OracleSpec ιT₂} {specT₃ : OracleSpec ιT₃}
  [AnswerMeasure specT₂] [AnswerMeasure specT₃]
  [∀ t, Finite (specT₂.Range t)] [∀ t, Finite (specT₃.Range t)]
  {M Q σ₂ σ₃ : Type}

/-- **Guard-restricted relational induction through a
`simulateQ`/`StateT`/`OptionT`/injection/logging tower.**

A common source computation `oa` is interpreted on each side by an inner simulator
`implSᵢ` (into `StateT M (OptionT (OracleComp specNᵢ))`), run from a common inner state `m`,
injected into a wider spec by `injᵢ`, and finally interpreted under `loggingOracle` plus a
stateful handler `implᵢ` from a fixed handler state `cᵢ` (`loggedRun`).

Given the per-query coupling obligation for every source index satisfying the guard `G` —
equal simulator outputs, raw logs related by `List.filterMap tr`, handler states restored —
and a proof that `oa` makes no queries outside `G`, the same relation holds for the full runs. -/
theorem relTriple_loggedRun_inj_stateT_optionT
    (implS₂ : QueryImpl specS (StateT M (OptionT (OracleComp specN₂))))
    (implS₃ : QueryImpl specS (StateT M (OptionT (OracleComp specN₃))))
    (inj₂ : QueryImpl specN₂ (OracleComp specW₂))
    (inj₃ : QueryImpl specN₃ (OracleComp specW₃))
    (impl₂ : QueryImpl specW₂ (StateT σ₂ (OracleComp specT₂)))
    (impl₃ : QueryImpl specW₃ (StateT σ₃ (OracleComp specT₃)))
    (tr : ((t : specW₂.Domain) × specW₂.Range t) → Option ((t : specW₃.Domain) × specW₃.Range t))
    (c₂ : σ₂) (c₃ : σ₃)
    (G : ιS → Prop) [DecidablePred G]
    (himpl : ∀ (t : specS.Domain), G t → ∀ (m : M),
      RelTriple
        (loggedRun impl₂ c₂ (simulateQ inj₂ (((implS₂ t).run m).run)))
        (loggedRun impl₃ c₃ (simulateQ inj₃ (((implS₃ t).run m).run)))
        (fun r₂ r₃ => r₂.1.1 = r₃.1.1 ∧ r₃.1.2 = r₂.1.2.filterMap tr ∧
          r₂.2 = c₂ ∧ r₃.2 = c₃))
    {α : Type} (oa : OracleComp specS α)
    (hoa : IsQueryBoundP oa (fun t => ¬ G t) 0) (m : M) :
    RelTriple
      (loggedRun impl₂ c₂ (simulateQ inj₂ (((simulateQ implS₂ oa).run m).run)))
      (loggedRun impl₃ c₃ (simulateQ inj₃ (((simulateQ implS₃ oa).run m).run)))
      (fun r₂ r₃ => r₂.1.1 = r₃.1.1 ∧ r₃.1.2 = r₂.1.2.filterMap tr ∧
        r₂.2 = c₂ ∧ r₃.2 = c₃) := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, OptionT.run_pure, loggedRun_pure]
      exact relTriple_pure_pure ⟨rfl, by simp, rfl, rfl⟩
  | query_bind t k ih =>
      have ⟨hGt, hrest⟩ : G t ∧ ∀ u, IsQueryBoundP (k u) (fun t => ¬ G t) 0 := by
        simpa using hoa
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, OptionT.run_bind, Option.elimM]
      refine relTriple_loggedRun_bind (R := (· = ·)) (himpl t hGt m) ?_
      rintro o _ rfl
      cases o with
      | none =>
          simp only [Option.elim_none, simulateQ_pure]
          exact relTriple_loggedRun_pure rfl
      | some um =>
          simpa only [Option.elim_some] using ih um.1 (hrest um.1) um.2

/-- **Relational induction through a two-`StateT`-layer `simulateQ`/`OptionT`/logging tower.**

Same coupling shape as `relTriple_loggedRun_inj_stateT_optionT`, but with the inner simulator
carrying two state layers (`StateT Q (StateT M ·)`, e.g. the `D2SQueryState` plus memo layers of
`d2fOuterImpl`) and its target spec already being the wide (logged) spec. -/
theorem relTriple_loggedRun_stateT₂_optionT
    (implS₂ : QueryImpl specS (StateT Q (StateT M (OptionT (OracleComp specW₂)))))
    (implS₃ : QueryImpl specS (StateT Q (StateT M (OptionT (OracleComp specW₃)))))
    (impl₂ : QueryImpl specW₂ (StateT σ₂ (OracleComp specT₂)))
    (impl₃ : QueryImpl specW₃ (StateT σ₃ (OracleComp specT₃)))
    (tr : ((t : specW₂.Domain) × specW₂.Range t) → Option ((t : specW₃.Domain) × specW₃.Range t))
    (c₂ : σ₂) (c₃ : σ₃)
    (G : ιS → Prop) [DecidablePred G]
    (himpl : ∀ (t : specS.Domain), G t → ∀ (q : Q) (m : M),
      RelTriple
        (loggedRun impl₂ c₂ ((((implS₂ t).run q).run m).run))
        (loggedRun impl₃ c₃ ((((implS₃ t).run q).run m).run))
        (fun r₂ r₃ => r₂.1.1 = r₃.1.1 ∧ r₃.1.2 = r₂.1.2.filterMap tr ∧
          r₂.2 = c₂ ∧ r₃.2 = c₃))
    {α : Type} (oa : OracleComp specS α)
    (hoa : IsQueryBoundP oa (fun t => ¬ G t) 0) (q : Q) (m : M) :
    RelTriple
      (loggedRun impl₂ c₂ ((((simulateQ implS₂ oa).run q).run m).run))
      (loggedRun impl₃ c₃ ((((simulateQ implS₃ oa).run q).run m).run))
      (fun r₂ r₃ => r₂.1.1 = r₃.1.1 ∧ r₃.1.2 = r₂.1.2.filterMap tr ∧
        r₂.2 = c₂ ∧ r₃.2 = c₃) := by
  induction oa using OracleComp.inductionOn generalizing q m with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, OptionT.run_pure, loggedRun_pure]
      exact relTriple_pure_pure ⟨rfl, by simp, rfl, rfl⟩
  | query_bind t k ih =>
      have ⟨hGt, hrest⟩ : G t ∧ ∀ u, IsQueryBoundP (k u) (fun t => ¬ G t) 0 := by
        simpa using hoa
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, OptionT.run_bind, Option.elimM]
      refine relTriple_loggedRun_bind (R := (· = ·)) (himpl t hGt q m) ?_
      rintro o _ rfl
      cases o with
      | none =>
          simp only [Option.elim_none]
          exact relTriple_loggedRun_pure rfl
      | some um =>
          simpa only [Option.elim_some] using ih um.1.1 (hrest um.1.1) um.1.2 um.2

end RelationalInductions

end OracleComp.ProgramLogic.Relational

/-!
# State-relation form of the logged relational tower induction

`relTriple_loggedRun_stateT₂_optionT` couples two simulator towers over a
common source computation under two strong restrictions: the inner simulator state type is
*shared* on both sides, and the handler states are *restored* after every step
(`r₂.2 = c₂ ∧ r₃.2 = c₃`).  Both fail for lazily-sampling handlers: there the handler state
is a growing cache, and the two sides may carry structurally different inner memo states.

This file generalizes the induction along both axes.  The two sides carry inner states of
distinct types `M₂`/`M₃` and handler states of distinct types `σ₂`/`σ₃`, coupled by a single
**joint** invariant `R : M₂ × σ₂ → M₃ × σ₃ → Prop` — joint because a lazy handler's cache and
the inner memo constrain each other (e.g. "the memo agrees with the cache, and the second
cache is the image of the first"). The invariant is required, and re-established, only on the
non-aborting branch: when the `OptionT` layer fails, both sides fail together, and the final
handler states need not satisfy the joint invariant.

* `LoggedRunProjPost` — the coupled postcondition (equal simulator values and inner `Q` state,
  projection-paired raw logs, `R`-related state pairs on the `some` branch).
* `relTriple_loggedRun_stateT₂_optionT_of_rel_proj` — the induction.

Upstreaming candidate for `VCVio.ProgramLogic.Relational`.
-/

universe u

open OracleSpec OracleComp OracleComp.MeasureRelational

namespace OracleComp.ProgramLogic.Relational

section ProjLogRelation

/-! ## Two-sided log-projection variants

The fixed-state rules above relate the two raw logs by a one-sided `filterMap`
translation (`log₃ = log₂.filterMap tr`).  That fails when the *right* run makes auxiliary
queries the left run performs inside its handler (e.g. `Hyb₂`'s in-game `ψ⁻¹` unit-sampling
vs. `Hyb₁.₅`'s handler-internal fiber draw): the right log then has entries with no left
preimage.  The lemmas below relate the logs by a **pair of projections** instead —
`log₂.filterMap pr₂ = log₃.filterMap pr₃` — which both drops asymmetric auxiliary entries and
translates the surviving ones into a common target. -/

variable {ιS ιN₂ ιN₃ ιW₂ ιW₃ ιT₂ ιT₃ ιP : Type}
  {specS : OracleSpec ιS} {specN₂ : OracleSpec ιN₂} {specN₃ : OracleSpec ιN₃}
  {specW₂ : OracleSpec ιW₂} {specW₃ : OracleSpec ιW₃}
  {specT₂ : OracleSpec ιT₂} {specT₃ : OracleSpec ιT₃}
  {specP : OracleSpec ιP}
  [AnswerMeasure specT₂] [AnswerMeasure specT₃]
  [∀ t, Finite (specT₂.Range t)] [∀ t, Finite (specT₃.Range t)]
  {Q M₂ M₃ σ₂ σ₃ : Type}

/-- Coupled postcondition of a two-sided `loggedRun` over a `StateT Q (StateT Mᵢ (OptionT ·))`
tower, with the raw logs identified through a pair of projections into a common entry type:
`log₂.filterMap pr₂ = log₃.filterMap pr₃`, and either both sides aborted, or both produced the
same simulator value and inner `Q` state with `R`-related `(inner state, handler state)`
pairs. -/
def LoggedRunProjPost (R : M₂ × σ₂ → M₃ × σ₃ → Prop)
    (pr₂ : ((t : specW₂.Domain) × specW₂.Range t) →
      Option ((t : specP.Domain) × specP.Range t))
    (pr₃ : ((t : specW₃.Domain) × specW₃.Range t) →
      Option ((t : specP.Domain) × specP.Range t))
    {β : Type}
    (r₂ : (Option ((β × Q) × M₂) × QueryLog specW₂) × σ₂)
    (r₃ : (Option ((β × Q) × M₃) × QueryLog specW₃) × σ₃) : Prop :=
  r₂.1.2.filterMap pr₂ = r₃.1.2.filterMap pr₃ ∧
    ((r₂.1.1 = none ∧ r₃.1.1 = none) ∨
      ∃ (v : β) (q : Q) (m₂ : M₂) (m₃ : M₃),
        r₂.1.1 = some ((v, q), m₂) ∧ r₃.1.1 = some ((v, q), m₃) ∧
          R (m₂, r₂.2) (m₃, r₃.2))

/-- Joint-state projection form of `relTriple_loggedRun_stateT₂_optionT`: same structure, but the
raw logs are related by
`log₂.filterMap pr₂ = log₃.filterMap pr₃` instead of a one-sided translation. -/
theorem relTriple_loggedRun_stateT₂_optionT_of_rel_proj
    (implS₂ : QueryImpl specS (StateT Q (StateT M₂ (OptionT (OracleComp specW₂)))))
    (implS₃ : QueryImpl specS (StateT Q (StateT M₃ (OptionT (OracleComp specW₃)))))
    (impl₂ : QueryImpl specW₂ (StateT σ₂ (OracleComp specT₂)))
    (impl₃ : QueryImpl specW₃ (StateT σ₃ (OracleComp specT₃)))
    (pr₂ : ((t : specW₂.Domain) × specW₂.Range t) →
      Option ((t : specP.Domain) × specP.Range t))
    (pr₃ : ((t : specW₃.Domain) × specW₃.Range t) →
      Option ((t : specP.Domain) × specP.Range t))
    (R : M₂ × σ₂ → M₃ × σ₃ → Prop)
    (himpl : ∀ (t : specS.Domain), ∀ (q : Q) (m₂ : M₂) (m₃ : M₃) (c₂ : σ₂) (c₃ : σ₃),
      R (m₂, c₂) (m₃, c₃) →
      RelTriple
        (loggedRun impl₂ c₂ ((((implS₂ t).run q).run m₂).run))
        (loggedRun impl₃ c₃ ((((implS₃ t).run q).run m₃).run))
        (LoggedRunProjPost R pr₂ pr₃))
    {α : Type} (oa : OracleComp specS α)
    (q : Q) (m₂ : M₂) (m₃ : M₃) (c₂ : σ₂) (c₃ : σ₃) (hR : R (m₂, c₂) (m₃, c₃)) :
    RelTriple
      (loggedRun impl₂ c₂ ((((simulateQ implS₂ oa).run q).run m₂).run))
      (loggedRun impl₃ c₃ ((((simulateQ implS₃ oa).run q).run m₃).run))
      (LoggedRunProjPost R pr₂ pr₃) := by
  induction oa using OracleComp.inductionOn generalizing q m₂ m₃ c₂ c₃ with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, OptionT.run_pure, loggedRun_pure]
      refine relTriple_pure_pure ⟨by simp, Or.inr ⟨x, q, m₂, m₃, rfl, rfl, hR⟩⟩
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, OptionT.run_bind, Option.elimM]
      rw [loggedRun_bind, loggedRun_bind]
      refine relTriple_bind (himpl t q m₂ m₃ c₂ c₃ hR) ?_
      rintro ⟨⟨o₂, w₂⟩, s₂'⟩ ⟨⟨o₃, w₃⟩, s₃'⟩ ⟨hw, hval⟩
      dsimp only at hw hval ⊢
      rcases hval with ⟨h₂, h₃⟩ | ⟨v, q', n₂, n₃, h₂, h₃, hR'⟩
      · subst h₂; subst h₃
        simp only [Option.elim_none, loggedRun_pure, map_pure]
        exact relTriple_pure_pure ⟨by simp [hw], Or.inl ⟨rfl, rfl⟩⟩
      · subst h₂; subst h₃
        simp only [Option.elim_some]
        refine relTriple_map
          (relTriple_post_mono (ih v q' n₂ n₃ s₂' s₃' hR') ?_)
        rintro ⟨⟨o₂', w₂'⟩, s₂''⟩ ⟨⟨o₃', w₃'⟩, s₃''⟩ ⟨hw', hval'⟩
        dsimp only at hw' hval' ⊢
        exact ⟨by simp [List.filterMap_append, hw, hw'], hval'⟩

/-- Coupled postcondition of a two-sided injected `loggedRun` over a
`StateT Mᵢ (OptionT ·)` tower with projection-paired logs. -/
def LoggedRunProjPost₁ (R : M₂ × σ₂ → M₃ × σ₃ → Prop)
    (pr₂ : ((t : specW₂.Domain) × specW₂.Range t) →
      Option ((t : specP.Domain) × specP.Range t))
    (pr₃ : ((t : specW₃.Domain) × specW₃.Range t) →
      Option ((t : specP.Domain) × specP.Range t))
    {β : Type}
    (r₂ : (Option (β × M₂) × QueryLog specW₂) × σ₂)
    (r₃ : (Option (β × M₃) × QueryLog specW₃) × σ₃) : Prop :=
  r₂.1.2.filterMap pr₂ = r₃.1.2.filterMap pr₃ ∧
    ((r₂.1.1 = none ∧ r₃.1.1 = none) ∨
      ∃ (v : β) (m₂ : M₂) (m₃ : M₃),
        r₂.1.1 = some (v, m₂) ∧ r₃.1.1 = some (v, m₃) ∧
          R (m₂, r₂.2) (m₃, r₃.2))

/-- **Injected, state-relation, projection-paired relational induction.**
A common source computation `oa` is interpreted on each side by an inner simulator `implSᵢ`
into `StateT Mᵢ (OptionT (OracleComp specNᵢ))`, injected into a wider spec by `injᵢ`, and run
under `loggingOracle` plus a stateful handler `implᵢ`.  The handler states and inner states
evolve, coupled by the joint invariant `R`; the raw logs are related by the projection pair
`(pr₂, pr₃)`. -/
theorem relTriple_loggedRun_inj_stateT_optionT_of_rel_proj
    (implS₂ : QueryImpl specS (StateT M₂ (OptionT (OracleComp specN₂))))
    (implS₃ : QueryImpl specS (StateT M₃ (OptionT (OracleComp specN₃))))
    (inj₂ : QueryImpl specN₂ (OracleComp specW₂))
    (inj₃ : QueryImpl specN₃ (OracleComp specW₃))
    (impl₂ : QueryImpl specW₂ (StateT σ₂ (OracleComp specT₂)))
    (impl₃ : QueryImpl specW₃ (StateT σ₃ (OracleComp specT₃)))
    (pr₂ : ((t : specW₂.Domain) × specW₂.Range t) →
      Option ((t : specP.Domain) × specP.Range t))
    (pr₃ : ((t : specW₃.Domain) × specW₃.Range t) →
      Option ((t : specP.Domain) × specP.Range t))
    (R : M₂ × σ₂ → M₃ × σ₃ → Prop)
    (himpl : ∀ (t : specS.Domain), ∀ (m₂ : M₂) (m₃ : M₃) (c₂ : σ₂) (c₃ : σ₃),
      R (m₂, c₂) (m₃, c₃) →
      RelTriple
        (loggedRun impl₂ c₂ (simulateQ inj₂ (((implS₂ t).run m₂).run)))
        (loggedRun impl₃ c₃ (simulateQ inj₃ (((implS₃ t).run m₃).run)))
        (LoggedRunProjPost₁ R pr₂ pr₃))
    {α : Type} (oa : OracleComp specS α)
    (m₂ : M₂) (m₃ : M₃) (c₂ : σ₂) (c₃ : σ₃) (hR : R (m₂, c₂) (m₃, c₃)) :
    RelTriple
      (loggedRun impl₂ c₂ (simulateQ inj₂ (((simulateQ implS₂ oa).run m₂).run)))
      (loggedRun impl₃ c₃ (simulateQ inj₃ (((simulateQ implS₃ oa).run m₃).run)))
      (LoggedRunProjPost₁ R pr₂ pr₃) := by
  induction oa using OracleComp.inductionOn generalizing m₂ m₃ c₂ c₃ with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, OptionT.run_pure, loggedRun_pure]
      exact relTriple_pure_pure ⟨by simp, Or.inr ⟨x, m₂, m₃, rfl, rfl, hR⟩⟩
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, OptionT.run_bind, Option.elimM]
      rw [loggedRun_bind, loggedRun_bind]
      refine relTriple_bind (himpl t m₂ m₃ c₂ c₃ hR) ?_
      rintro ⟨⟨o₂, w₂⟩, s₂'⟩ ⟨⟨o₃, w₃⟩, s₃'⟩ ⟨hw, hval⟩
      dsimp only at hw hval ⊢
      rcases hval with ⟨h₂, h₃⟩ | ⟨v, n₂, n₃, h₂, h₃, hR'⟩
      · subst h₂; subst h₃
        simp only [Option.elim_none, simulateQ_pure, loggedRun_pure, map_pure]
        exact relTriple_pure_pure ⟨by simp [hw], Or.inl ⟨rfl, rfl⟩⟩
      · subst h₂; subst h₃
        simp only [Option.elim_some]
        refine relTriple_map (relTriple_post_mono (ih v n₂ n₃ s₂' s₃' hR') ?_)
        rintro ⟨⟨o₂', w₂'⟩, s₂''⟩ ⟨⟨o₃', w₃'⟩, s₃''⟩ ⟨hw', hval'⟩
        dsimp only at hw' hval' ⊢
        exact ⟨by simp [List.filterMap_append, hw, hw'], hval'⟩

end ProjLogRelation

section SimRunState

/-! ## State-threading `simRun` rules

`relTriple_simRun_pure` / `relTriple_simRun_bind` (Relational.LoggedRun.lean) pin the handler
states (`r₂.2 = c₂ ∧ r₃.2 = c₃`).  The variants below carry an arbitrary state relation
`Rσ` instead, for descending through a game skeleton interpreted by *lazily-caching*
handlers whose states evolve across the phases. -/

variable {ιW₂ ιW₃ ιT₂ ιT₃ : Type}
  {specW₂ : OracleSpec ιW₂} {specW₃ : OracleSpec ιW₃}
  {specT₂ : OracleSpec ιT₂} {specT₃ : OracleSpec ιT₃}
  [AnswerMeasure specT₂] [AnswerMeasure specT₃]
  [∀ t, Finite (specT₂.Range t)] [∀ t, Finite (specT₃.Range t)]
  {σ₂ σ₃ : Type}
  {impl₂ : QueryImpl specW₂ (StateT σ₂ (OracleComp specT₂))}
  {impl₃ : QueryImpl specW₃ (StateT σ₃ (OracleComp specT₃))}

/-- `pure` rule for a plain stateful interpretation with a **joint** value/state
postcondition. -/
lemma relTriple_simRunJ_pure {α β : Type} {J : α × σ₂ → β × σ₃ → Prop}
    {x : α} {y : β} {c₂ : σ₂} {c₃ : σ₃} (h : J (x, c₂) (y, c₃)) :
    RelTriple ((simulateQ impl₂ (pure x : OracleComp specW₂ α)).run c₂)
      ((simulateQ impl₃ (pure y : OracleComp specW₃ β)).run c₃) J := by
  simp only [simulateQ_pure, StateT.run_pure]
  exact relTriple_pure_pure h

/-- `bind` rule for a plain stateful interpretation with **joint** value/state
postconditions: the head establishes `J`, and the continuations turn any `J`-related
(value, state) pair into `J'`-related runs.  Needed when the values carry inner simulator
states that are coupled with the handler states (e.g. `Hyb₂`'s memo vs. `Hyb₁.₅`'s cache). -/
lemma relTriple_simRunJ_bind {α β γ γ' : Type}
    {A₂ : OracleComp specW₂ α} {A₃ : OracleComp specW₃ β}
    {K₂ : α → OracleComp specW₂ γ} {K₃ : β → OracleComp specW₃ γ'}
    {J : α × σ₂ → β × σ₃ → Prop} {J' : γ × σ₂ → γ' × σ₃ → Prop}
    {c₂ : σ₂} {c₃ : σ₃}
    (hA : RelTriple ((simulateQ impl₂ A₂).run c₂) ((simulateQ impl₃ A₃).run c₃) J)
    (hK : ∀ a b c₂' c₃', J (a, c₂') (b, c₃') →
      RelTriple ((simulateQ impl₂ (K₂ a)).run c₂')
        ((simulateQ impl₃ (K₃ b)).run c₃') J') :
    RelTriple ((simulateQ impl₂ (A₂ >>= K₂)).run c₂)
      ((simulateQ impl₃ (A₃ >>= K₃)).run c₃) J' := by
  simp only [simulateQ_bind, StateT.run_bind]
  refine relTriple_bind hA ?_
  rintro ⟨a, s₂⟩ ⟨b, s₃⟩ hab
  exact hK a b s₂ s₃ hab

end SimRunState

end OracleComp.ProgramLogic.Relational
