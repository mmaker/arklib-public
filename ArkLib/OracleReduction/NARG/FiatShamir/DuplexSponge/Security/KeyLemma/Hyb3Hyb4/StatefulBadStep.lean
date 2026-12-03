/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.FrozenStep
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.RawStepBound

/-!
# One-step bad-event charges with private handler state

The raw D2S step calls its codec source at most once. Its exact frozen answer marginal
therefore transports the existing first-bad bound without discarding state between steps.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [VCVCompatible StmtIn] [VCVCompatible U] [instSampleable : SampleableType U]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "RawSpec" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)

omit [VCVCompatible StmtIn] in
/-- A stateful codec handler has the same local bad-event charge as its frozen marginal.
The final private state remains present in the sampled outcome. -/
theorem probEvent_statefulRawStep_terminalBad_le
    {S : Type} (impl : QueryImpl RawSpec (StateT S ProbComp))
    (answers : QueryImpl RawSpec ProbComp)
    (hfree : ∀ t, ¬ isD2SCodecRequest t → ∀ s,
      (impl t).run s = (fun a => (a, s)) <$> answers t)
    (hunit : ∀ s, (impl (Sum.inr (Sum.inl ()))).run s =
      (fun u => (u, s)) <$> ($ᵗ U : ProbComp U))
    (observer : D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (q : (duplexSpongeOracle StmtIn U).Domain) (s : S)
    (j : ℕ) (hlen : (getBaseTrace observer.normal.state.trace).length ≤ j) :
    Pr{let result ← (simulateQ impl
            (((d2sQueryStep q).run observer.normal.state).run)).run s}[BadEventDS.E
                (rawStepTerminalTrace observer.normal.state result.1)] ≤
      ((2 * j + 1 : ℕ) : ℝ≥0∞) / BadEventDS.capacitySpaceSize (U := U) := by
  have hu : Prod.fst <$> (impl (Sum.inr (Sum.inl ()))).run s = ($ᵗ U : ProbComp U) := by
    rw [hunit, Functor.map_map]
    exact id_map _
  have h := probEvent_rawStep_terminalBad_le ⟨fun t => Prod.fst <$> (impl t).run s⟩
    hu observer q j hlen
  rw [← d2sQueryStep_run_fst_eq_frozen impl answers hfree q observer.normal.state s,
    prEvent_map] at h
  exact h

omit [VCVCompatible StmtIn] [VCVCompatible U] [SampleableType U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- A good successful stateful raw step retains the observer certificate and increases
the base-trace budget by at most one. No condition is imposed on its final private state. -/
theorem statefulRawStep_good_successor
    {S : Type} (impl : QueryImpl RawSpec (StateT S ProbComp))
    (observer : D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (q : (duplexSpongeOracle StmtIn U).Domain) (s s' : S)
    (answer : (duplexSpongeOracle StmtIn U).Range q) (next : QState)
    (hs : (some (answer, next), s') ∈ support
      ((simulateQ impl (((d2sQueryStep q).run observer.normal.state).run)).run s))
    (hgood : ¬ BadEventDS.E next.trace) :
    (∃ nextObserver : D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U), nextObserver.normal.state = next) ∧
      (getBaseTrace next.trace).length ≤ (getBaseTrace observer.normal.state.trace).length + 1 := by
  have hraw : some (answer, next) ∈ support (((d2sQueryStep q).run observer.normal.state).run) := by
    exact mem_support_of_mem_support_simulateQ_run impl _ s hs
  refine ⟨observer_exists_of_good_raw_step observer q answer next hraw hgood, ?_⟩
  rw [d2sQueryStep_trace_append q observer.normal.state _ hraw answer next rfl]
  exact getBaseTrace_length_append_singleton_le _ _

/-- Raw execution with private handler state threaded across all queries. An ordinary
D2S abort retains the pre-query D2S state, without imposing a first-bad stopping rule. -/
noncomputable def statefulRawRun
    {ι : Type*} {S α : Type} {m : Type → Type} [Monad m]
    {oSpec : OracleSpec ι} (ambient : QueryImpl oSpec m)
    (impl : QueryImpl RawSpec (StateT S m))
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) :
    QState → S → m (Option α × QState × S) :=
  OracleComp.recOn P
    (fun a qs s => pure (some a, qs, s))
    (fun t _cont ih qs s => match t with
      | .inl a => ambient a >>= fun answer => ih answer qs s
      | .inr q => do
        let result ← (simulateQ impl (((d2sQueryStep q).run qs).run)).run s
        match result.1 with
        | none => pure (none, qs, result.2)
        | some (answer, next) => ih answer next result.2)

omit [VCVCompatible StmtIn] [VCVCompatible U] [SampleableType U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- Sequential raw execution shares both states and retains the actual private state on abort. -/
theorem statefulRawRun_bind
    {ι : Type*} {S α β : Type} {oSpec : OracleSpec ι} (ambient : QueryImpl oSpec ProbComp)
    (impl : QueryImpl RawSpec (StateT S ProbComp))
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (cont : α → OracleComp (oSpec + duplexSpongeOracle StmtIn U) β)
    (qs : QState) (s : S) :
    statefulRawRun ambient impl (P >>= cont) qs s =
      statefulRawRun ambient impl P qs s >>= fun result =>
        match result.1 with
        | none => pure (none, result.2)
        | some answer => statefulRawRun ambient impl (cont answer) result.2.1 result.2.2 := by
  induction P using OracleComp.inductionOn generalizing qs s with
  | pure a =>
    rw [pure_bind]
    change _ = pure (some a, qs, s) >>= _
    rw [pure_bind]
  | query_bind t next ih =>
    rw [bind_assoc]
    cases t with
    | inl q =>
      change (ambient q >>= _) = (ambient q >>= _) >>= _
      rw [bind_assoc]
      exact bind_congr fun a => ih a qs s
    | inr q =>
      change ((simulateQ impl (((d2sQueryStep q).run qs).run)).run s >>= _) =
        ((simulateQ impl (((d2sQueryStep q).run qs).run)).run s >>= _) >>= _
      rw [bind_assoc]
      apply bind_congr
      rintro ⟨result, nextS⟩
      cases result with
      | none => simp only [pure_bind]
      | some pair => exact ih pair.1 pair.2 nextS

omit [VCVCompatible StmtIn] [VCVCompatible U] [SampleableType U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- Interpreting the backend source transports one common raw execution, with its full state. -/
theorem simulateQ_statefulRawRun
    {ι κ S α : Type} {oSpec : OracleSpec ι} {target : OracleSpec κ}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (base : QueryImpl target m) (ambient : QueryImpl oSpec (OracleComp target))
    (impl : QueryImpl RawSpec (StateT S (OracleComp target)))
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (s : S) :
    simulateQ base (statefulRawRun ambient impl P qs s) =
      statefulRawRun ⟨fun q => simulateQ base (ambient q)⟩
        (QueryImpl.mapStateTBase base impl) P qs s := by
  induction P using OracleComp.inductionOn generalizing qs s with
  | pure a => rfl
  | query_bind t next ih =>
    cases t with
    | inl q =>
      change simulateQ base (ambient q >>= _) = _
      rw [simulateQ_bind]
      exact bind_congr fun a => ih a qs s
    | inr q =>
      change simulateQ base ((simulateQ impl (((d2sQueryStep q).run qs).run)).run s >>= _) = _
      rw [simulateQ_bind, QueryImpl.simulateQ_mapStateTBase_run]
      apply bind_congr
      rintro ⟨result, nextS⟩
      cases result with
      | none => rfl
      | some pair => exact ih pair.1 pair.2 nextS

omit [VCVCompatible StmtIn] [VCVCompatible U] [SampleableType U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- A raw-step invariant survives arbitrary execution, including aborts. Ambient queries
leave the D2S state unchanged; the private handler state is retained without restriction. -/
theorem statefulRawRun_invariant
    {ι : Type*} {S α : Type} {oSpec : OracleSpec ι} (ambient : QueryImpl oSpec ProbComp)
    (impl : QueryImpl RawSpec (StateT S ProbComp)) (invariant : QState → Prop)
    (hstep : ∀ q qs, invariant qs → ∀ s answer next s',
      (some (answer, next), s') ∈ support
        ((simulateQ impl (((d2sQueryStep q).run qs).run)).run s) → invariant next)
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (s : S) (hinv : invariant qs) :
    ∀ z ∈ support (statefulRawRun ambient impl P qs s), invariant z.2.1 := by
  induction P using OracleComp.inductionOn generalizing qs s with
  | pure a =>
    intro z hz
    change z ∈ support (pure (some a, qs, s) : ProbComp _) at hz
    rw [mem_support_pure_iff] at hz
    subst z
    exact hinv
  | query_bind t cont ih =>
    intro z hz
    cases t with
    | inl q =>
      change z ∈ support (ambient q >>= fun a => statefulRawRun ambient impl (cont a) qs s) at hz
      obtain ⟨a, _, ha⟩ := (mem_support_bind_iff _ _ _).mp hz
      exact ih a qs s hinv z ha
    | inr q =>
      change z ∈ support ((simulateQ impl (((d2sQueryStep q).run qs).run)).run s >>= _) at hz
      obtain ⟨⟨result, s'⟩, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      cases result with
      | none =>
        rw [mem_support_pure_iff] at hz
        subst z
        exact hinv
      | some pair =>
        exact ih pair.1 pair.2 s' (hstep q qs hinv s pair.1 pair.2 s' hr) z hz

omit [VCVCompatible StmtIn] [VCVCompatible U] [SampleableType U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- Mapping a public result does not change either of the threaded states or erase aborts. -/
theorem statefulRawRun_map
    {ι : Type*} {S α β : Type} {oSpec : OracleSpec ι} (ambient : QueryImpl oSpec ProbComp)
    (impl : QueryImpl RawSpec (StateT S ProbComp))
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) (f : α → β)
    (qs : QState) (s : S) :
    statefulRawRun ambient impl (f <$> P) qs s =
      (fun r => (r.1.map f, r.2)) <$> statefulRawRun ambient impl P qs s := by
  induction P using OracleComp.inductionOn generalizing qs s with
  | pure a => rfl
  | query_bind t cont ih =>
    rw [map_bind]
    cases t with
    | inl q =>
      change (ambient q >>= fun a => statefulRawRun ambient impl (f <$> cont a) qs s) =
        (fun r => (r.1.map f, r.2)) <$>
          (ambient q >>= fun a => statefulRawRun ambient impl (cont a) qs s)
      rw [map_bind]
      exact bind_congr (fun a => ih a qs s)
    | inr q =>
      change ((simulateQ impl (((d2sQueryStep q).run qs).run)).run s >>= _) =
        (fun r : Option α × QState × S => (r.1.map f, r.2)) <$>
          ((simulateQ impl (((d2sQueryStep q).run qs).run)).run s >>= _)
      rw [map_bind]
      apply bind_congr
      intro result
      rcases result with ⟨result, s'⟩
      cases result with
      | none => rfl
      | some pair => exact ih pair.1 pair.2 s'

omit [VCVCompatible StmtIn] [VCVCompatible U] [SampleableType U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- A successful raw query appends its actual occurrence, independently of the private
verifier message-cache law. -/
theorem statefulRawStep_success_trace
    {S : Type} (impl : QueryImpl RawSpec (StateT S ProbComp))
    (answers : QueryImpl RawSpec ProbComp)
    (hfree : ∀ t, ¬ isD2SCodecRequest t → ∀ s,
      (impl t).run s = (fun a => (a, s)) <$> answers t)
    (q : (duplexSpongeOracle StmtIn U).Domain) (qs next : QState)
    (s s' : S) (answer : (duplexSpongeOracle StmtIn U).Range q)
    (hs : (some (answer, next), s') ∈ support
      ((simulateQ impl (((d2sQueryStep q).run qs).run)).run s)) :
    next.trace = qs.trace ++ [⟨q, answer⟩] := by
  apply d2sQueryStep_rateOnly_success_trace ⟨fun t => Prod.fst <$> (impl t).run s⟩
    q qs next answer
  rw [← d2sQueryStep_run_fst_eq_frozen impl answers hfree q qs s, support_map]
  exact ⟨(some (answer, next), s'), hs, rfl⟩

omit [VCVCompatible StmtIn] [VCVCompatible U] [SampleableType U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- Every terminal raw trace extends the input trace, including executions that abort. -/
theorem statefulRawRun_trace_prefix
    {ι : Type*} {S α : Type} {oSpec : OracleSpec ι} (ambient : QueryImpl oSpec ProbComp)
    (impl : QueryImpl RawSpec (StateT S ProbComp)) (answers : QueryImpl RawSpec ProbComp)
    (hfree : ∀ t, ¬ isD2SCodecRequest t → ∀ s,
      (impl t).run s = (fun a => (a, s)) <$> answers t)
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (s : S) :
    ∀ z ∈ support (statefulRawRun ambient impl P qs s),
      ∃ extra, z.2.1.trace = qs.trace ++ extra := by
  apply statefulRawRun_invariant ambient impl (fun next => ∃ extra, next.trace = qs.trace ++ extra)
      ?_ P qs s ⟨[], (List.append_nil _).symm⟩
  intro q mid ⟨extra, he⟩ midS answer next nextS hs
  rw [statefulRawStep_success_trace impl answers hfree q mid next midS nextS answer hs,
    he, List.append_assoc]
  exact ⟨extra ++ [⟨q, answer⟩], rfl⟩

-- The induction retains the dependent oracle answer and observer certificate at each step.
omit [VCVCompatible StmtIn] in
/-- The raw stateful execution has the same quadratic first-bad budget as the
stateless interpreter; ambient queries do not consume this budget. -/
theorem probEvent_statefulRawRun_terminalBad_le
    {ι S α : Type} {oSpec : OracleSpec ι} (ambient : QueryImpl oSpec ProbComp)
    (impl : QueryImpl RawSpec (StateT S ProbComp)) (answers : QueryImpl RawSpec ProbComp)
    (hfree : ∀ t, ¬ isD2SCodecRequest t → ∀ s,
      (impl t).run s = (fun a => (a, s)) <$> answers t)
    (hunit : ∀ s, (impl (Sum.inr (Sum.inl ()))).run s =
      (fun u => (u, s)) <$> ($ᵗ U : ProbComp U))
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    {p : (oSpec + duplexSpongeOracle StmtIn U).Domain → Prop} [DecidablePred p]
    (hp : ∀ q, p (.inr q)) (fuel : ℕ)
    (observer : D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (s : S) (j : ℕ) (hlen : (getBaseTrace observer.normal.state.trace).length ≤ j)
    (hbound : IsQueryBoundP P p fuel) :
    Pr{let result ← statefulRawRun ambient impl P observer.normal.state s}[BadEventDS.E
        result.2.1.trace] ≤
      ((fuel * (2 * j + fuel) : ℕ) : ℝ≥0∞) / BadEventDS.capacitySpaceSize (U := U) := by
  classical
  induction P using OracleComp.inductionOn generalizing fuel observer s j with
  | pure a =>
    change Pr{let result ← (pure (some a, observer.normal.state, s) : ProbComp
                   (Option α × QState × S))}[BadEventDS.E result.2.1.trace] ≤ _
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy => ?_) zero_le
    rw [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact observer.normal.monitorPassed
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hbound
    cases t with
    | inl a =>
      change Pr{let x ← ambient a >>= fun answer =>
                  statefulRawRun ambient impl (cont answer) observer.normal.state s}[BadEventDS.E
                    x.2.1.trace] ≤ _
      apply prEvent_bind_le_of_forall_le
      intro answer
      exact ih answer fuel observer s j hlen ((hbound.2 answer).mono (by split <;> omega))
    | inr q =>
      have hpos : 0 < fuel := hbound.1.resolve_left (not_not_intro (hp q))
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      have hrest : ∀ answer, IsQueryBoundP (cont answer) p k := by
        intro answer
        simpa only [ite_eq_left (hp q), Nat.add_sub_cancel] using hbound.2 answer
      have hcharge : ((2 * j + 1 : ℕ) : ℝ≥0∞) / BadEventDS.capacitySpaceSize (U := U) +
          ((k * (2 * (j + 1) + k) : ℕ) : ℝ≥0∞) / BadEventDS.capacitySpaceSize (U := U) =
          (((k + 1) * (2 * j + (k + 1)) : ℕ) : ℝ≥0∞) /
            BadEventDS.capacitySpaceSize (U := U) := by
        rw [← ENNReal.add_div]
        congr 1
        exact_mod_cast (by ring : 2 * j + 1 + k * (2 * (j + 1) + k) =
          (k + 1) * (2 * j + (k + 1)))
      change Pr{let x ← ((simulateQ impl (((d2sQueryStep q).run observer.normal.state).run)).run s
                  >>= _ : ProbComp (Option α × QState × S))}[BadEventDS.E x.2.1.trace] ≤ _
      rw [prEvent_congr _ _ (fun result : Option α × QState × S =>
        ¬ ¬ BadEventDS.E result.2.1.trace) fun _ => not_not.symm]
      refine le_trans (le_trans (prEvent_bind_le_prEvent_add_of_support _ _
        (fun result : Option ((duplexSpongeOracle StmtIn U).Range q × QState) × S =>
          BadEventDS.E (rawStepTerminalTrace observer.normal.state result.1)) _ ?_)
        (add_le_add (probEvent_statefulRawStep_terminalBad_le
          impl answers hfree hunit observer q s j hlen) le_rfl)) (le_of_eq hcharge)
      · rintro ⟨result, s'⟩ hs hgood
        cases result with
        | none =>
          refine le_of_eq_of_le
            (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy => ?_) zero_le
          change y ∈ support (pure (none, observer.normal.state, s') : ProbComp _) at hy
          rw [support_pure, Set.mem_singleton_iff] at hy
          subst hy
          exact not_not.mpr observer.normal.monitorPassed
        | some pair =>
          obtain ⟨⟨nextObserver, he⟩, hlen'⟩ := statefulRawStep_good_successor
            impl observer q s s' pair.1 pair.2 hs hgood
          change Pr{let result ← statefulRawRun ambient impl (cont
                         pair.1) pair.2 s'}[¬ ¬ BadEventDS.E result.2.1.trace] ≤ _
          rw [← he]
          simpa only [not_not] using ih pair.1 k nextObserver s' (j + 1)
            (by rw [he]; exact hlen'.trans (Nat.succ_le_succ hlen)) (hrest pair.1)

end DuplexSpongeFS.KeyLemma
