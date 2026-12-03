/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.LoggedRun
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.MessageBoundary

/-!
# Logged raw execution for Claim 5.22

The proof-only execution retains the D2S state even after an abort, so a bad prefix cannot
disappear from the probability accounting. Logs and cache answers are retained as well.
This does not change the executable hybrids.
-/

@[expose] public section

open OracleComp.ProgramLogic.Relational (loggedRun_fst)
open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ}
  [VCVCompatible StmtIn] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {ι S α : Type} {oSpec : OracleSpec ι}

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "RawSpec" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)

/-- Proof-only execution retaining the terminal D2S state and all public query logs.
On an ordinary abort, the pre-query D2S state and the updated source cache are retained. -/
noncomputable def statefulRawLoggedRun
    (ambient : QueryImpl oSpec ProbComp) (impl : QueryImpl RawSpec (StateT S ProbComp))
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) :
    QState → S → ProbComp ((Option α × QState × S) × QueryLog (oSpec + RawSpec)) :=
  OracleComp.recOn P
    (fun a qs s => pure ((some a, qs, s), []))
    (fun t _cont ih qs s => match t with
      | .inl q => do
        let a ← ambient q
        (fun r => (r.1, ⟨Sum.inl q, a⟩ :: r.2)) <$> ih a qs s
      | .inr q => do
        let r ← (simulateQ impl
          ((simulateQ loggingOracle (((d2sQueryStep q).run qs).run)).run)).run s
        match r.1.1 with
        | none => pure ((none, qs, r.2), QueryLog.inr r.1.2)
        | some (a, next) => (fun z => (z.1, QueryLog.inr r.1.2 ++ z.2)) <$> ih a next r.2)

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- One ambient query of the logged execution. -/
theorem statefulRawLoggedRun_query_inl
    (ambient : QueryImpl oSpec ProbComp) (impl : QueryImpl RawSpec (StateT S ProbComp))
    (q : oSpec.Domain)
    (cont : oSpec.Range q → OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (s : S) :
    statefulRawLoggedRun ambient impl
      ((liftM (OracleSpec.query (spec := oSpec + duplexSpongeOracle StmtIn U)
        (Sum.inl q)) : OracleComp _ _) >>= cont) qs s =
      ambient q >>= fun a => (fun r => (r.1, ⟨Sum.inl q, a⟩ :: r.2)) <$>
        statefulRawLoggedRun ambient impl (cont a) qs s := rfl

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- One duplex-sponge query of the logged execution. -/
theorem statefulRawLoggedRun_query_inr
    (ambient : QueryImpl oSpec ProbComp) (impl : QueryImpl RawSpec (StateT S ProbComp))
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (cont : (duplexSpongeOracle StmtIn U).Range q →
      OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (s : S) :
    statefulRawLoggedRun ambient impl
      ((liftM (OracleSpec.query (spec := oSpec + duplexSpongeOracle StmtIn U)
        (Sum.inr q)) : OracleComp _ _) >>= cont) qs s =
      (simulateQ impl
          ((simulateQ loggingOracle (((d2sQueryStep q).run qs).run)).run)).run s >>= fun r =>
        match r.1.1 with
        | none => pure ((none, qs, r.2), QueryLog.inr r.1.2)
        | some (a, next) => (fun z => (z.1, QueryLog.inr r.1.2 ++ z.2)) <$>
            statefulRawLoggedRun ambient impl (cont a) next r.2 := rfl

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- Sequencing preserves both terminal states and appends the complete query logs.
An aborted first phase does not run the continuation. -/
theorem statefulRawLoggedRun_bind {β : Type}
    (ambient : QueryImpl oSpec ProbComp) (impl : QueryImpl RawSpec (StateT S ProbComp))
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (f : α → OracleComp (oSpec + duplexSpongeOracle StmtIn U) β)
    (qs : QState) (s : S) :
    statefulRawLoggedRun ambient impl (P >>= f) qs s =
      (statefulRawLoggedRun ambient impl P qs s >>= fun r => match r.1.1 with
        | none => pure ((none, r.1.2), r.2)
        | some a => (fun z => (z.1, r.2 ++ z.2)) <$>
            statefulRawLoggedRun ambient impl (f a) r.1.2.1 r.1.2.2) := by
  induction P using OracleComp.inductionOn generalizing qs s with
  | pure a =>
    rw [pure_bind]
    change _ = (pure ((some a, qs, s), []) >>= _)
    simp only [pure_bind, List.nil_append]
    change _ = id <$> _
    rw [id_map]
  | query_bind t cont ih =>
    rw [bind_assoc]
    cases t with
    | inl q =>
      rw [statefulRawLoggedRun_query_inl, statefulRawLoggedRun_query_inl]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      apply bind_congr
      intro a
      rw [ih]
      rw [bind_assoc]
      apply bind_congr
      rintro ⟨⟨result, qs', s'⟩, log⟩
      cases result <;>
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
          List.cons_append]
    | inr q =>
      rw [statefulRawLoggedRun_query_inr, statefulRawLoggedRun_query_inr, bind_assoc]
      apply bind_congr
      rintro ⟨⟨result, log⟩, s'⟩
      cases result with
      | none => simp only [pure_bind]
      | some pair =>
        rcases pair with ⟨a, next⟩
        dsimp only
        rw [ih]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        apply bind_congr
        rintro ⟨⟨result, next, nextS⟩, nextLog⟩
        cases result <;>
          simp only [bind_assoc, pure_bind, List.append_assoc]

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- The retained terminal state has exactly the already-analyzed raw marginal. -/
theorem statefulRawLoggedRun_fst
    (ambient : QueryImpl oSpec ProbComp) (impl : QueryImpl RawSpec (StateT S ProbComp))
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (s : S) :
    Prod.fst <$> statefulRawLoggedRun ambient impl P qs s =
      statefulRawRun ambient impl P qs s := by
  induction P using OracleComp.inductionOn generalizing qs s with
  | pure a => rfl
  | query_bind t cont ih =>
    cases t with
    | inl q =>
      change Prod.fst <$> (ambient q >>= fun a =>
        (fun r => (r.1, ⟨Sum.inl q, a⟩ :: r.2)) <$>
          statefulRawLoggedRun ambient impl (cont a) qs s) = _
      rw [map_bind]
      change (ambient q >>= _) = (ambient q >>= fun a =>
        statefulRawRun ambient impl (cont a) qs s)
      apply bind_congr
      intro a
      simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        using ih a qs s
    | inr q =>
      change Prod.fst <$> ((simulateQ impl
        ((simulateQ loggingOracle (((d2sQueryStep q).run qs).run)).run)).run s >>= _) = _
      rw [map_bind]
      trans ((simulateQ impl
        ((simulateQ loggingOracle (((d2sQueryStep q).run qs).run)).run)).run s >>= fun r =>
        match r.1.1 with
        | none => pure (none, qs, r.2)
        | some (a, next) => statefulRawRun ambient impl (cont a) next r.2)
      · apply bind_congr
        rintro ⟨⟨result, log⟩, s'⟩
        cases result with
        | none => rfl
        | some pair =>
          change Prod.fst <$> ((fun z => (z.1, QueryLog.inr log ++ z.2)) <$>
            statefulRawLoggedRun ambient impl (cont pair.1) pair.2 s') = _
          simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
            using ih pair.1 pair.2 s'
      · change _ = ((simulateQ impl (((d2sQueryStep q).run qs).run)).run s >>= _)
        rw [← loggedRun_fst impl (((d2sQueryStep q).run qs).run) s]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        rfl

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] in
/-- The public hybrid is exactly the projection of the logged proof-only execution,
including the log of an aborting query and the final source cache. -/
theorem hyb1Stack_eq_rawLogged
    (fiber : Bool) (ambient : QueryImpl oSpec ProbComp)
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (u : PUnit)
    (cache : OracleSpec.QueryCache (gSpec (U := U) StmtIn pSpec δ)) :
    hyb3Stack (T_H := T_H) (T_P := T_P) (verifierMessageCacheWideImpl fiber ambient)
      (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) P qs u cache =
    (fun r => ((r.1.1.map (fun a => ((a, r.1.2.1), u)), r.2), r.1.2.2)) <$>
      statefulRawLoggedRun ambient (verifierMessageCacheRawImpl fiber ambient) P qs cache := by
  induction P using OracleComp.inductionOn generalizing qs u cache with
  | pure a => rw [hyb3Stack_pure]; rfl
  | query_bind t cont ih =>
    rw [show (liftM (OracleSpec.query t) :
      OracleComp (oSpec + duplexSpongeOracle StmtIn U) _) = query t from rfl]
    rw [hyb3Stack_bind, hyb3Stack_query]
    cases t with
    | inl q =>
      rw [hyb1StackStep_ambient_eq]
      change _ = (fun r => ((r.1.1.map (fun a => ((a, r.1.2.1), u)), r.2), r.1.2.2)) <$>
        (ambient q >>= fun a => (fun r => (r.1, ⟨Sum.inl q, a⟩ :: r.2)) <$>
          statefulRawLoggedRun ambient (verifierMessageCacheRawImpl fiber ambient)
            (cont a) qs cache)
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      apply bind_congr
      intro a
      rw [ih]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
        List.singleton_append]
    | inr q =>
      rw [hyb1StackStep_duplex_eq_raw_logged]
      change _ = (fun r => ((r.1.1.map (fun a => ((a, r.1.2.1), u)), r.2), r.1.2.2)) <$>
        ((simulateQ (verifierMessageCacheRawImpl fiber ambient)
          ((simulateQ loggingOracle (((d2sQueryStep q).run qs).run)).run)).run cache >>= fun r =>
          match r.1.1 with
          | none => pure ((none, qs, r.2), QueryLog.inr r.1.2)
          | some (a, next) => (fun z => (z.1, QueryLog.inr r.1.2 ++ z.2)) <$>
              statefulRawLoggedRun ambient (verifierMessageCacheRawImpl fiber ambient)
                (cont a) next r.2)
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      apply bind_congr
      rintro ⟨⟨result, log⟩, cache'⟩
      cases result with
      | none => rfl
      | some pair =>
        simp only [Option.map_some]
        rw [ih]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

omit [VCVCompatible StmtIn] in
/-- The logged execution retains the quadratic bad-event estimate, including runs
that abort after an earlier bad prefix. No successful-output restriction is imposed. -/
theorem probEvent_verifierMessageRawLogged_terminalBad_le
    (fiber : Bool) (ambient : QueryImpl oSpec ProbComp)
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    {p : (oSpec + duplexSpongeOracle StmtIn U).Domain → Prop} [DecidablePred p]
    (hp : ∀ q, p (.inr q)) (fuel : ℕ)
    (observer : D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (cache : OracleSpec.QueryCache (gSpec (U := U) StmtIn pSpec δ)) (j : ℕ)
    (hlen : (getBaseTrace observer.normal.state.trace).length ≤ j)
    (hbound : IsQueryBoundP P p fuel) :
    Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl fiber ambient)
        P observer.normal.state cache}[BadEventDS.E r.1.2.1.trace] ≤
      ((fuel * (2 * j + fuel) : ℕ) : ℝ≥0∞) / BadEventDS.capacitySpaceSize (U := U) := by
  have h := probEvent_verifierMessageCacheRawRun_terminalBad_le fiber ambient
    P hp fuel observer cache j hlen hbound
  rw [← statefulRawLoggedRun_fst, prEvent_map] at h
  exact h

omit [VCVCompatible StmtIn] in
/-- A comparison of the complete logged proof-only executions bounds the actual public
hybrids, not merely their unlogged output marginals. -/
theorem hyb1Stack_tvDist_le_rawLogged
    (ambient : QueryImpl oSpec ProbComp)
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (u : PUnit)
    (cache : OracleSpec.QueryCache (gSpec (U := U) StmtIn pSpec δ)) :
    discreteTVDist
      (hyb3Stack (T_H := T_H) (T_P := T_P) (verifierMessageCacheWideImpl false ambient)
        (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) P qs u cache)
      (hyb3Stack (T_H := T_H) (T_P := T_P) (verifierMessageCacheWideImpl true ambient)
        (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) P qs u cache) ≤
    discreteTVDist
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient) P qs cache)
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient) P qs cache) := by
  rw [hyb1Stack_eq_rawLogged, hyb1Stack_eq_rawLogged]
  exact discreteTVDist.map_le _ _ _

omit [VCVCompatible StmtIn] in
/-- A bad prefix remains bad with probability one, even if a later query aborts.
This supplies the bad-input case of the recursive statistical-distance estimate. -/
theorem probEvent_verifierMessageRawLogged_bad_prefix
    (fiber : Bool) (ambient : QueryImpl oSpec ProbComp)
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (cache : OracleSpec.QueryCache (gSpec (U := U) StmtIn pSpec δ))
    (hbad : BadEventDS.E qs.trace) :
    Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl fiber ambient) P qs
                cache}[BadEventDS.E r.1.2.1.trace] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  have hr : z.1 ∈ support
      (statefulRawRun ambient (verifierMessageCacheRawImpl fiber ambient) P qs cache) := by
    rw [← statefulRawLoggedRun_fst, support_map]
    exact ⟨z, hz, rfl⟩
  obtain ⟨extra, hextra⟩ := statefulRawRun_trace_prefix ambient _ _
    (verifierMessageCacheRawImpl_aux fiber ambient) P qs cache z.1 hr
  rw [hextra]
  exact not_not.mp (fun hn => DuplexSpongeFS.Hyb0Hyb1.not_E_prefix hn hbad)

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- The pinned ambient verification has the same logged law under any two raw handlers. -/
theorem statefulRawLoggedRun_ambientWide_eq
    (ambient : QueryImpl oSpec ProbComp)
    (impl₁ impl₂ : QueryImpl RawSpec (StateT S ProbComp))
    (X : OracleComp oSpec α) (qs : QState) (s : S) :
    statefulRawLoggedRun ambient impl₁ (ambientWide (StmtIn := StmtIn) (U := U) X) qs s =
      statefulRawLoggedRun ambient impl₂ (ambientWide (StmtIn := StmtIn) (U := U) X) qs s := by
  induction X using OracleComp.inductionOn with
  | pure a => rw [ambientWide, simulateQ_pure]; rfl
  | query_bind q cont ih =>
    rw [ambientWide, simulateQ_bind, simulateQ_spec_query]
    change (ambient q >>= fun a => (fun r => (r.1, ⟨Sum.inl q, a⟩ :: r.2)) <$>
      statefulRawLoggedRun ambient impl₁ (ambientWide (cont a)) qs s) =
      (ambient q >>= fun a => (fun r => (r.1, ⟨Sum.inl q, a⟩ :: r.2)) <$>
        statefulRawLoggedRun ambient impl₂ (ambientWide (cont a)) qs s)
    simp only [ih]

end DuplexSpongeFS.KeyLemma
