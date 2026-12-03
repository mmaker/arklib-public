/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.D2SRateOnlyMonitor.RawStep
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.StackTableMirror
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.CacheInvariant
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.ProverTransform.RateOnly
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.ChainAgreement

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.NativeEffects

/-!
# Reachable cache sources in the inherited-state hybrids

Table coverage and full cache-source certificates are preserved together by arbitrary
executions. No good-trace or empty inherited-cache premise is used. The terminal observer
retains the last successful D2S state on abort and has the exact public-stack marginal.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Hyb0Hyb1
variable {StmtIn U Salt : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ} [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Memo" => D2SAlgoMemo StmtIn U δ Salt pSpec
local notation "DIPCarrier" => QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id
local notation "hybVerifierMessageImplₚ" => hybVerifierMessageImpl (U := U)
local notation "CodecBridgeMemo" => d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "hyb3StackStepₚ" => hyb3StackStep (T_H := T_H) (T_P := T_P)
local notation "hyb3Stackₚ" => hyb3Stack (T_H := T_H) (T_P := T_P)
noncomputable local instance cacheSourceReachableSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Every successful forward query extends the materialized squeeze path, including
inherited table hits and lazy cache pops. No freshness or good-trace premise is needed. -/
theorem hyb3StackStep_forward_sourcePath
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (qs : QState)
    (memo : Memo)
    (kc : DIPCarrier)
    (start state : CanonicalSpongeState U) (rates : List (Vector U (SpongeSize.R U)))
    (hpath : RateOnlySourcePath qs.trace start rates state) :
    ∀ z ∈ support (hyb3StackStepₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (Sum.inr (dsPermQuery state)) qs memo kc),
      ∀ answer next memo', z.1.1 = some ((answer, next), memo') →
        RateOnlySourcePath next.trace start (rates ++ [answer.rateSegment]) answer := by
  intro z hz answer next memo' he
  have hs := hyb3StackStep_duplex_raw_support oSpecImpl (dsPermQuery state)
    qs memo kc z hz answer next memo' he
  have ht := ProverTransform.d2sQueryStep_trace_append (dsPermQuery state) qs _ hs
    answer next rfl
  rw [ht]
  exact hpath.append_edge answer

/-- One supported successful query of the actual hybrid stack, retaining the complete
oracle-wrapper state, codec memo, and sampled carrier. This is a proof-only history relation. -/
def Hyb3SupportedStep
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (a b : QState × Memo × DIPCarrier) : Prop :=
  ∃ t z, z ∈ support
    (hyb3StackStepₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo t a.1 a.2.1 a.2.2) ∧
    ∃ answer, z.1.1 = some ((answer, b.1), b.2.1) ∧ z.2 = b.2.2

/-! ## Terminal-state execution

These execution laws retain the actual public logs and carrier. On abort the terminal
state is the last successful D2S state, preserving the prefix used by the bad-event bound.
-/

section TerminalExecution

variable {ι : Type} {oSpec : OracleSpec ι}

/-- The original result together with the terminal D2S state; an abort retains its
pre-query state, and no extra sampling or stopping rule is introduced. -/
noncomputable def hyb3TerminalObserver (oSpecImpl : QueryImpl oSpec ProbComp)
    {α : Type} (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) :
    QState → Memo → DIPCarrier → ProbComp
      (((Option ((α × QState) × Memo) ×
        QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
          (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) ×
            (DIPCarrier)) × QState) :=
  OracleComp.recOn P
    (fun a qs memo kc => pure (((some ((a, qs), memo), []), kc), qs))
    (fun t _cont ih qs memo kc => do
      let p ← hyb3StackStepₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo t qs memo kc
      match p.1.1 with
      | none => pure (((none, p.1.2), p.2), qs)
      | some ((a, next), memo') => do
        let q ← ih a next memo' p.2
        pure (((q.1.1.1, p.1.2 ++ q.1.1.2), q.1.2), q.2))

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Returning a value does not change the terminal state. -/
theorem hyb3TerminalObserver_pure (oSpecImpl : QueryImpl oSpec ProbComp)
    {α : Type} (a : α) (qs : QState) (memo : Memo)
    (kc : DIPCarrier) :
    hyb3TerminalObserver oSpecImpl (pure a) qs memo kc =
      pure (((some ((a, qs), memo), []), kc), qs) := rfl

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A query continuation exposes exactly one actual hybrid step. -/
theorem hyb3TerminalObserver_query_bind (oSpecImpl : QueryImpl oSpec ProbComp)
    {α : Type} (t : (oSpec + duplexSpongeOracle StmtIn U).Domain)
    (cont : (oSpec + duplexSpongeOracle StmtIn U).Range t →
      OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (memo : Memo) (kc : DIPCarrier) :
    hyb3TerminalObserver oSpecImpl
      ((liftM (OracleSpec.query t) : OracleComp _ _) >>= cont) qs memo kc = (do
      let p ← hyb3StackStepₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo t qs memo kc
      match p.1.1 with
      | none => pure (((none, p.1.2), p.2), qs)
      | some ((a, next), memo') => do
        let q ← hyb3TerminalObserver oSpecImpl (cont a) next memo' p.2
        pure (((q.1.1.1, p.1.2 ++ q.1.1.2), q.1.2), q.2)) := rfl

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Exact original marginal of the terminal-state observer. -/
theorem hyb3TerminalObserver_fst (oSpecImpl : QueryImpl oSpec ProbComp)
    {α : Type} (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (memo : Memo) (kc : DIPCarrier) :
    Prod.fst <$> hyb3TerminalObserver oSpecImpl P qs memo kc =
      hyb3Stackₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo P qs memo kc := by
  induction P using OracleComp.inductionOn generalizing qs memo kc with
  | pure a =>
    change Prod.fst <$> pure (((some ((a, qs), memo), []), kc), qs) = _
    rw [map_pure, hyb3Stack_pure]
  | query_bind t cont ih =>
    rw [hyb3TerminalObserver_query_bind, map_bind, hyb3Stack_bind]
    simp only [hyb3Stack, simulateQ_spec_query]
    apply bind_congr
    intro p
    cases hv : p.1.1 with
    | none => simp
    | some pair =>
      simp only [map_bind, map_pure]
      have heq := congrArg (fun dist =>
        (fun q => ((q.1.1, p.1.2 ++ q.1.2), q.2)) <$> dist)
        (ih pair.1.1 pair.1.2 pair.2 p.2)
      simpa only [hyb3Stack, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        using heq

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A supported observer outcome carries its terminal history. On success the same
certificate pins the terminal state and the complete public memo/carrier endpoint. This
joint structural induction also supplies the original stack's successful history. -/
theorem hyb3TerminalObserver_history (oSpecImpl : QueryImpl oSpec ProbComp)
    {α : Type} (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (memo : Memo) (kc : DIPCarrier) :
    ∀ z ∈ support (hyb3TerminalObserver oSpecImpl P qs memo kc),
      (∃ memo' kc', Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
        (qs, memo, kc) (z.2, memo', kc')) ∧
      (∀ answer next memo', z.1.1.1 = some ((answer, next), memo') →
        z.2 = next ∧ Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
          (qs, memo, kc) (next, memo', z.1.2) ∧
          SpongeExecution P qs.trace answer next.trace) := by
  induction P using OracleComp.inductionOn generalizing qs memo kc with
  | pure a =>
    intro z hz
    rw [hyb3TerminalObserver_pure] at hz
    obtain rfl := (mem_support_pure_iff _ _).mp hz
    refine ⟨⟨memo, kc, .refl⟩, ?_⟩
    intro answer next memo' he
    cases Option.some.inj he
    exact ⟨rfl, .refl, rfl, rfl⟩
  | query_bind t cont ih =>
    intro z hz
    rw [hyb3TerminalObserver_query_bind] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    cases hv : p.1.1 with
    | none =>
      simp only [hv, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact ⟨⟨memo, kc, .refl⟩, by intros; contradiction⟩
    | some pair =>
      have hs : Hyb3SupportedStep oSpecImpl (qs, memo, kc)
          (pair.1.2, pair.2, p.2) := ⟨t, p, hp, pair.1.1, hv, rfl⟩
      simp only [hv] at hz
      obtain ⟨q, hq, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      obtain rfl := (mem_support_pure_iff _ _).mp hz
      obtain ⟨⟨memo', kc', history⟩, hsuccess⟩ := ih pair.1.1 pair.1.2 pair.2 p.2 q hq
      refine ⟨⟨memo', kc', .head hs history⟩, ?_⟩
      intro answer next resultMemo he
      obtain ⟨hstate, history, execution⟩ := hsuccess answer next resultMemo he
      have ht : pair.1.2.trace = recordSpongeQuery qs.trace t pair.1.1 := by
        cases t with
        | inr dq =>
          exact ProverTransform.d2sQueryStep_trace_append dq qs _
            (hyb3StackStep_duplex_raw_support oSpecImpl dq qs memo kc
              p hp pair.1.1 pair.1.2 pair.2 hv) pair.1.1 pair.1.2 rfl
        | inl qo =>
          rw [hyb3StackStep_inl, support_map] at hp
          obtain ⟨r, _, rfl⟩ := hp
          exact (congrArg (fun v => v.1.2.trace) (Option.some.inj hv)).symm
      exact ⟨hstate, .head hs history, pair.1.1, ht ▸ execution⟩

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Sequential composition preserves the terminal state of the executed branch. -/
theorem hyb3TerminalObserver_bind (oSpecImpl : QueryImpl oSpec ProbComp)
    {α β : Type} (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (cont : α → OracleComp (oSpec + duplexSpongeOracle StmtIn U) β)
    (qs : QState) (memo : Memo) (kc : DIPCarrier) :
    hyb3TerminalObserver oSpecImpl (P >>= cont) qs memo kc = (do
      let p ← hyb3TerminalObserver oSpecImpl P qs memo kc
      match p.1.1.1 with
      | none => pure (((none, p.1.1.2), p.1.2), p.2)
      | some ((a, next), memo') => do
        let q ← hyb3TerminalObserver oSpecImpl (cont a) next memo' p.1.2
        pure (((q.1.1.1, p.1.1.2 ++ q.1.1.2), q.1.2), q.2)) := by
  induction P using OracleComp.inductionOn generalizing qs memo kc with
  | pure a =>
    simp only [pure_bind, hyb3TerminalObserver_pure, List.nil_append]
    exact (bind_pure _).symm
  | query_bind t next ih =>
    rw [bind_assoc, hyb3TerminalObserver_query_bind, hyb3TerminalObserver_query_bind,
      bind_assoc]
    apply bind_congr
    intro p
    cases hv : p.1.1 with
    | none => simp only [pure_bind]
    | some pair =>
      simp only [ih, bind_assoc, pure_bind]
      apply bind_congr
      intro q
      cases hq : q.1.1.1 with
      | none => simp only [pure_bind]
      | some result =>
        simp only [bind_assoc]
        apply bind_congr
        intro r
        simp only [pure_bind, List.append_assoc]

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Mapping a returned value leaves the observer's terminal state and logs unchanged. -/
theorem hyb3TerminalObserver_bind_pure (oSpecImpl : QueryImpl oSpec ProbComp)
    {α β : Type} (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (f : α → β) (qs : QState) (memo : Memo)
    (kc : DIPCarrier) :
    hyb3TerminalObserver oSpecImpl (P >>= fun a => pure (f a)) qs memo kc =
      (fun p => (((p.1.1.1.map (fun v => ((f v.1.1, v.1.2), v.2)), p.1.1.2), p.1.2), p.2))
        <$> hyb3TerminalObserver oSpecImpl P qs memo kc := by
  rw [hyb3TerminalObserver_bind, map_eq_bind_pure_comp]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro p hp
  cases hv : p.1.1.1 with
  | none => simp [hv]
  | some pair =>
    have hs := ((hyb3TerminalObserver_history oSpecImpl P qs memo kc p hp).2
      pair.1.1 pair.1.2 pair.2 hv).1
    simp [hv, hyb3TerminalObserver_pure, hs]

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Every successful public outcome has its uniquely determined terminal state in the observer. -/
theorem hyb3TerminalObserver_supported_success (oSpecImpl : QueryImpl oSpec ProbComp)
    {α : Type} (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (memo : Memo) (kc : DIPCarrier)
    (z) (hz : z ∈ support
      (hyb3Stackₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo P qs memo kc))
    (answer : α) (next : QState) (memo' : Memo)
    (he : z.1.1 = some ((answer, next), memo')) :
    (z, next) ∈ support (hyb3TerminalObserver oSpecImpl P qs memo kc) := by
  have hmap : z ∈ support (Prod.fst <$> hyb3TerminalObserver oSpecImpl P qs memo kc) := by
    rwa [hyb3TerminalObserver_fst]
  simp only [support_map, Set.mem_image] at hmap
  obtain ⟨p, hp, hfst⟩ := hmap
  have hs := ((hyb3TerminalObserver_history oSpecImpl P qs memo kc p hp).2
    answer next memo' (by rw [hfst]; exact he)).1
  have heq : p = (z, next) := by
    apply Prod.ext
    · exact hfst
    · exact hs
  exact heq ▸ hp

end TerminalExecution

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Every successful hybrid execution has a finite history of supported query steps.
The history exposes the actual inherited states, rather than postulating source certificates.
The same native outcome realizes its source program with exact inherited and final DS traces;
memo, carrier and public logs remain in that outcome. -/
theorem hyb3Stack_success_certificate
    {ι : Type} {oSpec : OracleSpec ι} {α : Type}
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState)
    (memo : Memo)
    (kc : DIPCarrier) :
    ∀ z ∈ support (hyb3Stackₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo P qs memo kc),
      ∀ answer qs' memo', z.1.1 = some ((answer, qs'), memo') →
        Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
          (qs, memo, kc) (qs', memo', z.2) ∧
        SpongeExecution P qs.trace answer qs'.trace := by
  intro z hz answer qs' memo' he
  have hs := hyb3TerminalObserver_supported_success oSpecImpl P qs memo kc
    z hz answer qs' memo' he
  exact ((hyb3TerminalObserver_history oSpecImpl P qs memo kc (z, qs') hs).2
    answer qs' memo' he).2

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- Raw D2S queries preserve hash functionality: repeated statements use the recorded answer,
and permutation queries cannot add hash occurrences. No good-trace premise is needed. -/
theorem d2sQueryStep_hashFunctional
    (dq : (duplexSpongeOracle StmtIn U).Domain)
    (qs : QState)
    (hm : qs.trΔ.MirrorsQueryLog qs.trace) (hf : HashLogFunctional qs.trace) :
    ∀ z ∈ support (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) dq).run qs).run),
      ∀ answer next, z = some (answer, next) → HashLogFunctional next.trace := by
  intro z hz answer next he
  have ht := ProverTransform.d2sQueryStep_trace_append dq qs z hz answer next he
  rw [ht]
  apply hf.append_singleton
  intro x cap cap' hmem heq
  cases heq
  have hl : TraceTableOps.inlu qs.trΔ.h x = some cap := by
    refine (LawfulTraceTable.inlu_eq_some _ _ _).mpr ⟨?_, ?_⟩
    · exact (TraceTableOps.mem_entries_iff_mem_toMultiSet _ _).mp ((hm.1 x cap).mp hmem)
    · intro w hw
      exact hf x w cap ((hm.1 x w).mpr
        ((TraceTableOps.mem_entries_iff_mem_toMultiSet _ _).mpr hw)) hmem
  rw [d2sQueryStep_hash_hit_rateOnly x cap qs hl] at hz
  rw [eq_of_mem_support_pure hz] at he
  exact congrArg Prod.fst (Option.some.inj he)

section HistoryTrace

variable {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
  {a b : D2SQueryState StmtIn pSpec U δ T_H T_P ×
    D2SAlgoMemo StmtIn U δ Salt pSpec ×
    (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)}

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Each supported history step either leaves the raw trace unchanged (ambient query) or
appends one occurrence (duplex query). It never skips an intermediate trace prefix. -/
theorem Hyb3SupportedStep.trace_growth (h : Hyb3SupportedStep oSpecImpl a b) :
    b.1.trace = a.1.trace ∨ ∃ entry, b.1.trace = a.1.trace ++ [entry] := by
  obtain ⟨t, z, hz, answer, he, _⟩ := h
  cases t with
  | inr dq =>
    refine Or.inr ⟨⟨dq, answer⟩, ?_⟩
    exact ProverTransform.d2sQueryStep_trace_append dq a.1 _
      (hyb3StackStep_duplex_raw_support oSpecImpl dq a.1 a.2.1 a.2.2
        z hz answer b.1 b.2.1 he) answer b.1 rfl
  | inl t =>
    rw [hyb3StackStep_inl, support_map] at hz
    obtain ⟨p, _, rfl⟩ := hz
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨_, hs⟩, _⟩ := he
    exact Or.inl (congrArg D2SQueryState.trace hs).symm

local notation "HistoryPoint" => QState × Memo × DIPCarrier

omit [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- One supported history transports each invariant under its own original initial premises.
The conditional observer uses only final goodness; full state, memo and carrier stay indexed. -/
structure SupportedHistoryFacts (a b : HistoryPoint) : Prop where
  tracePrefix : a.1.trace.IsPrefix b.1.trace
  carrier : b.2.2 = a.2.2
  mirror : a.1.trΔ.MirrorsQueryLog a.1.trace → b.1.trΔ.MirrorsQueryLog b.1.trace
  cache : a.1.trΔ.MirrorsQueryLog a.1.trace →
    CacheSourceInvariant T_H T_P a.2.1 a.1.trace a.1.rateCacheP →
      CacheSourceInvariant T_H T_P b.2.1 b.1.trace b.1.rateCacheP
  memo : MemoConsistent (U := U) a.2.2 a.2.1 → MemoConsistent (U := U) b.2.2 b.2.1
  hash : a.1.trΔ.MirrorsQueryLog a.1.trace →
    HashLogFunctional a.1.trace → HashLogFunctional b.1.trace
  covered : ∀ source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec,
    SourceResponseCovered T_H T_P source a.1.trace a.1.rateCacheP →
      SourceResponseCovered T_H T_P source b.1.trace b.1.rateCacheP
  observer : (∃ obs : D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U), obs.normal.state = a.1) →
    ¬ BadEventDS.E b.1.trace →
    ∃ obs : D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U), obs.normal.state = b.1

omit [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
theorem SupportedHistoryFacts.refl (a : HistoryPoint) : SupportedHistoryFacts a a :=
  ⟨⟨[], by simp⟩, rfl, id, fun _ h => h, id, fun _ h => h, fun _ h => h, fun h _ => h⟩

omit [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
theorem SupportedHistoryFacts.trans {a b c : HistoryPoint}
    (left : SupportedHistoryFacts a b) (right : SupportedHistoryFacts b c) :
    SupportedHistoryFacts a c := by
  refine ⟨left.tracePrefix.trans right.tracePrefix, right.carrier.trans left.carrier,
    fun h => right.mirror (left.mirror h),
    fun hm hc => right.cache (left.mirror hm) (left.cache hm hc),
    fun h => right.memo (left.memo h), fun hm hh => right.hash (left.mirror hm) (left.hash hm hh),
    fun source h => right.covered source (left.covered source h), ?_⟩
  intro hobs hgood
  obtain ⟨extra, he⟩ := right.tracePrefix
  exact right.observer (left.observer hobs (not_E_prefix (by rwa [he]))) hgood

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
theorem Hyb3SupportedStep.facts (step : Hyb3SupportedStep oSpecImpl a b) :
    SupportedHistoryFacts a b := by
  obtain ⟨t, z, hz, answer, he, hk⟩ := step
  have hz' := hz
  unfold hyb3StackStep at hz'
  have hs := mem_support_strip_logging _ _ _ z hz'
  have hfixed := snd_eq_of_mem_support_simulateQ_hybVerifierMessageImpl oSpecImpl _ a.2.2 _ hs
  have hcarrier : b.2.2 = a.2.2 := hk.symm.trans hfixed
  have hmem (hm : MemoConsistent (U := U) a.2.2 a.2.1) :
      MemoConsistent (U := U) b.2.2 b.2.1 := by
    have hml := hyb3StackStep_memo_consistent oSpecImpl t a.1 a.2.1 a.2.2
      hm hz answer b.1 b.2.1 he
    exact hk ▸ hml
  cases t with
  | inl t =>
    rw [hyb3StackStep_inl, support_map] at hz
    obtain ⟨p, _, rfl⟩ := hz
    have hstate : a.1 = b.1 := congrArg (fun r => r.1.2) (Option.some.inj he)
    have hmemo : a.2.1 = b.2.1 := congrArg Prod.snd (Option.some.inj he)
    have hba : b = a := Prod.ext hstate.symm (Prod.ext hmemo.symm hcarrier)
    subst b
    exact SupportedHistoryFacts.refl a
  | inr dq =>
    have raw := hyb3StackStep_duplex_raw_support oSpecImpl dq a.1 a.2.1 a.2.2
      z hz answer b.1 b.2.1 he
    have ht := ProverTransform.d2sQueryStep_trace_append dq a.1 _ raw answer b.1 rfl
    refine ⟨⟨[⟨dq, answer⟩], ht.symm⟩, hcarrier,
      fun hm => d2sQueryStep_mirrors dq a.1 hm _ raw answer b.1 rfl,
      fun hm hc => (hyb3StackStep_queryEffect oSpecImpl dq a.1 a.2.1 a.2.2
        z hz answer b.1 b.2.1 he).cache_sources hc (ForwardFirstCover.of_mirrorsQueryLog hm),
      hmem, fun hm hh => d2sQueryStep_hashFunctional dq a.1 hm hh _ raw answer b.1 rfl,
      fun source hc => d2sQueryStep_preserves_sourceCoverage dq a.1 hc _ raw answer b.1 rfl, ?_⟩
    rintro ⟨obs, hobs⟩ hgood
    exact observer_exists_of_good_raw_step obs dq answer b.1 (by simpa only [hobs] using raw) hgood

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- The actual successful history has one joint invariant certificate. Abort-inclusive
terminal histories keep using the unchanged native supported-history relation. -/
theorem supported_history_facts
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) a b) :
    SupportedHistoryFacts a b := by
  induction history with
  | refl => exact SupportedHistoryFacts.refl a
  | tail _ step ih => exact ih.trans (step.facts oSpecImpl)

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Raw traces grow by prefix extension along the actual supported execution history. -/
theorem trace_prefix_of_supported_history
    (h : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) a b) :
    a.1.trace.IsPrefix b.1.trace :=
  (supported_history_facts oSpecImpl h).tracePrefix

section TerminalTrace

variable {ι : Type} {oSpec : OracleSpec ι}

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- The observer never loses earlier trace entries, even on an abort. -/
theorem hyb3TerminalObserver_trace_prefix (oSpecImpl : QueryImpl oSpec ProbComp)
    {α : Type} (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (memo : Memo) (kc : DIPCarrier)
    (z) (hz : z ∈ support (hyb3TerminalObserver oSpecImpl P qs memo kc)) :
    ∃ suffix, qs.trace ++ suffix = z.2.trace := by
  obtain ⟨_, _, history⟩ := (hyb3TerminalObserver_history oSpecImpl P qs memo kc z hz).1
  exact trace_prefix_of_supported_history oSpecImpl history

end TerminalTrace

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Every newly recorded trace position is crossed by an actual supported query step.
Both the execution prefix and suffix are retained for invariant transport. -/
theorem supported_history_crosses_trace_position
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) a b) :
    ∀ j, a.1.trace.length ≤ j → j < b.1.trace.length →
      ∃ before after,
        Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) a before ∧
        Hyb3SupportedStep oSpecImpl before after ∧
        Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) after b ∧
        before.1.trace.length = j ∧ after.1.trace.length = j + 1 := by
  induction history with
  | refl => intro j hlo hhi; omega
  | @tail middle last history step ih =>
    intro j hlo hhi
    by_cases hm : j < middle.1.trace.length
    · obtain ⟨before, after, hpre, hstep, hpost, hb, ha⟩ := ih j hlo hm
      exact ⟨before, after, hpre, hstep, hpost.tail step, hb, ha⟩
    · have hg := step.trace_growth oSpecImpl
      rcases hg with he | ⟨entry, he⟩
      · rw [he] at hhi
        omega
      · have hlen : last.1.trace.length = middle.1.trace.length + 1 := by
          simp [he]
        exact ⟨middle, last, history, step, Relation.ReflTransGen.refl,
          by omega, by omega⟩

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Locate the actual query that appended a specified occurrence, with its exact prior trace
and the remaining supported history. This applies to inherited table-hit source occurrences. -/
theorem supported_history_at_occurrence
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) a b)
    (pre post : QueryLog (duplexSpongeOracle StmtIn U))
    (entry : Sigma (duplexSpongeOracle StmtIn U))
    (htrace : b.1.trace = pre ++ entry :: post)
    (hstart : a.1.trace.length ≤ pre.length) :
    ∃ before after,
      Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) a before ∧
      Hyb3SupportedStep oSpecImpl before after ∧
      Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) after b ∧
      before.1.trace = pre ∧ after.1.trace = pre ++ [entry] := by
  obtain ⟨before, after, hpre, hstep, hpost, hb, ha⟩ :=
    supported_history_crosses_trace_position oSpecImpl history pre.length hstart
      (by simp [htrace])
  have hpafter := trace_prefix_of_supported_history oSpecImpl hpost
  have hpbefore := trace_prefix_of_supported_history oSpecImpl (.head hstep hpost)
  have hpreFinal : pre.IsPrefix b.1.trace := ⟨entry :: post, htrace.symm⟩
  have hafterFinal : (pre ++ [entry]).IsPrefix b.1.trace :=
    ⟨post, by simpa [List.append_assoc] using htrace.symm⟩
  refine ⟨before, after, hpre, hstep, hpost, ?_, ?_⟩
  · exact (List.prefix_of_prefix_length_le hpbefore hpreFinal (by omega)).eq_of_length hb
  · have hlen : after.1.trace.length = (pre ++ [entry]).length := by simp [ha]
    exact (List.prefix_of_prefix_length_le hpafter hafterFinal (by omega)).eq_of_length hlen

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A history step that appends a specified occurrence is a supported execution of that
exact duplex query, with the recorded answer. Ambient steps cannot append occurrences. -/
theorem Hyb3SupportedStep.duplex_of_append
    (h : Hyb3SupportedStep oSpecImpl a b)
    (entry : Sigma (duplexSpongeOracle StmtIn U))
    (htrace : b.1.trace = a.1.trace ++ [entry]) :
    ∃ z, z ∈ support (hyb3StackStepₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (Sum.inr entry.1) a.1 a.2.1 a.2.2) ∧
      z.1.1 = some ((entry.2, b.1), b.2.1) ∧ z.2 = b.2.2 := by
  obtain ⟨t, z, hz, answer, he, hk⟩ := h
  cases t with
  | inr dq =>
    have ht := ProverTransform.d2sQueryStep_trace_append dq a.1 _
      (hyb3StackStep_duplex_raw_support oSpecImpl dq a.1 a.2.1 a.2.2
        z hz answer b.1 b.2.1 he) answer b.1 rfl
    have hentry : (⟨dq, answer⟩ : Sigma (duplexSpongeOracle StmtIn U)) = entry := by
      simpa only [List.append_cancel_left_eq, List.singleton_inj] using ht.symm.trans htrace
    subst entry
    exact ⟨z, hz, he, hk⟩
  | inl t =>
    rw [hyb3StackStep_inl, support_map] at hz
    obtain ⟨p, _, rfl⟩ := hz
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨_, hs⟩, _⟩ := he
    have ht := congrArg D2SQueryState.trace hs
    have hl := congrArg List.length (ht.trans htrace)
    simp at hl

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A reachable inherited table hit at a valid source boundary has answer coverage derived
from its actual historical source query. The witness retains the reachable birth state and
its memo lookup, allowing carrier consistency to be recovered without a new public assumption. -/
theorem sourceCoverage_of_reachable_table_hit
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) a b)
    (hempty : a.1.trace = [])
    (hm : a.1.trΔ.MirrorsQueryLog a.1.trace)
    (hc : CacheSourceInvariant T_H T_P a.2.1 a.1.trace a.1.rateCacheP)
    (hnd : NondegenerateRounds pSpec) (hgood : ¬ BadEventDS.E b.1.trace)
    (state answer : CanonicalSpongeState U)
    (out : Backtrack.BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (msgs : pSpec.MessagesUpTo out.roundIdx.1.castSucc)
    (hbt : Backtrack.backTrackFwd (δ := δ) (pSpec := pSpec) b.1.trace b.1.trΔ
      b.1.h_inv state (b.1.trace.length + 1) = .some out)
    (hhit : TraceTableOps.inlu b.1.trΔ.p state = some answer)
    (himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (hparse : TraceTransform.hybEncodedProverMessagesBefore?
      (pSpec := pSpec) (U := U) out.roundIdx out.encodedProverMessages = some msgs) :
    ∃ response born,
      Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) a born ∧
      lookupD2SAlgoMemo born.2.1 out.roundIdx out.stmt
        (SaltCodec.encode (Salt := Salt) out.salt) out.encodedProverMessages = some response ∧
      SourceResponseCovered T_H T_P (sourceMemoEntry (Salt := Salt) out response)
        b.1.trace b.1.rateCacheP := by
  have hbm := (supported_history_facts oSpecImpl history).mirror hm
  obtain ⟨pre, post, htrace, horigin⟩ := source_table_hit_origin b.1.trace b.1.trΔ
    b.1.h_inv hbm hgood state answer out hbt hhit
  obtain ⟨before, after, hpre, hstep, hpost, hb, ha⟩ :=
    supported_history_at_occurrence oSpecImpl history pre post ⟨dsPermQuery state, answer⟩
      htrace (by simp [hempty])
  have previous := supported_history_facts oSpecImpl hpre
  have hmirror := previous.mirror hm
  have hsources := previous.cache hm hc
  have hsub : before.1.trΔ.IsSubsetOfQueryLog pre := by
    simpa only [hb] using before.1.h_inv
  have hor := horigin before.1.trΔ hsub (by simpa only [hb] using hmirror)
  have hscan : Backtrack.backTrackFwd (δ := δ) (pSpec := pSpec)
      before.1.trace before.1.trΔ before.1.h_inv state
      (before.1.trace.length + 1) = .some out := by
    exact (backTrackFwd_congr_trace hb before.1.h_inv hsub state
      (before.1.trace.length + 1)).trans (by simpa only [hb] using hor.1)
  have hgoodBefore : ¬ BadEventDS.E before.1.trace := by
    obtain ⟨tail, htail⟩ :=
      trace_prefix_of_supported_history oSpecImpl (.head hstep hpost)
    exact not_E_prefix (by rwa [htail])
  have hcache := hsources.pop_none_of_backTrackFwd_some hnd hgoodBefore before.1.h_inv
    (ForwardFirstCover.of_mirrorsQueryLog hmirror) hscan
  obtain ⟨z, hz, he, _⟩ := hstep.duplex_of_append oSpecImpl
    ⟨dsPermQuery state, answer⟩ (by simpa only [hb] using ha)
  have _ := hparse
  obtain ⟨response, hlookup, hcoverage⟩ :=
    (hyb3StackStep_queryEffect oSpecImpl (dsPermQuery state) before.1 before.2.1 before.2.2
      z hz answer after.1 after.2.1 he).source_coverage
        (ForwardFirstCover.of_mirrorsQueryLog hmirror) out hscan hcache himg hor.2
  exact ⟨response, after, hpre.tail hstep, hlookup,
    (supported_history_facts oSpecImpl hpost).covered _ hcoverage⟩

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Inherited source coverage can be paired with exact ideal-table readback. The answer
is recovered from an actual reachable birth memo, not assumed consistent after the fact. -/
theorem consistent_sourceCoverage_of_reachable_table_hit
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) a b)
    (hempty : a.1.trace = [])
    (hm : a.1.trΔ.MirrorsQueryLog a.1.trace)
    (hc : CacheSourceInvariant T_H T_P a.2.1 a.1.trace a.1.rateCacheP)
    (hmemo : MemoConsistent (U := U) a.2.2 a.2.1)
    (hnd : NondegenerateRounds pSpec) (hgood : ¬ BadEventDS.E b.1.trace)
    (state answer : CanonicalSpongeState U)
    (out : Backtrack.BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (msgs : pSpec.MessagesUpTo out.roundIdx.1.castSucc)
    (hbt : Backtrack.backTrackFwd (δ := δ) (pSpec := pSpec) b.1.trace b.1.trΔ
      b.1.h_inv state (b.1.trace.length + 1) = .some out)
    (hhit : TraceTableOps.inlu b.1.trΔ.p state = some answer)
    (himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (hparse : TraceTransform.hybEncodedProverMessagesBefore?
      (pSpec := pSpec) (U := U) out.roundIdx out.encodedProverMessages = some msgs) :
    ∃ response,
      SourceResponseCovered T_H T_P (sourceMemoEntry (Salt := Salt) out response)
        b.1.trace b.1.rateCacheP ∧
      (Codec.instDeserializeChallenge (pSpec := pSpec) (U := U) out.roundIdx).deserialize
        response = b.2.2 ⟨out.roundIdx, ((out.stmt, SaltCodec.encode out.salt), msgs)⟩ := by
  obtain ⟨response, born, hborn, hlookup, hcoverage⟩ :=
    sourceCoverage_of_reachable_table_hit oSpecImpl history hempty hm hc hnd hgood
      state answer out msgs hbt hhit himg hparse
  have hb := supported_history_facts oSpecImpl hborn
  have hf := supported_history_facts oSpecImpl history
  refine ⟨response, hcoverage, ?_⟩
  have hdecode := rateOnly_deserialize_lookupMemo_eq_carrier (hb.memo hmemo) hparse hlookup
  simpa only [hb.carrier, hf.carrier] using hdecode

end HistoryTrace

-- Expose the first logged step and transport its source certificate through the continuation.
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Executing a recognized source query records its actual BackTrack call, and every
successful continuation retains this occurrence. No goodness premise is needed to record it. -/
theorem hyb3Stack_query_sourceFiring
    {ι : Type} {oSpec : OracleSpec ι} {α : Type}
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (state : CanonicalSpongeState U)
    (cont : CanonicalSpongeState U → OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState)
    (memo : Memo)
    (kc : DIPCarrier)
    (expected : Backtrack.BacktrackOutput (δ := δ) (StmtIn := StmtIn)
      (pSpec := pSpec) (U := U))
    (hm : qs.trΔ.MirrorsQueryLog qs.trace)
    (hbt : Backtrack.backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv
      state (qs.trace.length + 1) = .some expected) :
    ∀ z ∈ support (hyb3Stackₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      ((query (spec := oSpec + duplexSpongeOracle StmtIn U)
        (Sum.inr (dsPermQuery state))) >>= cont) qs memo kc),
      ∀ answer next memo', z.1.1 = some ((answer, next), memo') →
        RecordedSourceFiring T_H T_P expected next.trace state := by
  intro z hz answer next memo' he
  rw [hyb3Stack_bind] at hz
  obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  rw [hyb3Stack_query] at hp
  cases hv : p.1.1 with
  | none =>
    simp only [hv, support_pure, Set.mem_singleton_iff] at hz
    subst z
    cases he
  | some pair =>
    have hs := hyb3StackStep_duplex_raw_support oSpecImpl (dsPermQuery state)
      qs memo kc p hp pair.1.1 pair.1.2 pair.2 hv
    have ht := ProverTransform.d2sQueryStep_trace_append (dsPermQuery state) qs _ hs
      pair.1.1 pair.1.2 rfl
    have hf : RecordedSourceFiring T_H T_P expected pair.1.2.trace state := by
      rw [ht]
      exact RecordedSourceFiring.of_query qs.trace qs.trΔ qs.h_inv
        (DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover.of_mirrorsQueryLog hm) state pair.1.1
        expected hbt
    simp only [hv] at hz
    rw [support_map] at hz
    obtain ⟨q, hq, hqz⟩ := hz
    subst z
    have hrun := (hyb3Stack_success_certificate oSpecImpl (cont pair.1.1)
      pair.1.2 pair.2 p.2 q hq answer next memo' he).1
    obtain ⟨later, hlater⟩ := trace_prefix_of_supported_history oSpecImpl hrun
    rw [← hlater]
    exact hf.append later

-- Interpret the existing layout walk directly through the logged stateful hybrid.

end DuplexSpongeFS.KeyLemma
