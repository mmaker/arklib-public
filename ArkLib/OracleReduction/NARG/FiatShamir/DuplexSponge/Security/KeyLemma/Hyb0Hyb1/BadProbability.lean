/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.EvalDist.EvalDistEq
public import VCVio.EvalDist.ProbabilityBounds

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.RateOnlyRefinement
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GameNormalForms
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostInvariant
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.Preliminaries
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.AbortAnalysis

/-!
# The raw source computation and its bad-event flag

`rawSyntacticRun` is the rate-only runner as one oracle computation. A raw `D2SQuery` abort
implies `E` ([CO25, Lemma 5.18]), so the flag's bad event is bounded by the terminal-trace event of
the first-bad count.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleReduction
open MeasureTheory
open scoped ENNReal

namespace DuplexSpongeFS.ProverTransform

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack

variable {StmtIn : Type} {n : Nat} {pSpec : ProtocolSpec n}
  {ι : Type} {oSpec : OracleSpec ι}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [VCVCompatible StmtIn]
  [codec : Codec pSpec U] {δ : Nat}
  [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [DecidableEq StmtIn] [DecidableEq U] [SampleableType U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, DecidableEq (pSpec.Message i)]

/-! ## The combined prover–verifier budget

Only duplex-sponge queries are counted; the honest verifier contributes `1 + L_total`.
-/

omit [(i : pSpec.MessageIdx) → DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
/-- Combined-query budget: the prover contributes at most `t` counted calls. -/
theorem probEvent_saltedSharedRaw_terminalBad_le_total
    {StmtOut : Type}
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (impl : QueryImpl
      (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (t : ℕ)
    (hMaliciousBound : IsQueryBoundP maliciousProver
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t) :
    Pr{let result ← statefulRawRun (T_H := T_H) (T_P := T_P) oSpecImpl
            (impl.liftTarget (StateT Unit ProbComp))
            (saltedTraceResidual (StmtIn := StmtIn) (StmtOut := StmtOut)
              (pSpec := pSpec) (U := U) (δ := δ) V maliciousProver)
            (D2SRateOnlyObserverState.initial
              (δ := δ) (T_H := T_H) (T_P := T_P)
              (StmtIn := StmtIn) (pSpec := pSpec) (U := U)).normal.state ()}[
      BadEventDS.E result.2.1.trace] ≤
      ((Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) *
        Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞) /
        BadEventDS.capacitySpaceSize (U := U) := by
  classical
  simpa only [Nat.cast_mul, mul_zero, zero_add] using
    probEvent_statefulRawRun_unit_terminalBad_le (T_H := T_H) (T_P := T_P)
      oSpecImpl impl hunit
      (p := Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
      (fun _ => trivial)
      (Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec))
      (saltedTraceResidual (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) (δ := δ) V maliciousProver)
      (D2SRateOnlyObserverState.initial
        (δ := δ) (T_H := T_H) (T_P := T_P)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      0
      (by
        simpa using Nat.le_of_eq
          (D2SRateOnlyObserverState.initial_baseTrace_length
            (δ := δ) (T_H := T_H) (T_P := T_P)
            (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
      (Hyb0Hyb1.isQueryBoundP_dsQuery_prover_bind_verifier_total
        maliciousProver V hMaliciousBound)

end DuplexSpongeFS.ProverTransform

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.BadEventDS DuplexSpongeFS.AbortAnalysis

/-! ## Generic plumbing -/

section Plumbing

end Plumbing

noncomputable section

/-! ## The raw runner as one source computation -/

section Syntactic

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  [DecidableEq StmtIn]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- The wide `Hyb₁` oracle surface: ambient `oSpec` plus the verifier-message family with its two
auxiliary sampling slots. -/
local notation "HybSpecₐ" =>
  oSpec + D2SVerifierMessagePlusUnitOracle (U := U) (gSpec (U := U) StmtIn pSpec δ)

/-- **The raw rate-only runner, uninterpreted**: `statefulRawRun` with ambient queries on the
`oSpec` summand and the D2S step tree embedded into the `gSpec` summand. -/
def rawSyntacticRun {α : Type}
    (comp : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (state : D2SQueryState StmtIn pSpec U δ T_H T_P) :
    OracleComp HybSpecₐ (Option α × D2SQueryState StmtIn pSpec U δ T_H T_P × Unit) :=
  statefulRawRun ⟨fun t => query (spec := HybSpecₐ) (.inl t)⟩
    ((stepInj (U := U) (oSpec := oSpec) (gSpec (U := U) StmtIn pSpec δ)).liftTarget
      (StateT Unit (OracleComp HybSpecₐ))) comp state ()

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U] in
/-- One ambient request of `rawSyntacticRun` in explicit normal form. -/
lemma rawSyntacticRun_ambientBind {α : Type} (t : ι)
    (continuation : oSpec.Range t → OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (state : D2SQueryState StmtIn pSpec U δ T_H T_P) :
    rawSyntacticRun (T_H := T_H) (T_P := T_P)
        (OracleComp.queryBind (.inl t) continuation) state =
      ((liftM (OracleSpec.query (spec := HybSpecₐ) (Sum.inl t))) >>= fun ambient =>
        rawSyntacticRun (T_H := T_H) (T_P := T_P) (continuation ambient) state) := rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U] in
/-- One duplex-sponge request of `rawSyntacticRun` in explicit normal form. -/
lemma rawSyntacticRun_queryBind {α : Type}
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (continuation : (duplexSpongeOracle StmtIn U).Range q →
      OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (state : D2SQueryState StmtIn pSpec U δ T_H T_P) :
    rawSyntacticRun (T_H := T_H) (T_P := T_P)
        (OracleComp.queryBind (.inr q) continuation) state =
      (do
        let rawResult ← simulateQ
          (stepInj (U := U) (oSpec := oSpec) (gSpec (U := U) StmtIn pSpec δ))
          (((d2sQueryStep q).run state).run)
        match rawResult with
        | none => pure (none, state, ())
        | some (answer, state') =>
            rawSyntacticRun (T_H := T_H) (T_P := T_P) (continuation answer) state') := by
  unfold rawSyntacticRun
  change ((simulateQ ((stepInj (U := U) (oSpec := oSpec)
      (gSpec (U := U) StmtIn pSpec δ)).liftTarget (StateT Unit (OracleComp HybSpecₐ)))
        (((d2sQueryStep q).run state).run)).run () >>= _) = _
  rw [simulateQ_liftTarget]
  change ((simulateQ (stepInj (U := U) (oSpec := oSpec)
      (gSpec (U := U) StmtIn pSpec δ)) (((d2sQueryStep q).run state).run) >>= fun r =>
        pure (r, ())) >>= _) = _
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  rintro (_ | ⟨answer, next⟩) <;> rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U] in
/-- **The raw runner as one source computation.** Interpreting `rawSyntacticRun` under a
stateless base is the raw rate-only runner at the handlers the base induces on the two
summands. -/
theorem simulateQ_rawSyntacticRun (base : QueryImpl HybSpecₐ ProbComp)
    {α : Type} (comp : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (state : D2SQueryState StmtIn pSpec U δ T_H T_P) :
    simulateQ base (rawSyntacticRun (T_H := T_H) (T_P := T_P) comp state) =
      statefulRawRun (T_H := T_H) (T_P := T_P)
        ⟨fun t => base (Sum.inl t)⟩
        (QueryImpl.liftTarget (StateT Unit ProbComp) ⟨fun t => base (Sum.inr t)⟩)
        comp state () := by
  unfold rawSyntacticRun
  rw [simulateQ_statefulRawRun]
  congr 1
  apply QueryImpl.ext
  intro t
  exact simulateQ_spec_query base (.inl t)

/-! ### A raw abort only happens once `E` has already fired -/

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U] in
/-- **[CO25, Lemma 5.18]**, lifted to a whole run: `statefulRawRun` returns `none` only at
terminal states whose trace satisfies `E`. -/
theorem statefulRawRun_abort_implies_E
    (hRounds : NondegenerateRounds pSpec)
    (oSpecImpl : QueryImpl oSpec ProbComp)
    {S : Type} (impl : QueryImpl
      (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
      (StateT S ProbComp))
    {α : Type} (comp : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (state : D2SQueryState StmtIn pSpec U δ T_H T_P) (privateState : S) :
    ∀ result ∈ support (statefulRawRun oSpecImpl impl comp state privateState),
      result.1 = none → E result.2.1.trace := by
  induction comp using OracleComp.inductionOn generalizing state privateState with
  | pure value =>
    intro result hResult hnone
    change result ∈ support (pure (some value, state, privateState) : ProbComp _) at hResult
    obtain rfl := (mem_support_pure_iff ..).mp hResult
    cases hnone
  | query_bind request continuation ih =>
    intro result hResult
    cases request with
    | inl t =>
      change result ∈ support (oSpecImpl t >>= _) at hResult
      obtain ⟨ambient, _, hResult⟩ := (mem_support_bind_iff ..).mp hResult
      exact ih ambient state privateState result hResult
    | inr q =>
      change result ∈ support
        ((simulateQ impl (((d2sQueryStep q).run state).run)).run privateState >>= _) at hResult
      obtain ⟨⟨rawResult, finalS⟩, hRawResult, hResult⟩ := (mem_support_bind_iff ..).mp hResult
      cases rawResult with
      | none =>
        obtain rfl := (mem_support_pure_iff ..).mp hResult
        intro _
        apply d2sQuery_abort_implies_bad_event q state hRounds
        intro hno
        exact hno (mem_support_of_mem_support_simulateQ_run impl _ privateState hRawResult)
      | some pair => exact ih pair.1 pair.2 finalS result hResult

end Syntactic

/-! ## Bad-event flags and the stateless `Hyb₁` handlers -/

section EagerLeft

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  [DecidableEq StmtIn]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local instance instSampleableUEager : SampleableType U := (SampleableType.ofFintype _)

local notation "HybSpecₑ" =>
  oSpec + D2SVerifierMessagePlusUnitOracle (U := U) (gSpec (U := U) StmtIn pSpec δ)

/-- The flag a raw run reports: its terminal trace, or `none` on a `D2SQuery` abort. -/
def rawFlag {α : Type}
    (result : Option α × D2SQueryState StmtIn pSpec U δ T_H T_P × Unit) : DSTraceFlag StmtIn U :=
  result.1.map (fun _ => result.2.1.trace)

/-- The initial `D2SQuery` state. -/
def d2sInitState : D2SQueryState StmtIn pSpec U δ T_H T_P :=
  (D2SRateOnlyObserverState.initial
    (δ := δ) (T_H := T_H) (T_P := T_P)
    (StmtIn := StmtIn) (pSpec := pSpec) (U := U)).normal.state

variable (oSpecImpl : QueryImpl oSpec ProbComp)

/-- The stateless `Hyb₁` base at a fixed eagerly sampled table `g ← 𝒟_Σ`. -/
def eagerBase (g : QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id) :
    QueryImpl HybSpecₑ ProbComp :=
  hybFlatImpl (instSampleable := (SampleableType.ofFintype _)) (U := U) oSpecImpl g

/-- **The stateless D2S handler at a fixed table `g`**: verifier-message queries read `g`, the
`(Unit →ₒ U)` slot samples `𝒰(Σ)`, and `unifSpec` passes through. -/
def implG (g : QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id) :
    QueryImpl (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
      ProbComp :=
  ⟨fun t => eagerBase (U := U) oSpecImpl g (Sum.inr t)⟩

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeSize U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)] [DecidableEq StmtIn]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- `implG` samples the `(Unit →ₒ U)` slot uniformly. -/
lemma implG_unit (g : QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id) :
    implG (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) oSpecImpl g (Sum.inr (Sum.inl ()))
      = ($ᵗ U : ProbComp U) := rfl

/-! ### Per-leg plumbing -/

omit [DecidableEq (GKey StmtIn pSpec U δ)]
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U] in
/-- **A raw run's flag is bad only where `E` fired**, since an abort implies `E`. -/
lemma flagBad_rawFlag_imp_E (hRounds : NondegenerateRounds pSpec)
    (impl : QueryImpl
      (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) ProbComp)
    {α : Type} (comp : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (state : D2SQueryState StmtIn pSpec U δ T_H T_P) :
    ∀ r ∈ support (statefulRawRun (T_H := T_H) (T_P := T_P) oSpecImpl
        (impl.liftTarget (StateT Unit ProbComp)) comp state ()),
      flagBad (rawFlag (T_H := T_H) (T_P := T_P) r) → E r.2.1.trace := by
  intro r hr hbad
  cases h : r.1 with
  | some value =>
    simpa only [rawFlag, h, Option.map_some, flagBad, badOfOptionTrace, id_eq, Option.elim_some]
      using hbad
  | none => exact statefulRawRun_abort_implies_E hRounds oSpecImpl _ comp state () r hr h

omit [SpongeSize U] in
/-- If each tail's event probability is at most the indicator of `q` at the head's value, the
bind's event probability is at most `Pr[q]` on the head. -/
lemma prEvent_bind_le_head {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (p : β → Prop) (q : α → Prop)
    (h : ∀ x ∈ support mx, Pr{let y ← f x}[p y] ≤ Pr{let y ← (pure x : ProbComp α)}[q y]) :
    Pr{let y ← mx >>= f}[p y] ≤ Pr{let x ← mx}[q x] := by
  have hb := prEvent_bind_mono_of_forall_le_of_support mx f pure p q h
  rwa [bind_pure] at hb

/-! ### Laws and event probabilities -/

omit [SpongeSize U] in
/-- Equal laws give equal event probabilities. -/
lemma prEvent_of_evalDist_eq {α : Type} {mx my : ProbComp α}
    (h : (letI : MeasurableSpace α := ⊤; 𝒟[mx] = 𝒟[my])) (p : α → Prop) :
    Pr{let x ← mx}[p x] = Pr{let x ← my}[p x] := (evalDistEq_iff_evalDist_eq.mpr h).prEvent_eq p

end EagerLeft

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
