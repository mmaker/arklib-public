/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostHandler
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.LazySampling
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.LoggedRun

/-!
# The canonical `Hyb₁` observer

The native `Hyb₁` execution of the malicious prover followed by the honest verifier on the same
state, retaining the D2S state, memo, verifier-message cache, abort and chronological tagged
log.
-/

@[expose] public section

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
noncomputable section

structure State (M C E : Type) where
  live : Option M
  carrier : C
  log : List E
  phase : SourceTag

section Generic
variable {ι κ M C E A : Type} {src : OracleSpec ι} {mid : OracleSpec κ}

def finish (emit : SourceTag → QueryLog mid → List E) (phase : SourceTag) (initial : List E)
    (r : (Option (A × M) × QueryLog mid) × C) :
    Option (A × M) × State M C E :=
  (r.1.1, ⟨r.1.1.map Prod.snd, r.2, initial ++ emit phase r.1.2, phase⟩)

/-- The observer's instrumentation of one native logged query. The log and carrier of the
query that aborts are kept; after an abort the bookkeeping is frozen. -/
def handler (inner : QueryImpl src (StateT M (OptionT (OracleComp mid))))
    (outer : QueryImpl mid (StateT C ProbComp)) (idle : QueryImpl src ProbComp)
    (emit : SourceTag → QueryLog mid → List E) : QueryImpl src (StateT (State M C E) ProbComp) :=
  ⟨fun q => StateT.mk fun s =>
    match s.live with
    | none => do
      let a ← idle q
      pure (a, s)
    | some m => do
      let r ← loggedRun outer s.carrier (((inner q).run m).run)
      let next : State M C E :=
        ⟨r.1.1.map Prod.snd, r.2, s.log ++ emit s.phase r.1.2, s.phase⟩
      match r.1.1 with
      | none => do
        let a ← idle q
        pure (a, next)
      | some z => pure (z.1, next)⟩

end Generic

namespace Partial
variable {ι κ M C E A : Type} {src : OracleSpec ι} {mid : OracleSpec κ}

def finish (emit : SourceTag → QueryLog mid → List E) (phase : SourceTag) (initial : List E)
    (r : (Option (A × M) × QueryLog mid) × C) : Option (A × State M C E) :=
  r.1.1.map fun z => (z.1, ⟨some z.2, r.2, initial ++ emit phase r.1.2, phase⟩)

/-- The native partial interpretation: a D2S abort is an `OptionT` failure, and all other
coordinates stay joint. -/
def handler (inner : QueryImpl src (StateT M (OptionT (OracleComp mid))))
    (outer : QueryImpl mid (StateT C ProbComp))
    (emit : SourceTag → QueryLog mid → List E) :
    QueryImpl src (StateT (State M C E) (OptionT ProbComp)) :=
  ⟨fun q => StateT.mk fun s => match s.live with
    | none => failure
    | some m => OptionT.mk
      (finish emit s.phase s.log <$> loggedRun outer s.carrier (((inner q).run m).run))⟩

/-- The successful value, memo, cache and log of the partial interpretation agree with the
native computation; on abort both sides are `none`. -/
theorem run_eq_native (inner : QueryImpl src (StateT M (OptionT (OracleComp mid))))
    (outer : QueryImpl mid (StateT C ProbComp))
    (emit : SourceTag → QueryLog mid → List E)
    (emit_nil : ∀ phase, emit phase [] = [])
    (emit_append : ∀ phase l r, emit phase (l ++ r) = emit phase l ++ emit phase r)
    (P : OracleComp src A) (m : M) (c : C) (initial : List E) (phase : SourceTag) :
    ((simulateQ (handler inner outer emit) P).run ⟨some m, c, initial, phase⟩).run =
      finish emit phase initial <$>
        loggedRun outer c (((simulateQ inner P).run m).run) := by
  induction P using OracleComp.inductionOn generalizing m c initial phase with
  | pure a => simp [finish, emit_nil]
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, OptionT.run_bind,
      Option.elimM, handler, StateT.run_mk, OptionT.run_mk, loggedRun_bind,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    apply bind_congr
    rintro ⟨⟨result, fragment⟩, carrier⟩
    cases result with
    | none => simp [finish, loggedRun_pure]
    | some z =>
      simp only [finish, Option.map_some, Option.elim_some]
      have hrec := ih z.1 z.2 carrier (initial ++ emit phase fragment) phase
      simp only [handler, map_eq_bind_pure_comp] at hrec
      rw [hrec]
      apply bind_congr
      intro final
      simp [finish, emit_append, List.append_assoc]

end Partial
end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open ProtocolSpec
open DuplexSpongeFS DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.DSTraceStorage

section Lift

variable {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {M α : Type}

/-- **Running a `StateT M (OptionT _)` tower whose handler is a lifted total one.**  No abort is
possible and the memo is threaded unchanged, so the whole run is the underlying simulation
tagged by `some` and paired with the memo. -/
lemma runrun_simulateQ_lift (inj : QueryImpl spec₁ (OracleComp spec₂))
    (Z : OracleComp spec₁ α) (m : M) :
    ((simulateQ (⟨fun t => (StateT.lift (OptionT.lift (inj t)) :
        StateT M (OptionT (OracleComp spec₂)) _)⟩) Z).run m).run
      = (fun z => some (z, m)) <$> simulateQ inj Z := by
  change ((simulateQ ((inj.liftTarget (OptionT (OracleComp spec₂))).liftTarget
    (StateT M (OptionT (OracleComp spec₂)))) Z).run m).run = _
  simp only [simulateQ_liftTarget, StateT.run_monadLift, monadLift_self, bind_pure_comp,
    OptionT.run_map, OptionT.run_monadLift, Functor.map_map, Option.map_some]

end Lift

section D2SLift

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  [DecidableEq StmtIn]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {ιo : Type} {outerSpec : OracleSpec ιo}

omit [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible U] in
/-- **One `d2sQueryImpl` step over a lifted total handler, fully run.**  The `D2SQuery` abort is
the only source of `none`, and the memo comes back unchanged. -/
theorem d2sQueryImpl_lift_runrun {M : Type}
    (inj : QueryImpl (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
      (OracleComp outerSpec))
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P) (m : M) :
    ((((d2sQueryImpl (δ := δ) (T_H := T_H) (T_P := T_P)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          (m := StateT M (OptionT (OracleComp outerSpec)))
          ⟨fun t => StateT.lift (OptionT.lift (inj (Sum.inl t)))⟩
          ⟨fun t => StateT.lift (OptionT.lift (inj (Sum.inr t)))⟩ q).run st).run m).run)
      = (simulateQ inj (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
            (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q).run st).run) >>= fun z =>
          match z with
          | none => pure none
          | some p => pure (some (p, m))) := by
  rw [d2sQueryImpl_run]
  unfold d2sQueryImplRunRhs
  have hcomb : ((⟨fun t => StateT.lift (OptionT.lift (inj (Sum.inl t)))⟩ :
        QueryImpl (gSpec (U := U) StmtIn pSpec δ)
          (StateT M (OptionT (OracleComp outerSpec)))) +
      (⟨fun t => StateT.lift (OptionT.lift (inj (Sum.inr t)))⟩ :
        QueryImpl ((Unit →ₒ U) + unifSpec)
          (StateT M (OptionT (OracleComp outerSpec)))))
      = ⟨fun t => StateT.lift (OptionT.lift (inj t))⟩ := by
    apply QueryImpl.ext
    intro t
    rcases t with tg | taux <;> rfl
  rw [hcomb, StateT.run_bind, OptionT.run_bind, runrun_simulateQ_lift]
  rw [map_eq_bind_pure_comp, Option.elimM, bind_assoc]
  refine bind_congr fun z => ?_
  rw [Function.comp_apply, pure_bind]
  rcases z with _ | p
  · exact congrArg OptionT.run (congrFun StateT.run_failure' m)
  · rfl

end D2SLift

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Native
open DuplexSpongeFS DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.TraceTransform DuplexSpongeFS.Backtrack
open DuplexSpongeFS.KeyLemma.Hyb0Hyb1
open ProtocolSpec OracleComp.ProgramLogic.Relational
noncomputable section

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} [VCVCompatible StmtIn]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local instance instSampleableUCanonicalObserver : SampleableType U := (SampleableType.ofFintype _)
local notation "GSpec" => gSpec (U := U) StmtIn pSpec δ
local notation "Wide" => oSpec + D2SVerifierMessagePlusUnitOracle (U := U) GSpec
local notation "Source" => oSpec + duplexSpongeOracle StmtIn U
local notation "QS" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Memo" => QS × PUnit
local notation "Cache" => QueryCache (gSpec (U := U) StmtIn pSpec δ)
local notation "Entry" => SourceTag × Sigma (oSpec + GSpec)
local notation "CS" => State Memo Cache Entry
local notation "NARG" => DSFSTypedNARGString pSpec U δ

abbrev sourceImpl : QueryImpl Source (StateT Memo (OptionT (OracleComp Wide))) :=
  (d2fOuterImpl (T_H := T_H) (T_P := T_P)
    (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))).flattenStateT

def emit (phase : SourceTag) (l : QueryLog Wide) : List Entry :=
  (filterD2SVerifierMessagePlusUnitQueryLog (U := U) l).map (fun e => (phase, e))

omit [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)]
  [SpongeSize U] [LawfulTraceNablaImpl T_H T_P StmtIn U] in
theorem emit_nil (phase : SourceTag) : emit (oSpec := oSpec) (pSpec := pSpec)
    (StmtIn := StmtIn) (U := U) (δ := δ) phase [] = [] := rfl

omit [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)]
  [SpongeSize U] [LawfulTraceNablaImpl T_H T_P StmtIn U] in
theorem emit_append (phase : SourceTag) (l r : QueryLog Wide) :
    emit phase (l ++ r) = emit phase l ++ emit phase r := by
  simp [emit, filterD2SVerifierMessagePlusUnitQueryLog, List.filterMap_append, List.map_append]

/-- After an abort the ambient implementation may still be sampled, but the observer fields
are frozen. -/
def idle (impl : QueryImpl oSpec ProbComp) : QueryImpl Source ProbComp := ⟨fun
  | .inl q => impl q
  | .inr q => pure (dsDefaultAnswer (StmtIn := StmtIn) (U := U) q)⟩

/-- The canonical observer. Its value cache and verifier-message cache are the native ones;
padding is stored in rate-cache tails, not in the verifier-message cache. -/
def canonicalImpl (impl : QueryImpl oSpec ProbComp) : QueryImpl Source (StateT CS ProbComp) :=
  handler sourceImpl (hybVerifierMessageCacheImpl (U := U) impl) (idle impl) emit

def init : CS := ⟨some (default, ⟨⟩), ∅, [], .prover⟩

def flip (s : CS) : CS := {s with phase := .verifier}

/-- The native logged query tree, with the D2S state/`PUnit` association made explicit. -/
def sourceRun {A : Type} (P : OracleComp Source A) (m : Memo) :
    OracleComp Wide (Option (A × Memo)) :=
  ((simulateQ sourceImpl P).run m).run

/-- The flattened query tree equals the canonical two-`StateT` tower. -/
theorem sourceRun_eq_native {A : Type} (P : OracleComp Source A) (qs : QS) (memo : PUnit) :
    sourceRun P (qs, memo) =
      (Option.map (fun p => (p.1.1, p.1.2, p.2))) <$>
        ((((simulateQ (d2fOuterImpl (T_H := T_H) (T_P := T_P)
          (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))) P).run qs).run
            memo).run) := by
  rw [sourceRun, sourceImpl, simulateQ_flattenStateT_run]
  simp only [bind_pure_comp, OptionT.run_map]

/-- Per-step flattening, including the logs of aborting queries and cache updates. -/
theorem canonical_step_live (impl : QueryImpl oSpec ProbComp) (q : (Source).Domain)
    (m : Memo) (c : Cache) (l : List Entry) (phase : SourceTag) :
    (canonicalImpl impl q).run ⟨some m, c, l, phase⟩ = (do
      let r ← loggedRun (hybVerifierMessageCacheImpl (U := U) impl) c
        (sourceRun (liftM (OracleSpec.query (spec := Source) q)) m)
      let next : CS := ⟨r.1.1.map Prod.snd, r.2, l ++ emit phase r.1.2, phase⟩
      match r.1.1 with
      | none => do let a ← idle impl q; pure (a, next)
      | some z => pure (z.1, next)) := by
  simp only [canonicalImpl, handler, StateT.run_mk, sourceRun, simulateQ_spec_query]
  apply bind_congr
  intro r
  cases r.1.1 <;> rfl

local notation "RawGameOut" => StmtIn × Option StmtOut × NARG × List Entry

/-- The prover and verifier phases run by the native logged query trees and the
verifier-message cache. -/
def nativeGame (impl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) : ProbComp (Option RawGameOut × CS) := do
  let pr ← loggedRun (hybVerifierMessageCacheImpl (U := U) impl) ∅ (sourceRun P (default, ⟨⟩))
  let pstate := (finish emit .prover [] pr).2
  match pr.1.1 with
  | none => pure (none, pstate)
  | some pair => do
    let x := pair.1.1
    let π := pair.1.2
    let vr ← loggedRun (hybVerifierMessageCacheImpl (U := U) impl) pr.2
      (sourceRun (runForwardVerifierWide δ V x π) pair.2)
    let vstate := (finish emit .verifier pstate.log vr).2
    pure (some (x, (vr.1.1.map (fun p => p.1)).getD none, π, vstate.log), vstate)

/-- The observer game is the native execution, including both abort endpoints. -/
def observerGame (impl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) : ProbComp (Option RawGameOut × CS) :=
  nativeGame (T_H := T_H) (T_P := T_P) impl V P

/-- The observer game equals its direct native presentation. -/
theorem observerGame_eq_nativeGame (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    (letI : MeasurableSpace (Option RawGameOut × CS) := ⊤;
      𝒟[observerGame (T_H := T_H) (T_P := T_P) impl V P] =
        𝒟[nativeGame (T_H := T_H) (T_P := T_P) impl V P]) := rfl

/-- The observer game projects to the canonical cache game of `Hyb₁`; its log is the ordered
tagged log before the trace map. -/
theorem nativeGame_project (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    Prod.fst <$> nativeGame (T_H := T_H) (T_P := T_P) impl V P =
      (simulateQ (hybVerifierMessageCacheImpl (U := U) impl)
        (hybridGame (T_H := T_H) (T_P := T_P) hyb1GImpl V P).run).run' ∅ := by
  rw [StateT.run'_eq, hybridGame_run_eq_prover_verifier_bind, simulateQ_bind,
    StateT.run_bind, map_bind]
  simp only [nativeGame, map_bind, sourceRun_eq_native, loggedRun_map, bind_map_left,
    d2fRaw, d2fRawFrom]
  change _ = loggedRun (hybVerifierMessageCacheImpl (U := U) impl) ∅
    ((((simulateQ (d2fOuterImpl (T_H := T_H) (T_P := T_P) hyb1GImpl) P).run default).run
      default).run) >>= _
  apply bind_congr
  intro pr
  rcases hp : pr.1.1 with _ | pair
  · simp
  · simp only [Option.map_some, finish, List.nil_append]
    simp only [sourceRun_eq_native, loggedRun_map, bind_map_left,
      simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind]
    change _ = loggedRun (hybVerifierMessageCacheImpl (U := U) impl) pr.2
      ((((simulateQ (d2fOuterImpl (T_H := T_H) (T_P := T_P) hyb1GImpl)
        (runForwardVerifierWide δ V pair.1.1.1 pair.1.1.2)).run pair.1.2).run pair.2).run) >>= _
    apply bind_congr
    intro vr
    rcases hv : vr.1.1 with _ | pairV <;> simp [emit]

local notation "Key" => GKey StmtIn pSpec U δ

/-- Ambient native queries pass through without altering the D2S state or PUnit memo. -/
theorem source_ambient (q : ι) (m : Memo) :
    ((sourceImpl (oSpec := oSpec) (Sum.inl q)).run m).run =
      (do let a ← liftM (OracleSpec.query (spec := Wide) (Sum.inl q)); pure (some (a, m))) := by
  rcases m with ⟨qs, memo⟩
  have h := sourceRun_eq_native (oSpec := oSpec)
    (liftM (OracleSpec.query (spec := Source) (Sum.inl q))) qs memo
  have native :
      (((d2fOuterImpl (T_H := T_H) (T_P := T_P)
        (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
          (Sum.inl q)).run qs).run memo).run =
        ((liftM (OracleSpec.query (spec := Wide) (Sum.inl q)) : OracleComp Wide _) >>=
          fun a => pure (some ((a, qs), memo))) := rfl
  simpa only [sourceRun, simulateQ_spec_query, native, map_bind, map_pure,
    Option.map_some] using h

/-- A raw step interpreted through the native `Hyb₁` source: auxiliary and verifier-message
queries are injected in order, and abort is the raw inner `Option` value. -/
theorem source_ds (q : (duplexSpongeOracle StmtIn U).Domain) (qs : QS) (memo : PUnit) :
    ((sourceImpl (oSpec := oSpec) (.inr q)).run (qs, memo)).run =
      (Option.map (fun z => (z.1, (z.2, memo)))) <$>
        simulateQ (stepInj (oSpec := oSpec) (U := U) GSpec)
          (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
            (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q).run qs).run) := by
  let inj : QueryImpl (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
      (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) GSpec)) :=
    QueryImpl.ofLift _ (OracleComp _)
  let step := d2sQueryImpl (δ := δ) (T_H := T_H) (T_P := T_P)
    (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
    (gImpl := hyb1GImpl)
    (auxImpl := ⟨fun aux => query
      (spec := D2SVerifierMessagePlusUnitOracle (U := U) GSpec) (Sum.inr aux)⟩) q
  have inner : ((step.run qs).run memo).run =
      (Option.map (fun z => (z, memo))) <$>
        (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q).run qs).run) := by
    have lifted := d2sQueryImpl_lift_runrun inj q qs memo
    change ((step.run qs).run memo).run = _ at lifted
    rw [map_eq_bind_pure_comp]
    refine lifted.trans ?_
    simp only [inj, simulateQ_ofLift_eq_self]
    apply bind_congr
    intro result
    cases result <;> rfl
  have native :
      (((d2fOuterImpl (oSpec := oSpec) (T_H := T_H) (T_P := T_P)
        (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
          (Sum.inr q)).run qs).run memo).run =
        simulateQ (stepInj (oSpec := oSpec) (U := U) GSpec) (((step.run qs).run memo).run) := rfl
  have h := sourceRun_eq_native (oSpec := oSpec)
    (liftM (OracleSpec.query (spec := Source) (Sum.inr q))) qs memo
  simpa only [sourceRun, simulateQ_spec_query, native, inner, simulateQ_map,
    Functor.map_map, Function.comp_def, inj, simulateQ_ofLift_eq_self, Option.map_map] using h

/-- A deterministic raw DS face stays deterministic through the canonical interpreter. -/
theorem source_ds_of_pure (q : (duplexSpongeOracle StmtIn U).Domain)
    (qs qs' : QS) (memo : PUnit)
    (a : (duplexSpongeOracle StmtIn U).Range q)
    (raw : (d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q).run qs = pure (a, qs')) :
    ((sourceImpl (oSpec := oSpec) (Sum.inr q)).run (qs, memo)).run =
      pure (some (a, (qs', memo))) := by
  rw [source_ds, raw]
  simp

/-- A deterministic native DS face adds no filtered log entry and keeps the verifier-message
cache. -/
theorem canonical_ds_of_pure (impl : QueryImpl oSpec ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (qs qs' : QS) (memo : PUnit)
    (a : (duplexSpongeOracle StmtIn U).Range q)
    (raw : (d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q).run qs = pure (a, qs'))
    (c : Cache) (l : List Entry) (phase : SourceTag) :
    (canonicalImpl impl (Sum.inr q)).run ⟨some (qs, memo), c, l, phase⟩ =
      pure (a, (⟨some (qs', memo), c, l, phase⟩ : CS)) := by
  simp [canonicalImpl, handler, source_ds_of_pure q qs qs' memo a raw,
    loggedRun_pure, emit, filterD2SVerifierMessagePlusUnitQueryLog]

/-- A raw verifier-message callback followed by a deterministic update is one logged
verifier-message query, even when the DS answer is a table hit. -/
theorem source_ds_of_g (q : (duplexSpongeOracle StmtIn U).Domain)
    (qs qs' : QS) (memo : PUnit) (key : Key)
    (a : (duplexSpongeOracle StmtIn U).Range q)
    (raw : (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q).run qs).run) = (do
        let _ ← liftM (OracleSpec.query (spec := d2sQueryOracles
          (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) (.inl key))
        pure (some (a, qs')))) :
    ((sourceImpl (oSpec := oSpec) (.inr q)).run (qs, memo)).run = (do
      let _ ← liftM (OracleSpec.query (spec := Wide) (.inr (.inl key)))
      pure (some (a, (qs', memo)))) := by
  rw [source_ds, raw]
  simp [stepInj]

/-- A cached verifier-message callback is executed and logged, with its answer in the tagged
log. -/
theorem canonical_ds_of_g_hit (impl : QueryImpl oSpec ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (qs qs' : QS) (memo : PUnit) (key : Key)
    (a : (duplexSpongeOracle StmtIn U).Range q)
    (raw : (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q).run qs).run) = (do
        let _ ← liftM (OracleSpec.query (spec := d2sQueryOracles
          (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) (.inl key))
        pure (some (a, qs'))))
    (c : Cache) (value : (GSpec).Range key) (hit : c key = some value)
    (l : List Entry) (phase : SourceTag) :
    (canonicalImpl impl (.inr q)).run ⟨some (qs, memo), c, l, phase⟩ =
      pure (a, (⟨some (qs', memo), c,
        l ++ [(phase, (⟨.inr key, value⟩ : Sigma (oSpec + GSpec)))], phase⟩ : CS)) := by
  simp only [canonicalImpl, handler, StateT.run_mk, source_ds_of_g q qs qs' memo key a raw,
    loggedRun_bind, loggedRun_query, loggedRun_pure,
    hybVerifierMessageCacheImpl_run_verifierMessageSlot_some impl key c value hit,
    pure_bind]
  simp [emit, filterD2SVerifierMessagePlusUnitQueryLog]

omit [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- The observer's bad event: an abort, or `E` on the DS trace. -/
def canonicalBad (s : CS) : Prop :=
  DuplexSpongeFS.KeyLemma.Hyb0Hyb1.badOfOptionTrace (fun memo => memo.1.trace) s.live

/-- An ambient query: one sample, one tagged log entry, caches unchanged. -/
theorem canonical_ambient (impl : QueryImpl oSpec ProbComp) (q : ι)
    (m : Memo) (c : Cache) (l : List Entry) (phase : SourceTag) :
    (canonicalImpl impl (Sum.inl q)).run ⟨some m, c, l, phase⟩ = (do
      let a ← impl q
      pure (a, (⟨some m, c,
        l ++ [(phase, (⟨Sum.inl q, a⟩ : Sigma (oSpec + GSpec)))], phase⟩ : CS))) := by
  simp only [canonicalImpl, handler, StateT.run_mk, source_ambient,
    loggedRun_bind, loggedRun_query, loggedRun_pure,
    hybVerifierMessageCacheImpl_run_sharedSlot, bind_assoc, pure_bind]
  apply bind_congr
  intro a
  simp [emit, filterD2SVerifierMessagePlusUnitQueryLog]

/-- The direct native query interpreter, with abort as `OptionT` failure. -/
def partialImpl (impl : QueryImpl oSpec ProbComp) :
    QueryImpl Source (StateT CS (OptionT ProbComp)) :=
  Partial.handler sourceImpl (hybVerifierMessageCacheImpl (U := U) impl) emit

lemma partial_run (impl : QueryImpl oSpec ProbComp) {A : Type}
    (P : OracleComp Source A) (m : Memo) (c : Cache) (l : List Entry) (phase : SourceTag) :
    ((simulateQ (partialImpl impl) P).run ⟨some m, c, l, phase⟩).run =
      (Partial.finish emit phase l) <$>
        loggedRun (hybVerifierMessageCacheImpl (U := U) impl) c (sourceRun P m) :=
  Partial.run_eq_native sourceImpl (hybVerifierMessageCacheImpl (U := U) impl)
    emit emit_nil emit_append P m c l phase

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Native
