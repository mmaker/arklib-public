/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ScanKeyLog
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.TraceAgreement

/-!
# A common source for the terminal replay

A native log determines one chronological computation of verifier-message keys and `BackTrack`
aborts; its memoized `LookAhead` interpretation is the `StdTrace` scan.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1
open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Hyb0Hyb1
noncomputable section
section GLog

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type} [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [codec : Codec pSpec U] [∀ i, Fintype (pSpec.Message i)] {δ : ℕ}
  {T_H T_P Salt : Type} [SaltCodec U δ Salt] [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-! ### 1. `hyb1TraceTranslationList` as a `filterMap` -/

omit [DecidableEq StmtIn] [SpongeSize U] in
/-- **`Hyb₁`'s line-4 map is `hyb1RemapEntry?`, filtered**, with each entry's tag preserved. -/
theorem hyb1TraceTranslationList_eq_filterMap
    (log : TaggedQueryLog (oSpec + gSpec (U := U) StmtIn pSpec δ)) :
    hyb1TraceTranslationList (Salt := Salt) log
      = log.filterMap fun e =>
          (hyb1RemapEntry? (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
            (δ := δ) (Salt := Salt) e.2).map fun m => (e.1, m) := by
  rw [hyb1TraceTranslationList, List.filterMap_map]
  refine List.filterMap_congr fun e _ => ?_
  obtain ⟨tg, q, r⟩ := e
  rcases q with q | ⟨roundIdx, stmt, salt, ems⟩
  · rfl
  · rcases hparse : hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U) roundIdx ems with
      _ | msgs <;>
      simp [gToELogEntry, hyb1RemapEntry?, hparse]

omit [DecidableEq StmtIn] [SpongeSize U] in
/-- The line-4 image of a single ambient entry is that entry. -/
@[simp] theorem hyb1TraceTranslationList_ambient (tag : SourceTag) (q : ι) (r : oSpec q) :
    hyb1TraceTranslationList (Salt := Salt) (δ := δ) (pSpec := pSpec) (StmtIn := StmtIn) (U := U)
        [(tag, (⟨.inl q, r⟩ : Sigma (oSpec + gSpec (U := U) StmtIn pSpec δ)))]
      = [(tag, (⟨.inl q, r⟩ : Sigma (oSpec +
        fsVerifierMessageOracle (StmtIn × Salt) pSpec)))] := rfl

omit [DecidableEq StmtIn] [SpongeSize U] in
/-- The line-4 image of the empty log is empty. -/
@[simp] theorem hyb1TraceTranslationList_nil :
    hyb1TraceTranslationList (Salt := Salt) (δ := δ) (pSpec := pSpec) (StmtIn := StmtIn)
      (oSpec := oSpec) (U := U) [] = [] := rfl

/-! ### 2. The `gSpec`-level scan -/

/-- The `gSpec` log entries one forward-`p` step of the `StdTrace` scan stands for: each newly
appended `tr_std` entry, read as the `gᵢ`-query for its `BackTrack` output answered by its `ρ̂ᵢ`,
under the tag of the forward-`p` log entry. -/
def stdTraceGNewEntries (tag : SourceTag)
    (st st' : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    TaggedQueryLog (oSpec + gSpec (U := U) StmtIn pSpec δ) :=
  (st'.trStd.drop st.trStd.length).map fun e =>
    (tag, ⟨.inr (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      e.query), e.response⟩)

omit [DecidableEq StmtIn] [SpongeSize U] in
/-- **The per-step bridge.**  `stdTraceNewFSEntries` is `Hyb₁`'s line-4 map of
`stdTraceGNewEntries`. -/
theorem hyb1TraceTranslationList_stdTraceGNewEntries (tag : SourceTag)
    (st st' : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    hyb1TraceTranslationList (Salt := Salt)
        (stdTraceGNewEntries (oSpec := oSpec) tag st st')
      = stdTraceNewFSEntries (oSpec := oSpec) (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec)
          (U := U) (Salt := Salt) tag st st' := by
  rw [hyb1TraceTranslationList_eq_filterMap, stdTraceGNewEntries, List.filterMap_map,
    stdTraceNewFSEntries_eq_hyb1Remap]
  rfl

end GLog
end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open OracleComp OracleSpec ProtocolSpec
open OracleComp.ProgramLogic.Relational
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Hyb0Hyb1
open DuplexSpongeFS.Backtrack DuplexSpongeFS.Lookahead
open DuplexSpongeFS.KeyLemma.Hyb0Hyb1

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.ReplaySource
noncomputable section
section UnitReplay

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [DecidableEq StmtIn]
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [∀ i, Fintype (pSpec.Message i)] [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local notation "Out" => BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "Std" => StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "Log" => TaggedQueryLog (oSpec + gSpec (U := U) StmtIn pSpec δ)
local notation "NativeLog" => TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)
local notation "keyOf" => backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

/-- A replay action is either a source BackTrack abort or a recognized key at its actual input. -/
def ActionSpec : OracleSpec (Unit ⊕ (CanonicalSpongeState U × Out))
  | .inl _ => PUnit
  | .inr p => Vector U (verifierMessageSize (pSpec := pSpec) p.2.roundIdx)

variable (trace : QueryLog (duplexSpongeOracle StmtIn U))
  (table : TraceNabla T_H T_P StmtIn U) (cover : table.IsSubsetOfQueryLog trace) (depth : ℕ)

/-- The event chooses its actual source action before consulting the replay memo. -/
def eventProgram (te : SourceTag × Sigma (oSpec + duplexSpongeOracle StmtIn U)) :
    OracleComp (ActionSpec (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) Log :=
  match te with
  | (tag, ⟨.inl q, r⟩) => pure [(tag, ⟨.inl q, r⟩)]
  | (tag, ⟨.inr (.inr (.inl input)), _⟩) =>
    match backTrackFwd (δ := δ) (pSpec := pSpec) trace table cover input depth with
    | .err => do
      let _ ← query (spec := ActionSpec (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))
        (.inl ())
      pure []
    | .noResult => pure []
    | .some out =>
      if stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out then do
        let rho ← query (spec := ActionSpec (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))
          (.inr (input, out))
        pure [(tag, ⟨.inr (keyOf out), rho⟩)]
      else pure []
  | _ => pure []

/-- Chronological replay source, with source abort actions at their positions in the log. -/
def program : NativeLog →
    OracleComp (ActionSpec (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) Log
  | [] => pure []
  | te :: rest => do
    let head ← eventProgram trace table cover depth te
    let tail ← program rest
    pure (head ++ tail)

/-- Memoized `LookAhead` interpretation of a replay action; both `LookAhead` failures are `OptionT`
failures. -/
def memoImpl : QueryImpl (ActionSpec (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))
    (StateT Std (UnitSampleM U)) := ⟨fun
  | .inl _ => failure
  | .inr (input, out) => StateT.mk fun st =>
    match lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U) st.trStdLA out with
    | some rho => pure (rho, st.appendEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out rho)
    | none => do
      let result ← (liftM (lookAhead (pSpec := pSpec) (U := U) table.p input out.roundIdx) :
        UnitSampleM U (ExperimentOutput (Vector U (verifierMessageSize out.roundIdx))))
      match result with
      | .err => failure
      | .noResult => failure
      | .some rho =>
        pure (rho, st.appendMemoAndEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out rho)⟩

/-- Every allowed action carries a concrete recognized occurrence in the native log. -/
def GoodRequest (log : NativeLog) :
    (ActionSpec (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)).Domain → Prop
  | .inl _ => False
  | .inr (input, out) => ∃ tag rr,
    (tag, ⟨.inr (.inr (.inl input)), rr⟩) ∈ log ∧
      backTrackFwd (δ := δ) (pSpec := pSpec) trace table cover input depth = .some out ∧
      stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true

variable {Salt : Type} [SaltCodec U δ Salt]

/-- The exact canonical salted trace event, including full accumulator and source abort. -/
theorem event_canonical (te : SourceTag × Sigma (oSpec + duplexSpongeOracle StmtIn U))
    (st : Std) :
    (fun r => (r.2, hyb1TraceTranslationList (Salt := Salt) r.1)) <$>
      (simulateQ (memoImpl (StmtIn := StmtIn) (δ := δ) table)
        (eventProgram trace table cover depth te)).run st =
      stdTraceStep (oSpec := oSpec) (Salt := Salt)
        trace table cover depth te st := by
  rcases te with ⟨tag, q, r⟩
  rcases q with qa | stmt | input | output
  · simp [eventProgram, stdTraceStep]
  · simp [eventProgram, stdTraceStep]
  · cases hb : backTrackFwd (δ := δ) (pSpec := pSpec) trace table cover input depth with
    | err => simp [eventProgram, hb, memoImpl, stdTraceStep, stdTraceHandlePQuery]
    | noResult =>
      simp [eventProgram, hb, stdTraceStep, stdTraceHandlePQuery,
        stdTraceNewFSEntries]
    | some out =>
      cases hi : stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out with
      | false =>
        simp [eventProgram, hb, hi, stdTraceStep, stdTraceHandlePQuery_notInImage,
          stdTraceNewFSEntries]
      | true =>
        cases hm : lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
            st.trStdLA out with
        | some rho =>
          simp only [eventProgram, hb, hi, ite_true, simulateQ_bind, simulateQ_HasQuery_query,
            simulateQ_pure, StateT.run_bind, memoImpl, StateT.run_mk, hm]
          simp [stdTraceStep, stdTraceHandlePQuery_memoHit _ _ _ _ _ _ hb hi hm,
            ← hyb1TraceTranslationList_stdTraceGNewEntries, stdTraceGNewEntries,
            StdTraceState.appendEntry]
        | none =>
          simp only [eventProgram, hb, hi, ite_true, simulateQ_bind, simulateQ_HasQuery_query,
            simulateQ_pure, StateT.run_bind, memoImpl, StateT.run_mk, hm, stdTraceStep]
          rw [stdTraceHandlePQuery_memoMiss _ _ _ _ _ _ hb hi hm]
          simp only [map_eq_bind_pure_comp, bind_assoc]
          refine bind_congr fun result => ?_
          cases result <;> simp [← hyb1TraceTranslationList_stdTraceGNewEntries,
            stdTraceGNewEntries, StdTraceState.appendMemoAndEntry]
  · simp [eventProgram, stdTraceStep]

/-- A single interpreter certificate realizes the full canonical salted scan. -/
theorem program_canonical (log : NativeLog) (st : Std) :
    (fun r => (r.2, hyb1TraceTranslationList (Salt := Salt) r.1)) <$>
      (simulateQ (memoImpl (StmtIn := StmtIn) (δ := δ) table)
        (program trace table cover depth log)).run st =
      stdTraceScan (oSpec := oSpec) (Salt := Salt)
        trace table cover depth log st := by
  induction log generalizing st with
  | nil => simp [program, stdTraceScan]
  | cons te rest ih =>
    rw [stdTraceScan, ← event_canonical trace table cover depth te st]
    simp only [program, simulateQ_bind, StateT.run_bind,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    refine bind_congr fun head => ?_
    rw [← ih]
    simp only [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc,
      Function.comp_apply, pure_bind, hyb1TraceTranslationList_append]

end UnitReplay

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local notation "Std" => StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "NativeLog" => TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)

variable (trace : QueryLog (duplexSpongeOracle StmtIn U))
  (table : TraceNabla T_H T_P StmtIn U) (cover : table.IsSubsetOfQueryLog trace) (depth : ℕ)
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt]
local instance canonicalReplaySampleableU : SampleableType U := (SampleableType.ofFintype _)

/-- Interpret the source's unit oracle inside a replay action, keeping its `OptionT` failure in
place. -/
def nativeMemoImpl : QueryImpl
    (ActionSpec (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))
    (StateT Std (OptionT ProbComp)) := ⟨fun q => StateT.mk fun st => OptionT.mk
  (simulateQ (d2sUnitSampleImpl (instSampleable := (SampleableType.ofFintype _)) (U := U))
    (((memoImpl (StmtIn := StmtIn) (δ := δ) table q).run st).run))⟩

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Interpreting the unit oracle commutes with this full stateful OptionT execution. -/
theorem native_memo_run {A : Type}
    (P : OracleComp (ActionSpec (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) A)
    (st : Std) :
    (((simulateQ (nativeMemoImpl (StmtIn := StmtIn) (δ := δ) table) P).run st).run) =
      simulateQ (d2sUnitSampleImpl (instSampleable := (SampleableType.ofFintype _)) (U := U))
        (((simulateQ (memoImpl (StmtIn := StmtIn) (δ := δ) table) P).run st).run) := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, OptionT.run_bind,
      Option.elimM, nativeMemoImpl, StateT.run_mk, OptionT.run_mk]
    refine bind_congr fun result => ?_
    cases result with
    | none => simp
    | some pair =>
      simp only [Option.elim_some]
      exact ih pair.1 pair.2

/-- Native source interpretation of the canonical trace transformer, including semantic abort. -/
theorem native_canonical (log : NativeLog) :
    DuplexSpongeFS.KeyLemma.runHybridTraceMap
        (instSampleable := (SampleableType.ofFintype _))
        (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)) log =
      (Option.map fun r => hyb1TraceTranslationList (Salt := Salt) r.1) <$>
        (((simulateQ (nativeMemoImpl (StmtIn := StmtIn) (δ := δ)
          (stdTraceDelta (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (U := U)
            (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) log.untagged)))
          (program
            (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) log.untagged)
            (stdTraceDelta (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (U := U)
              (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) log.untagged))
            (TraceNabla.ofQueryLogForwardOnly_isSubset _)
            ((dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) log.untagged).length + 1)
            log)).run (⟨[], []⟩ : Std)).run) := by
  rw [runHybridTraceMap_d2sTraceSalted, native_memo_run, ← simulateQ_map, ← OptionT.run_map]
  congr 1
  congr 1
  erw [← program_canonical]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.ReplaySource
