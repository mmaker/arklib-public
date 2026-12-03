/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.Preliminaries
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostDrawComm
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.StepAgreement

/-!
# The real experiment and `Hyb₀`

`realRight` runs the malicious prover and the honest verifier under the logged lazy real oracle
and applies the trace map; its law is `Hyb₀`. The ghost's bad predicate starts false and is
monotone along a run.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleReduction
open OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage

noncomputable section

/-! ## The real experiment and its `Hyb₀` marginal -/

section RightSide

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

variable (oSpecImpl : QueryImpl oSpec ProbComp)

omit [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt] [SaltCodec U δ Salt]
  [LawfulTraceNablaImpl T_H T_P StmtIn U] in
/-- **The log fuses into the handler's state.** Running `realImplLogged` from `s` is the
`lazyRealImpl` run of the `loggingOracle`-instrumented computation, with the emitted log tagged by
`s.phase` and appended to `s.log`. -/
theorem simulateQ_realImplLogged_run {α : Type}
    (oa : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (s : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :
    (simulateQ (realImplLogged oSpecImpl) oa).run s
      = (fun p => (p.1.1,
            ({ lazy := p.2, log := s.log ++ p.1.2.map (fun e => (s.phase, e)),
               phase := s.phase } :
              RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U))))
          <$> (simulateQ (Execution.lazyRealImpl oSpecImpl)
                ((simulateQ loggingOracle oa).run)).run s.lazy := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
      rw [run_simulateQ_loggingOracle_query_bind]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, simulateQ_map, StateT.run_map]
      rw [realImplLogged_run, bind_assoc, map_bind]
      refine bind_congr fun p => ?_
      rw [pure_bind, ih, Functor.map_map]
      congr 1
      funext q
      simp [List.append_assoc]

variable (V : Verifier oSpec StmtIn StmtOut pSpec)
  (P : MaliciousProver oSpec pSpec StmtIn U δ)

/-- The real experiment's final output: apply the trace map `d2sTraceSalted` to the tagged log
and assemble `Hyb₀`'s output tuple. -/
def realFinalOutput (x : StmtIn) (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (stmtOut? : Option StmtOut)
    (s : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :
    ProbComp (Option (BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := do
  let tr? ← runHybridTraceMap (instSampleable := (SampleableType.ofFintype _))
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (Salt := Salt)
    (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    s.log
  pure (some (x, stmtOut?, (SaltCodec.encode (Salt := Salt) nargString.1, nargString.2),
    tr?.getD []))

/-- **The real experiment**: the malicious prover and then the honest verifier under the
logged lazy real oracle, followed by the final output map. -/
def realRight :
    ProbComp (Option (BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := do
  let pr ← (simulateQ (realImplLogged oSpecImpl) P).run realInit
  let vr ← (simulateQ (realImplLogged oSpecImpl)
    (runForwardVerifierWide (oSpec := oSpec) (StmtOut := StmtOut) δ V pr.1.1 pr.1.2)).run
      (realFlip pr.2)
  realFinalOutput (Salt := Salt) (T_H := T_H) (T_P := T_P) pr.1.1 pr.1.2 vr.1 vr.2

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- The real experiment is the DSFS game at the lazy real handler. -/
theorem realRight_eq_mappedDSFSGameDist :
    realRight (Salt := Salt) (T_H := T_H) (T_P := T_P) oSpecImpl V P
      = mappedDSFSGameDist (instSampleable := (SampleableType.ofFintype _))
          (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
          (Salt := Salt) (δ := δ)
          (init := pure (Execution.emptyLazyRealState (StmtIn := StmtIn) (U := U)))
          (impl := Execution.lazyRealImpl oSpecImpl) V P
          (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
            (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) := by
  rw [mappedDSFSGameDist_eq_bind, dsfsGameDist_eq_bind, pure_bind,
    dsfsGame_run_eq, realRight, simulateQ_realImplLogged_run]
  simp only [StateT.run'_eq, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply]
  refine bind_congr fun pr => ?_
  rw [simulateQ_realImplLogged_run]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  refine bind_congr fun vr => ?_
  rw [dsfsPostProcess_some, realFinalOutput]
  simp only [map_eq_bind_pure_comp]
  simp [realInit, realFlip, Function.comp_def]

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- **The real experiment has the law of `Hyb₀`.** -/
theorem evalDist_realRight_eq_hyb0 :
    (letI : MeasurableSpace (Option (BasicFiatShamirGameOutput (oSpec := oSpec)
      (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := ⊤
    𝒟[realRight (Salt := Salt) (T_H := T_H) (T_P := T_P) oSpecImpl V P]
      = 𝒟[hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
          (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V P
          (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
            (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))]) := by
  rw [realRight_eq_mappedDSFSGameDist]
  exact (LazyReal.evalDist_hyb0_eq_lazyReal (StmtOut := StmtOut) oSpecImpl V P _).symm

end RightSide

/-! ## The ghost's bad predicate -/

section LeftSide

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- The flag of a ghost state is bad exactly when the ghost is bad. -/
theorem flagBad_map_trace_iff (s : GhostStateₗ) :
    flagBad (StmtIn := StmtIn) (U := U) (s.ds.map GhostDS.trace) ↔ ghostBad s := by
  rcases hds : s.ds with _ | st <;> simp [flagBad, ghostBad, hds]

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- The initial ghost state is not bad. -/
theorem not_ghostBad_ghostInit :
    ¬ ghostBad (ghostInit (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) := by
  intro h
  exact not_E_nil (StmtIn := StmtIn) (U := U) h

variable (oSpecImpl : QueryImpl oSpec ProbComp)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **Badness is monotone along a whole ghost run.** -/
theorem ghostBad_run_mono {α : Type}
    (oa : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) (s : GhostStateₗ)
    (hs : ghostBad s) :
    ∀ z ∈ support ((simulateQ (ghostImpl (T_H := T_H) (T_P := T_P) (pSpec := pSpec) (δ := δ)
      oSpecImpl) oa).run s), ghostBad z.2 :=
  simulateQ_run_preserves_inv_of_query
    (ghostImpl (T_H := T_H) (T_P := T_P) (pSpec := pSpec) (δ := δ) oSpecImpl) ghostBad
    (fun t s₀ hb => ghostBad_mono oSpecImpl s₀ t hb) oa s hs

end LeftSide

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
