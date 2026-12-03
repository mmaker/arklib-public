/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Reachability
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.MeasureRelational
public import VCVio.EvalDist.Monad.Disagreement.Measure
public import VCVio.EvalDist.EvalDistEq

/-!
# Verifier-continuation tools for Claim 5.24

This module provides per-index freshness estimates and exact verifier continuation
decompositions. The public claim is assembled through the
global-bad reduction in `RateOnlyFinal`, not a verifier-only per-run premise.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

open scoped NNReal ENNReal

namespace DuplexSpongeFS.KeyLemma

/-! ## 1. Per-index freshness bounds

A fresh capacity segment is a uniform `Vector U c`; a fresh permutation state is a uniform
`Vector U (r+c)`.  `Bounds/GameReduction` §4 computes those hitting probabilities exactly; here we
weaken them to the *budget* form (`≤ N / |Σ|^m` for any `N` bounding the number of collision
targets) that the per-index accounting consumes, and record the list-valued form used when the
targets are read off a query log. -/

/-! ## 2. Per-index budgets and their aggregation

Index conventions are those of the proof of [CO25, Claim 5.24]: the combined experiment's trace is
indexed `1, …`; the prover phase occupies the first `a := tₕ + tₚ + tₚᵢ` indices, the verifier
phase the indices `a+1, …, a+1+L'` — one hash query followed by at most `L'`
permutation queries, and **no** inverse-permutation queries (`Bounds/GameReduction` §6). -/

/-! ## 3. Union bound over the verifier-phase indices

The verifier-phase bad event is the disjunction of the per-index events. These tail estimates
do not charge bad histories inherited from the prover; the complete hybrid comparison uses
the global walk-failure event instead. -/

/-! ## 4. The verifier-phase bad event `E_𝒱`

[CO25, Claim 5.24] charges only the *verifier-phase* trace indices `j = a+1, …, a+1+L'`: the
prover-phase indices are already charged by Claim 5.21's `Pr{E}`.  Accordingly the event the
round induction conditions on is Definition 5.7's `E` *localized* to the verifier segment. -/

/-! ## 6. Exact verifier-continuation decompositions -/

section Assembly

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-! #### Abort dispatch (halt-on-abort)

Both games HALT on prover abort (`getM`), so at a prover-phase outcome with
`p.1.1 = none` both verifier continuations are literally `pure none` and contribute zero
TV distance.  The per-run obligation therefore only bites at non-aborted outcomes, where the
tails collapse to the de-optioned `KeyLemma.hybridGameTail` / `KeyLemma.basicFSGameTail`. -/

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U] in
/-- Non-aborted prover outcome: the `Hyb_3`-side tail is the de-optioned verifier half. -/
lemma hybridGameTailO_some
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    {M : Type} [Inhabited M]
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (y : ((StmtIn × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) ×
        ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P) × M)
    (log : QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)) :
    hybridGameTailO (T_H := T_H) (T_P := T_P) gImpl V (some y, log)
      = hybridGameTail (T_H := T_H) (T_P := T_P) gImpl V y.1.1.1 y.1.1.2
          y.1.2 y.2 log := by apply OptionT.ext_iff.mpr; solve_by_elim

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U]
  [SpongeSize U] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec
  [DecidableEq StmtIn] [DecidableEq U]  [VCVCompatible Salt] in
/-- Non-aborted prover outcome: the `Hyb_4`-side tail is the de-optioned verifier half. -/
lemma basicFSGameTailO_some
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (sp : StmtIn × FSSaltedNARGString pSpec Salt)
    (log : QueryLog (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) :
    basicFSGameTailO (U := U) V (some sp, log) = basicFSGameTail (U := U) V sp log :=
  by apply OptionT.ext_iff.mpr; solve_by_elim

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- Aborted prover outcome: the `Hyb_3`-side verifier continuation halts outright. -/
lemma hyb3VerifierCont_none
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    {M : Type} [Inhabited M]
    {σ : Type}
    (impl : QueryImpl
      (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT σ ProbComp))
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) verifierMessageSpec)
    (log : QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec))
    (s : σ) :
    hyb3VerifierCont (T_H := T_H) (T_P := T_P) impl gImpl V traceMap (none, log) s
      = pure none := rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U]
  [SpongeSize U] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec
  [DecidableEq StmtIn] [DecidableEq U]  [VCVCompatible Salt] in
/-- Aborted prover outcome: the `Hyb_4`-side verifier continuation halts outright. -/
lemma hyb4VerifierCont_none
    {σ : Type}
    (impl : QueryImpl (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StateT σ ProbComp))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (log : QueryLog (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec)))
    (s : σ) :
    hyb4VerifierCont (U := U) impl V (none, log) s = pure none := rfl

/-! #### Run-level decomposition: strip the game plumbing off the two continuations

At a non-aborted prover outcome, each verifier continuation is the **bare logged verifier
run** at the carrier followed by a *pure* post-map (assemble the tagged log, retain the
decision, and binarize the salt).  The coupling obligation therefore lives
entirely at the level of the two runs. -/

/-- The bare logged `Hyb_3` verifier run at a fixed carrier state: `𝒱^{h,p}` compiled through
`D2SQuery^{gImpl}` (with both prover states threaded), logged, and simulated at `s`. -/
noncomputable def hyb3VerifierRun
    {M : Type} [Inhabited M]
    {σ : Type}
    (impl : QueryImpl (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StateT σ ProbComp))
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec) M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (stmtIn : StmtIn) (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (d2sState₁ : ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P)
    (memo₁ : M)
    (s : σ) :
    ProbComp ((Option ((Option StmtOut ×
          ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P) × M) ×
        QueryLog (oSpec +
          D2SVerifierMessagePlusUnitOracle (U := U)
            (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) ×
      σ) :=
  (simulateQ impl
    ((simulateQ loggingOracle
      ((d2fRawFrom (T_H := T_H) (T_P := T_P) gImpl
        (runForwardVerifierWide δ V stmtIn nargString) d2sState₁ memo₁).run)).run)).run s

/-- The bare logged `Hyb_4` verifier run at a fixed carrier state: `𝒱_std^f` (i.e.
`fsSaltedVerify`, relabeled to the wide spec), logged, and simulated at `s`. -/
noncomputable def hyb4VerifierRun
    {σ : Type}
    (impl : QueryImpl (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StateT σ ProbComp))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (sp : StmtIn × FSSaltedNARGString pSpec Salt)
    (s : σ) :
    ProbComp ((Option StmtOut ×
        QueryLog (oSpec +
          D2SVerifierMessagePlusUnitOracle (U := U)
            (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) ×
      σ) :=
  (simulateQ impl
    ((simulateQ loggingOracle (basicFSVerifierComp (U := U) V sp)).run)).run s

/-- Pure post-map from a `Hyb_3` verifier-run outcome to the game output: retain the
decision (verifier-side compilation failure counts as reject), assemble the filtered tagged
log, and binarize the salt (`hyb3OutputRepackage`). -/
def hyb3RunPost
    {M : Type}
    (stmtIn : StmtIn) (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (log : QueryLog (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec)))
    (q : Option ((Option StmtOut ×
          ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P) × M) ×
        QueryLog (oSpec +
          D2SVerifierMessagePlusUnitOracle (U := U)
            (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) :
    Option (BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)) :=
  some (hyb3OutputRepackage (δ := δ) (Salt := Salt) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
    ⟨stmtIn, (match q.1 with | some t => t.1.1 | none => none), nargString,
      (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log).map
        (fun e => (SourceTag.prover, e)) ++
      (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) q.2).map
        (fun e => (SourceTag.verifier, e))⟩)

/-- Pure post-map from a `Hyb_4` verifier-run outcome to the game output. -/
def hyb4RunPost
    (sp : StmtIn × FSSaltedNARGString pSpec Salt)
    (log : QueryLog (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec)))
    (q : Option StmtOut ×
        QueryLog (oSpec +
          D2SVerifierMessagePlusUnitOracle (U := U)
            (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) :
    Option (BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)) :=
  some ⟨sp.1, q.1, sp.2,
    (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log).map
      (fun e => (SourceTag.prover, e)) ++
    (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) q.2).map
      (fun e => (SourceTag.verifier, e))⟩

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- **`Hyb_3` continuation = bare run + pure post-map** (non-aborted prover outcome). -/
lemma hyb3VerifierCont_some_eq
    {M : Type} [Inhabited M]
    {σ : Type}
    (impl : QueryImpl (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StateT σ ProbComp))
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec) M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (y : ((StmtIn × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) ×
        ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P) × M)
    (log : QueryLog (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec)))
    (s : σ) :
    hyb3VerifierCont (T_H := T_H) (T_P := T_P) impl gImpl V
        (hyb3TraceTranslation (Salt := Salt) (oSpec := oSpec)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) (some y, log) s
      = (fun q => hyb3RunPost (δ := δ) (Salt := Salt) y.1.1.1 y.1.1.2 log q.1) <$>
          hyb3VerifierRun (T_H := T_H) (T_P := T_P)
            impl gImpl V y.1.1.1 y.1.1.2 y.1.2 y.2 s := by
  rw [hyb3VerifierCont, hybridGameTailO_some]
  rw [show (hybridGameTail (T_H := T_H) (T_P := T_P) gImpl V y.1.1.1 y.1.1.2
        y.1.2 y.2 log :
        AbortComp _ _)
      = (liftM ((simulateQ loggingOracle
            ((d2fRawFrom (T_H := T_H) (T_P := T_P) gImpl
              (runForwardVerifierWide δ V y.1.1.1 y.1.1.2) y.1.2 y.2).run)).run) :
          AbortComp _ _) >>= (fun x =>
            match x with
            | ⟨verifierTriple?, verifyQueryLogRaw⟩ =>
              pure ⟨y.1.1.1, (match verifierTriple? with
                  | some ⟨⟨stmtOut?, _⟩, _⟩ => stmtOut?
                  | none => none), y.1.1.2,
                (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log).map
                  (fun e => (SourceTag.prover, e)) ++
                (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U)
                  verifyQueryLogRaw).map (fun e => (SourceTag.verifier, e))⟩)
    from rfl]
  rw [ProgramLogic.Relational.optionT_run_liftM_bind, simulateQ_bind, StateT.run'_eq,
    StateT.run_bind, map_bind, bind_assoc]
  rw [hyb3VerifierRun, map_eq_bind_pure_comp]
  refine bind_congr fun p => ?_
  rcases p with ⟨⟨vt?, vlog⟩, s'⟩
  rcases vt? with _ | t
  · simp only [OptionT.run_pure, simulateQ_pure, StateT.run_pure, map_pure, pure_bind,
      hybPostProcess_hyb3TraceTranslation, Option.map_some, Function.comp_apply, hyb3RunPost]
  · rcases t with ⟨⟨so?, qs⟩, memo⟩
    rcases so? with _ | so
    · simp only [OptionT.run_pure, simulateQ_pure, StateT.run_pure, map_pure, pure_bind,
        hybPostProcess_hyb3TraceTranslation, Option.map_some, Function.comp_apply, hyb3RunPost]
    · simp only [OptionT.run_pure, simulateQ_pure, StateT.run_pure, map_pure, pure_bind,
        hybPostProcess_hyb3TraceTranslation, Option.map_some, Function.comp_apply, hyb3RunPost]

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U]
  [SpongeSize U] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec
  [DecidableEq StmtIn] [DecidableEq U]  [VCVCompatible Salt] in
/-- **`Hyb_4` continuation = bare run + pure post-map** (non-aborted prover outcome). -/
lemma hyb4VerifierCont_some_eq
    {σ : Type}
    (impl : QueryImpl (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StateT σ ProbComp))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (sp : StmtIn × FSSaltedNARGString pSpec Salt)
    (log : QueryLog (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec)))
    (s : σ) :
    hyb4VerifierCont (U := U) impl V (some sp, log) s
      = (fun q => hyb4RunPost sp log q.1) <$> hyb4VerifierRun impl V sp s := by
  rw [hyb4VerifierCont, basicFSGameTailO_some]
  rw [show (basicFSGameTail (U := U) V sp log : AbortComp _ _)
      = (liftM ((simulateQ loggingOracle (basicFSVerifierComp (U := U) V sp)).run) :
          AbortComp _ _) >>= (fun x =>
            match x with
            | ⟨stmtOut, verifyQueryLogRaw⟩ =>
              pure ⟨sp.1, stmtOut, sp.2,
                (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log).map
                  (fun e => (SourceTag.prover, e)) ++
                (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U)
                  verifyQueryLogRaw).map (fun e => (SourceTag.verifier, e))⟩)
    from rfl]
  rw [ProgramLogic.Relational.optionT_run_liftM_bind, simulateQ_bind, StateT.run'_eq,
    StateT.run_bind, map_bind]
  rw [hyb4VerifierRun, map_eq_bind_pure_comp]
  refine bind_congr fun p => ?_
  rcases p with ⟨⟨so?, vlog⟩, s'⟩
  rcases so? with _ | so
  · simp only [OptionT.run_pure, simulateQ_pure, StateT.run_pure, map_pure,
      Function.comp_apply, hyb4RunPost]
  · simp only [OptionT.run_pure, simulateQ_pure, StateT.run_pure, map_pure,
      Function.comp_apply, hyb4RunPost]

end Assembly

end DuplexSpongeFS.KeyLemma
