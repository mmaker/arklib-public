/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.Assembly

/-!
# Final outputs as maps of the logs

The final outputs of the ghost and real experiments are pure maps of their final logs.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleReduction
open OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.BadEventDS

noncomputable section

section TraceLeg

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "RealStateₗ" => RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)

/-- The FS-side trace both final outputs produce. -/
local notation "FSTraceₗ" =>
  TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)

variable (oSpecImpl : QueryImpl oSpec ProbComp)
  (V : Verifier oSpec StmtIn StmtOut pSpec)
  (P : MaliciousProver oSpec pSpec StmtIn U δ)

/-! ## Normal forms: both sides are a pure packaging of a trace run -/

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- **The ghost's final output is a pure map of `ghostCompleteLog`**, since `Hyb₁`'s line-4 trace
map is the total list function `hyb1TraceTranslationList`. -/
theorem ghostFinalOutput_eq_map (x : StmtIn)
    (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) (stmtOut? : Option StmtOut)
    (s : GhostStateₗ) :
    ghostFinalOutput (Salt := Salt) x nargString stmtOut? s
      = (fun log => some (x, stmtOut?,
          (SaltCodec.encode (Salt := Salt) nargString.1, nargString.2),
          hyb1TraceTranslationList (Salt := Salt) log)) <$> ghostCompleteLog s := by
  rw [ghostFinalOutput, map_eq_bind_pure_comp]
  refine bind_congr fun log => ?_
  rw [runHybridTraceMap_hyb1TraceTranslation (instSampleable := (SampleableType.ofFintype _))]
  rfl

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- **The real final output is a pure map of the `d2sTraceSalted` run.** -/
theorem realFinalOutput_eq_map (x : StmtIn)
    (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) (stmtOut? : Option StmtOut)
    (s : RealStateₗ) :
    realFinalOutput (Salt := Salt) (T_H := T_H) (T_P := T_P) (StmtOut := StmtOut) x nargString
        stmtOut? s
      = (fun tr? => some (x, stmtOut?,
          (SaltCodec.encode (Salt := Salt) nargString.1, nargString.2), tr?.getD []))
        <$> runHybridTraceMap (instSampleable := (SampleableType.ofFintype _))
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (Salt := Salt)
          (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
            (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
          s.log := by
  rw [realFinalOutput, map_eq_bind_pure_comp]
  rfl

/-- **The real trace run**: `Hyb₀`'s line-4 map [CO25, §5.8] on the real handler's tagged log,
with an abort read as the empty trace. -/
def realTraceRun (s : RealStateₗ) : ProbComp (FSTraceₗ) :=
  (fun tr? => tr?.getD []) <$>
    runHybridTraceMap (instSampleable := (SampleableType.ofFintype _))
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (Salt := Salt)
      (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
        (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      s.log

omit [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- `realFinalOutput` **is** the packaging of `realTraceRun`. -/
theorem realFinalOutput_eq_map_realTraceRun (x : StmtIn)
    (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) (stmtOut? : Option StmtOut)
    (s : RealStateₗ) :
    realFinalOutput (Salt := Salt) (T_H := T_H) (T_P := T_P) (StmtOut := StmtOut) x nargString
        stmtOut? s
      = (fun t => some (x, stmtOut?,
          (SaltCodec.encode (Salt := Salt) nargString.1, nargString.2), t))
        <$> realTraceRun (Salt := Salt) (T_H := T_H) (T_P := T_P) (δ := δ) s := by
  rw [realFinalOutput_eq_map, realTraceRun, Functor.map_map]

end TraceLeg

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
