/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.Assembly
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.Preliminaries
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.BlockPool
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostHandler
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostInvariant

/-!
# The ghost experiment

`ghostLeftSharedFlagged` runs the malicious prover and then the honest verifier under `ghostImpl`
on one shared state, and returns the output with its bad-event flags.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleReduction
open scoped ENNReal

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.BadEventDS

noncomputable section

section SharedDefs

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local notation "GhostStateₛ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "DSNARGStringₛ" => DSFSTypedNARGString (pSpec := pSpec) (U := U) δ

local notation "Flagₛ" => DSTraceFlag StmtIn U

local notation "CanonicalFSOutₛ" => BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
  (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)

/-- The ghost experiment's final read: the output from the ghost's final log, with the
decision suppressed on a `D2SQuery` abort, the trace flag, and the empty second flag. -/
def ghostSharedRead (x : StmtIn) (π : DSNARGStringₛ) (sh : Option StmtOut × GhostStateₛ) :
    ProbComp (Option CanonicalFSOutₛ × Flagₛ × Flagₛ) :=
  ghostFinalOutput (Salt := Salt) x π (if sh.2.ds.isSome then sh.1 else none) sh.2 >>= fun out =>
    pure (out, sh.2.ds.map GhostDS.trace, some [])

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [VCVCompatible Salt] codec in
/-- With the empty second flag, the output is bad exactly when the trace flag is bad. -/
@[simp] theorem ghostOutputBad_mk_nil (o : Option CanonicalFSOutₛ) (f : Flagₛ) :
    ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) (o, f, (some [] : Flagₛ))
      ↔ flagBad (StmtIn := StmtIn) (U := U) f := by
  rw [ghostOutputBad, leftBad]
  exact ⟨fun h => h.resolve_right (not_E_nil (StmtIn := StmtIn) (U := U)), Or.inl⟩

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- A bad final ghost state gives a bad output. -/
theorem ghostSharedRead_bad (x : StmtIn) (π : DSNARGStringₛ)
    (sh : Option StmtOut × GhostStateₛ) (h : ghostBad sh.2) :
    ∀ z ∈ support (ghostSharedRead (Salt := Salt) (StmtOut := StmtOut) x π sh),
      ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) z := by
  intro z hz
  rw [ghostSharedRead, mem_support_bind_iff] at hz
  obtain ⟨out, -, hz⟩ := hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  rw [hz]
  exact Or.inl ((flagBad_map_trace_iff sh.2).2 h)

variable (oSpecImpl : QueryImpl oSpec ProbComp)
  (V : Verifier oSpec StmtIn StmtOut pSpec)
  (P : MaliciousProver oSpec pSpec StmtIn U δ)

/-- **The ghost experiment**: the malicious prover and then the honest verifier under one ghost
execution, followed by the final read. -/
def ghostLeftSharedFlagged : ProbComp (Option CanonicalFSOutₛ × Flagₛ × Flagₛ) := do
  let pr ← (simulateQ (ghostImpl (T_H := T_H) (T_P := T_P) (pSpec := pSpec) (δ := δ) oSpecImpl)
    P).run ghostInit
  match pr.2.ds with
  | none => pure (none, none, some [])
  | some _ => do
      let sh ← (simulateQ (ghostImpl (T_H := T_H) (T_P := T_P) (pSpec := pSpec) (δ := δ)
        oSpecImpl) (runForwardVerifierWide (oSpec := oSpec) (StmtOut := StmtOut) δ V
          pr.1.1 pr.1.2)).run (ghostFlip pr.2)
      ghostSharedRead (Salt := Salt) (T_H := T_H) (T_P := T_P) pr.1.1 pr.1.2 sh

end SharedDefs

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
