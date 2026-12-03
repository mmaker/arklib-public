/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.ProverTransform.RateOnly
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.StatefulBadStep
public import VCVio.EvalDist.ProbabilityBounds

/-!
# Raw execution and the rate-only first-bad bound

The raw runner continues after a bad successor and retains its trace on an ordinary abort.
The common raw-run induction handles both stateless and stateful oracle implementations.
Its direct first-bad estimate does not assume losslessness after a bad prefix.

The same runner handles arbitrary ambient oracles and the complete prover/verifier computation
used by the hybrid comparisons.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal

namespace DuplexSpongeFS.ProverTransform

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack

variable {ι : Type*} {oSpec : OracleSpec ι}
  {StmtIn : Type} {n : Nat} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [VCVCompatible StmtIn]
  [codec : Codec pSpec U] {δ : Nat}
  [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [DecidableEq StmtIn] [DecidableEq U] [SampleableType U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, DecidableEq (pSpec.Message i)]

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "RawSpec" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "ObserverState" => D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

variable {ι : Type} {oSpec : OracleSpec ι}

omit [(i : pSpec.MessageIdx) → DecidableEq (pSpec.Message i)] [VCVCompatible StmtIn] in
/-- The stateless backend specialization of the common first-bad theorem retains the exact
terminal state and requires only the original uniform unit-slot premise. -/
lemma probEvent_statefulRawRun_unit_terminalBad_le
    (oSpecImpl : QueryImpl oSpec ProbComp) (impl : QueryImpl RawSpec ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    {p : (oSpec + duplexSpongeOracle StmtIn U).Domain → Prop} [DecidablePred p]
    (hp : ∀ q, p (Sum.inr q)) (fuel : ℕ) {α : Type}
    (residual : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (observer : ObserverState)
    (j : ℕ) (hBaseLength : (getBaseTrace observer.normal.state.trace).length ≤ j)
    (hBound : IsQueryBoundP residual p fuel) :
    Pr{let result ← statefulRawRun (T_H := T_H) (T_P := T_P) oSpecImpl
        (impl.liftTarget (StateT Unit ProbComp)) residual observer.normal.state ()}[
      BadEventDS.E result.2.1.trace] ≤
      ((fuel * (2 * j + fuel) : ℕ) : ℝ≥0∞) / BadEventDS.capacitySpaceSize (U := U) := by
  exact probEvent_statefulRawRun_terminalBad_le (instSampleable := inferInstance) oSpecImpl
    (impl.liftTarget (StateT Unit ProbComp)) impl
    (fun t _ st => by
      change (impl t >>= fun a => pure (a, st)) = _
      simp only [map_eq_bind_pure_comp, Function.comp_def])
    (fun st => by
      change (impl (Sum.inr (Sum.inl ())) >>= fun u => pure (u, st)) = _
      rw [hunit, map_eq_bind_pure_comp]
      rfl)
    residual hp fuel observer () j hBaseLength hBound

/-- Run the salted malicious prover and, on success, the forward DSFS verifier.
The hybrid collision analysis interprets this combined computation with the raw runner. -/
def saltedTraceResidual
    {StmtOut : Type}
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U) (Option StmtOut) := do
  let ⟨stmtIn, nargString⟩ ← maliciousProver
  runForwardVerifierWide (oSpec := oSpec) δ V stmtIn nargString

end DuplexSpongeFS.ProverTransform
