/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.TraceReadback

/-!
# The replay's `BackTrack` never errs

For a live, non-bad ghost related to the real state, the `StdTrace` replay's `BackTrack` returns
no `err` at any forward query of the real log.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Hyb0Hyb1 DuplexSpongeFS.BadEventDS
open DuplexSpongeFS.Backtrack

noncomputable section

section Err

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "RealStateₗ" => RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)

local notation "RealLogₗ" => TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)

variable (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
  (dsTrΔ : TraceNabla T_H T_P StmtIn U) (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
  (depthBound : ℕ)

/-- **`BackTrack` never errs** at any forward query of the log, against the given trace, `tr_∇`
and depth bound: `StdTrace`'s abort site (`stdTraceHandlePQuery`) is not reached. -/
def NoBackTrackErr (log : RealLogₗ) : Prop :=
  ∀ (tag : SourceTag) (sIn : CanonicalSpongeState U)
      (rr : duplexSpongeOracle StmtIn U (.inr (.inl sIn))),
    (tag, ⟨.inr (.inr (.inl sIn)), rr⟩) ∈ log →
    backTrackFwd (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
      dsTrace dsTrΔ h_trΔ sIn depthBound ≠ .err

variable {dsTrace dsTrΔ h_trΔ depthBound}

/-! ## 1. From `¬ E` alone -/

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- **No `BackTrack` abort under `¬ E`**: the forward-first `BackTrack` never errs, whatever the
log, the `tr_∇` in use and the depth bound. -/
theorem noBackTrackErr_of_not_E
    {dsTrace : QueryLog (duplexSpongeOracle StmtIn U)}
    {dsTrΔ : TraceNabla T_H T_P StmtIn U}
    (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace) (depthBound : ℕ)
    (log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U))
    (hE : ¬ E dsTrace) :
    NoBackTrackErr (oSpec := oSpec) (δ := δ) (pSpec := pSpec) (StmtIn := StmtIn) (U := U)
      dsTrace dsTrΔ h_trΔ depthBound log :=
  fun _ sIn _ _ => backTrackFwd_ne_err_of_not_E hE h_trΔ sIn depthBound

/-! ## 2. At the coupling's parameters -/

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **`GhostRel` plus `¬ ghostBad` gives `¬ E` of the real log's duplex-sponge part**, which is the
ghost oracle wrapper's trace. -/
theorem not_E_dsTraceOfLog_of_ghostRel {s : GhostStateₗ} {s' : RealStateₗ}
    (hR : GhostRel s s') (hbad : ¬ ghostBad s) :
    ¬ E (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
      (TaggedQueryLog.untagged s'.log)) := by
  obtain ⟨st, hds, hlive⟩ := hR
  rw [← hlive.traceEq]
  exact fun hE => hbad ((ghostBad_some_iff st s hds).2 hE)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **`BackTrack` never errs on the real log of a related non-bad pair**: `NoBackTrackErr` at the
`StdTrace` globals of that log. -/
theorem noBackTrackErr_holds :
    ∀ (s : GhostStateₗ) (s' : RealStateₗ), GhostRel s s' → ¬ ghostBad s →
      NoBackTrackErr (oSpec := oSpec) (δ := δ) (pSpec := pSpec) (StmtIn := StmtIn) (U := U)
        (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
          (TaggedQueryLog.untagged s'.log))
        (stdTraceDelta (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (U := U)
          (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
            (TaggedQueryLog.untagged s'.log)))
        (TraceNabla.ofQueryLogForwardOnly_isSubset _)
        ((dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
          (TaggedQueryLog.untagged s'.log)).length + 1)
        s'.log :=
  fun _ _ hR hbad => noBackTrackErr_of_not_E _ _ _ (not_E_dsTraceOfLog_of_ghostRel hR hbad)

end Err

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
