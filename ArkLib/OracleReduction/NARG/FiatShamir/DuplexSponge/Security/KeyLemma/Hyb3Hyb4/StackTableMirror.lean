/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.Preliminaries
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyStackBase

/-! # Table mirrors through the stateful codec bridge -/

@[expose] public section

/-! # Exact mirrors for the raw and stateful bridge executions

Every supported successful raw query preserves the table/trace mirror on good and bad traces.
This handler-independent law applies before installing the stateful codec bridge.
-/

open OracleComp OracleSpec ProtocolSpec OracleReduction

namespace DuplexSpongeFS.KeyLemma

open DuplexSpongeFS.Backtrack DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [codec : Codec pSpec U]
  {δ : Nat}
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {κ : Type} {verifierMessageSpec : OracleSpec κ} {M : Type}

local notation "QState" => ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "D2SOracles" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
  (δ := δ)

section StepTrace

omit [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible U] in
/-- Raw successful D2S steps preserve exact table coverage, on bad as well as good traces. -/
theorem d2sQueryStep_mirrors (dq : (duplexSpongeOracle StmtIn U).Domain)
    (qs : QState) (hMirror : qs.trΔ.MirrorsQueryLog qs.trace) :
    ∀ z ∈ support (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U) dq).run qs).run),
      ∀ a st', z = some (a, st') →
        st'.trΔ.MirrorsQueryLog st'.trace := by
  rcases dq with stmt | sIn | sOut
  all_goals
    simp only [d2sQueryStep, d2sHandleHashQuery, d2sHandleInversePermQuery,
      d2sHandleForwardPermQuery, d2sHandleBacktrackNoResult, d2sHandleBacktrackSome,
      d2sHandleBacktrackAfterG, StateT.run_bind, StateT.run_get, pure_bind]
    repeat' first
      | solve | simp [OptionT.run_bind, Option.elimM]
      | split
    all_goals aesop (add simp [OptionT.run_bind, Option.elimM], unsafe apply [
      TraceNabla.MirrorsQueryLog_append_hash_existing,
      TraceNabla.MirrorsQueryLog_append_hash_insert,
      TraceNabla.MirrorsQueryLog_append_perm_existing,
      TraceNabla.MirrorsQueryLog_append_perm_insert,
      TraceNabla.MirrorsQueryLog_append_perm_inv_existing,
      TraceNabla.MirrorsQueryLog_append_perm_inv_insert,
      TraceTableOps.mem_entries_of_inlu_eq_some, TraceTableOps.mem_entries_of_outlu_eq_some])

end StepTrace

end DuplexSpongeFS.KeyLemma

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn U Salt : Type} {δ : ℕ}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [∀ i, VCVCompatible (pSpec.Message i)] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

noncomputable local instance stackMirrorSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] [SpongeSize U] [pSpec.Codec U]
  [VCVCompatible StmtIn] [VCVCompatible Salt]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- Logging and the actual stateful verifier message handler introduce no new return values.
This support containment does not assert equality of probabilities. -/
theorem rateOnlyBridgeStack_result_support
    {ι : Type} {oSpec : OracleSpec ι} {α : Type}
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (oa : OracleComp (D2SVerifierMessagePlusUnitOracle (U := U)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec)) α)
    (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :
    ∀ z ∈ support (rateOnlyBridgeStack (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec)
      (hybVerifierMessageImpl (oSpec := oSpec) (U := U) oSpecImpl) oa kc),
      z.1.1 ∈ support oa :=
  mem_support_of_mem_support_rateOnlyBridgeStack _ _ _ _

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A successful memo-bridge result was already possible in the raw D2S query computation.
This is support containment, not distributional equality or a uniformity assertion. -/
theorem d2sMemoBridge_success_raw_support
    (dq : (duplexSpongeOracle StmtIn U).Domain) (qs : QState)
    (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (z)
    (hz : z ∈ support ((((d2sQueryImpl (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      (gImpl := d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      (auxImpl := d2fAuxImpl (δ := δ) (Salt := Salt)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) dq).run qs).run memo).run))
    (answer : (duplexSpongeOracle StmtIn U).Range dq)
    (qs' : QState) (memo' : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (he : z = some ((answer, qs'), memo')) :
    some (answer, qs') ∈ support (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) dq).run qs).run) := by
  subst z
  have hz' := (OptionT.mem_support_iff _ _).mpr hz
  rw [d2sQueryImpl_bridge_run, StateT.run_bind] at hz'
  obtain ⟨⟨raw, m⟩, ho, hz'⟩ := (mem_support_bind_iff _ _ _).mp hz'
  cases raw with
  | none => simp [StateT.run_failure] at hz'
  | some pair =>
    have hraw : some pair ∈ support (((d2sQueryStep dq).run qs).run) := by
      exact mem_support_of_mem_support_simulateQ_run
        (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U) +
        d2fAuxImpl (δ := δ) (Salt := Salt)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) _ memo ho
    simp only [StateT.run_pure, mem_support_pure_iff] at hz'
    cases hz'
    exact hraw

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A successful logged hybrid step is supported by the executable raw D2S query. -/
theorem hyb3StackStep_duplex_raw_support
    {ι : Type} {oSpec : OracleSpec ι}
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (dq : (duplexSpongeOracle StmtIn U).Domain) (qs : QState)
    (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :
    ∀ z ∈ support (hyb3StackStep (T_H := T_H) (T_P := T_P)
      (hybVerifierMessageImpl (oSpec := oSpec) (U := U) oSpecImpl)
      (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      (Sum.inr dq) qs memo kc),
      ∀ answer qs' memo', z.1.1 = some ((answer, qs'), memo') →
        some (answer, qs') ∈ support (((d2sQueryStep (δ := δ) (T_H := T_H)
          (T_P := T_P) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) dq).run qs).run) := by
  intro z hz answer qs' memo' he
  rw [rateOnlyHyb3StackStep_inr] at hz
  exact d2sMemoBridge_success_raw_support dq qs memo z.1.1
    (rateOnlyBridgeStack_result_support oSpecImpl _ kc z hz) answer qs' memo' he

end DuplexSpongeFS.KeyLemma
