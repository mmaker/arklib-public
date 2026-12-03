/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.ProverQueryBound
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.GameReduction
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.SimulateQ

/-!
# Phase-split assembly for [CO25, Claim 5.22], step (C)

Claim 5.22's accounting must charge the prover and verifier phases **differently**: the
prover phase pays `tₚ · max_i ε_cdc,i` (its verifier message-slot queries are capped by the
permutation budget `tₚ = θ★`, each fresh key costing at most the worst-round codec
bias), while the verifier phase pays a per-round sum `Σ_i ε_cdc,i`.  A whole-game
single-slack bound would instead give `(tₚ + k) · max_i ε_cdc,i`, which does not fit
`hyb1Hyb2Bound` when the biases vary.

This file performs the split for the lazy `Hyb₁`-vs-`Hyb_{1.5}` comparison (the (C) leg of
the Claim 5.22 roadmap): both games share the `hybridGame` skeleton over the `gSpec`
surface and differ only in the state-carried verifier message handler
(`hybVerifierMessageCacheImpl` vs `hybFiberCacheImpl`).  Using the hyb3_hyb4_indistinguishability
track's generic
phase-split scaffold (`hybridGameDist_eq_bind` / `hybridGameBody_peel`,
`Bounds/GameReduction` §7):

* `decodingBias_le_iSup` — worst-round weakening for the prover phase.
* `tvDist_run_cacheImpl_fiberCacheImpl_le_iSup` /
  `run_cacheImpl_eq_fiberCacheImpl_offVerifierMessage` — the per-query slack interface of the
  selective bound, at every cache state.
* `tvDist_hybridGameDist_cacheImpl_fiberCacheImpl_le` — **the assembly**: for any
  `tₚ`-permutation-bounded malicious argument prover and any `gImpl` making at most one
  verifier message-slot query per call, the two games are within
  `tₚ · ⨆ i, ε_cdc,i + ε_V`, where `ε_V` is any uniform bound on the per-outcome
  verifier-continuation distance (the step-3 interface, to be discharged by the
  honest-verifier per-round analysis).
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open OracleComp.ProgramLogic.Relational
open OracleComp.UniformPreimage DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage

namespace DuplexSpongeFS.KeyLemma

noncomputable section

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

variable (decoderBias : Codec.DecoderBias codec)

noncomputable local instance phaseSplitSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U] [LawfulTraceNablaImpl T_H T_P StmtIn U] [SpongeUnit U]
  [SpongeSize U] in
/-- Worst-round weakening of the per-round codec bias: every `ε_cdc,i` is at most
`⨆ i, ε_cdc,i` (the index type is finite, so the supremum is attained). -/
lemma decodingBias_le_iSup (i : pSpec.ChallengeIdx) :
    (decoderBias.bound i : ℝ) ≤ ⨆ j, (decoderBias.bound j : ℝ) :=
  le_ciSup (f := fun j : pSpec.ChallengeIdx => (decoderBias.bound j : ℝ))
    (Set.Finite.bddAbove (Set.finite_range _)) i

section PerQuery

variable (oSpecImpl : QueryImpl oSpec ProbComp)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] [VCVCompatible Salt]
  [LawfulTraceNablaImpl T_H T_P StmtIn U] in
omit [SpongeSize U] in
/-- Per-query slack for the selective bound, verifier message slots: at every cache state, the
lazy `Hyb₁` handler and the `Hyb_{1.5}` handler are `⨆ i, ε_cdc,i`-close on every
verifier message-slot query. -/
lemma tvDist_run_cacheImpl_fiberCacheImpl_le_iSup
    (t : (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
      (gSpec (U := U) StmtIn pSpec δ)).Domain)
    (ht : isVerifierMessageQuery (oSpec := oSpec) (U := U)
      (verifierMessageSpec := gSpec (U := U) StmtIn pSpec δ) t)
    (c : (gSpec (U := U) StmtIn pSpec δ).QueryCache) :
    discreteTVDist
      ((hybVerifierMessageCacheImpl (U := U) oSpecImpl t).run c)
      ((hybFiberCacheImpl (U := U) oSpecImpl t).run c)
      ≤ (⨆ i, (decoderBias.bound i : ℝ)) := by
  rcases t with i | qc | u | m
  · exact absurd ht (fun h => h)
  · refine le_trans
      (tvDist_run_verifierMessageSlot_cacheImpl_fiberCacheImpl_le (U := U)
        oSpecImpl decoderBias qc c) ?_
    exact decodingBias_le_iSup decoderBias qc.1
  · exact absurd ht (fun h => h)
  · exact absurd ht (fun h => h)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] [VCVCompatible Salt]
  [LawfulTraceNablaImpl T_H T_P StmtIn U] in
omit [SpongeSize U] in
/-- Off the verifier message slots, the two handlers agree at every cache state. -/
lemma run_cacheImpl_eq_fiberCacheImpl_offVerifierMessage
    (t : (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
      (gSpec (U := U) StmtIn pSpec δ)).Domain)
    (ht : ¬ isVerifierMessageQuery (oSpec := oSpec) (U := U)
      (verifierMessageSpec := gSpec (U := U) StmtIn pSpec δ) t)
    (c : (gSpec (U := U) StmtIn pSpec δ).QueryCache) :
    (hybVerifierMessageCacheImpl (U := U) oSpecImpl t).run c
      = (hybFiberCacheImpl (U := U) oSpecImpl t).run c := by
  have h : hybFiberCacheImpl (U := U) oSpecImpl t
      = hybVerifierMessageCacheImpl (U := U) oSpecImpl t := by
    refine hybFiberCacheImpl_eq_cacheImpl_offVerifierMessage (U := U) oSpecImpl t fun qc hq => ?_
    exact ht (hq ▸ trivial)
  rw [h]

end PerQuery

section Assembly

variable (oSpecImpl : QueryImpl oSpec ProbComp)
  [instPerm : DecidablePred
    (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))]

omit [VCVCompatible StmtIn] [VCVCompatible Salt] [SaltCodec U δ Salt] in
/-- The complete prover outcome, including its inherited oracle-wrapper state and cache,
costs at most the forward-query budget times the largest codec bias. No verifier
continuation or assumption that successful prover states are good is needed. -/
theorem tvDist_proverPhase_cacheImpl_fiberCacheImpl_le
    {M : Type} [Inhabited M]
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      (gSpec (U := U) StmtIn pSpec δ) M)
    (hg : ∀ (gq : (gSpec (U := U) StmtIn pSpec δ).Domain) (m : M),
      IsQueryBoundP (((gImpl gq).run m).run)
        (isVerifierMessageQueryNarrow (U := U)
          (verifierMessageSpec := gSpec (U := U) StmtIn pSpec δ)) 1)
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    {tₚ : ℕ}
    (hP : IsQueryBoundP P
      (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) tₚ) :
    discreteTVDist
      ((simulateQ (hybVerifierMessageCacheImpl (U := U) oSpecImpl)
        (hybProverPhase (T_H := T_H) (T_P := T_P) gImpl P)).run ∅)
      ((simulateQ (hybFiberCacheImpl (U := U) oSpecImpl)
        (hybProverPhase (T_H := T_H) (T_P := T_P) gImpl P)).run ∅) ≤
      (tₚ : ℝ) * (⨆ i, (decoderBias.bound i : ℝ)) := by
  classical
  have hqb := isQueryBoundP_verifierMessage_proverPhase
    (T_H := T_H) (T_P := T_P) gImpl hg P hP default
  exact discreteTVDist_simulateQ_run_le_queryBound_mul_slack
    (hybVerifierMessageCacheImpl (U := U) oSpecImpl)
    (hybFiberCacheImpl (U := U) oSpecImpl)
    (Real.iSup_nonneg fun i => NNReal.zero_le_coe)
    (isVerifierMessageQuery (oSpec := oSpec) (U := U)
      (verifierMessageSpec := gSpec (U := U) StmtIn pSpec δ))
    (fun t ht s => tvDist_run_cacheImpl_fiberCacheImpl_le_iSup decoderBias oSpecImpl t ht s)
    (fun t ht s => run_cacheImpl_eq_fiberCacheImpl_offVerifierMessage oSpecImpl t ht s)
    _ hqb ∅

omit [VCVCompatible Salt] [VCVCompatible StmtIn] in
/-- **Phase-split assembly for the (C) leg of Claim 5.22.**

For a `tₚ`-permutation-bounded malicious argument prover `P` and any `gᵢ`-realization
`gImpl` over the `gSpec` surface making at most one verifier message-slot query per call, the
`hybridGameDist` games over the lazy `Hyb₁` handler and the `Hyb_{1.5}` fiber handler are
within

`tₚ · ⨆ i, ε_cdc,i  +  ε_V`

whenever every per-outcome verifier continuation is within `ε_V` (the step-3 interface:
for the honest verifier this will be discharged with `ε_V := Σ_i ε_cdc,i`).

Accounting: the prover phase is charged by the selective ε-perturbed bound
(`discreteTVDist_simulateQ_run_le_queryBound_mul_slack`) with charged set = verifier message slots,
budget `tₚ` from `isQueryBoundP_verifierMessage_proverPhase`, and per-query slack
`⨆ i, ε_cdc,i`; the verifier phase is charged per prover-phase outcome through
`discreteTVDist.bind_bind_le_of_forall_le`. -/
theorem tvDist_hybridGameDist_cacheImpl_fiberCacheImpl_le
    {M : Type} [Inhabited M]
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      (gSpec (U := U) StmtIn pSpec δ) M)
    (hg : ∀ (gq : (gSpec (U := U) StmtIn pSpec δ).Domain) (m : M),
      IsQueryBoundP (((gImpl gq).run m).run)
        (isVerifierMessageQueryNarrow (U := U)
          (verifierMessageSpec := gSpec (U := U) StmtIn pSpec δ)) 1)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    {tₚ : ℕ}
    (hP : IsQueryBoundP P
      (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) tₚ)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (gSpec (U := U) StmtIn pSpec δ))
    {εV : ℝ} (hεV : 0 ≤ εV)
    (hVer : ∀ (x : HybProverOutcome (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
        (U := U) (T_H := T_H) (T_P := T_P) (δ := δ) (gSpec (U := U) StmtIn pSpec δ) M)
      (c : (gSpec (U := U) StmtIn pSpec δ).QueryCache),
      discreteTVDist
        (hyb3VerifierCont (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (StmtOut := StmtOut)
          (hybVerifierMessageCacheImpl (U := U) oSpecImpl) gImpl V traceMap x c)
        (hyb3VerifierCont (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (StmtOut := StmtOut)
          (hybFiberCacheImpl (U := U) oSpecImpl) gImpl V traceMap x c) ≤ εV) :
    discreteTVDist
      (hybridGameDist (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U)
        (init := (pure ∅ : ProbComp (gSpec (U := U) StmtIn pSpec δ).QueryCache))
        (impl := hybVerifierMessageCacheImpl (U := U) oSpecImpl)
        gImpl V P traceMap)
      (hybridGameDist (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U)
        (init := (pure ∅ : ProbComp (gSpec (U := U) StmtIn pSpec δ).QueryCache))
        (impl := hybFiberCacheImpl (U := U) oSpecImpl)
        gImpl V P traceMap)
      ≤ (tₚ : ℝ) * (⨆ i, (decoderBias.bound i : ℝ)) + εV := by
  classical
  -- Reduce both games to their bodies at the empty cache.
  rw [hybridGameDist_eq_bind (T_H := T_H) (T_P := T_P), pure_bind,
    hybridGameDist_eq_bind (T_H := T_H) (T_P := T_P), pure_bind,
    hybridGameBody_peel (T_H := T_H) (T_P := T_P), hybridGameBody_peel
      (T_H := T_H) (T_P := T_P)]
  -- Triangle at the phase boundary: swap the prover-phase handler first, then the
  -- verifier-phase handler under the (fiber-phase) prover outcome.
  refine le_trans (discreteTVDist.triangle _
    ((simulateQ (hybFiberCacheImpl (U := U) oSpecImpl)
      (hybProverPhase (T_H := T_H) (T_P := T_P) gImpl P)).run ∅ >>=
        fun p => hyb3VerifierCont (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (StmtOut := StmtOut)
          (hybVerifierMessageCacheImpl (U := U) oSpecImpl) gImpl V traceMap p.1 p.2) _)
    (add_le_add ?_ ?_)
  · -- Prover phase: same continuation, handlers swapped — selective slack at budget `tₚ`.
    refine le_trans (discreteTVDist.bind_le _ _ _) ?_
    exact tvDist_proverPhase_cacheImpl_fiberCacheImpl_le decoderBias oSpecImpl gImpl hg P hP
  · -- Verifier phase: same prover outcome, continuations swapped — per-outcome constant.
    exact discreteTVDist.bind_bind_le_of_forall_le
      ((simulateQ (hybFiberCacheImpl (U := U) oSpecImpl)
        (hybProverPhase (T_H := T_H) (T_P := T_P) gImpl P)).run ∅)
      (fun p => hyb3VerifierCont (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (StmtOut := StmtOut)
        (hybVerifierMessageCacheImpl (U := U) oSpecImpl) gImpl V traceMap p.1 p.2)
      (fun p => hyb3VerifierCont (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (StmtOut := StmtOut)
        (hybFiberCacheImpl (U := U) oSpecImpl) gImpl V traceMap p.1 p.2)
      hεV (fun p => hVer p.1 p.2)

end Assembly

end

end DuplexSpongeFS.KeyLemma
