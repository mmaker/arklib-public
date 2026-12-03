/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.ChainAgreement
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.StackTableMirror
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.ProverTransform.RateOnly
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.NativeEffects

/-!
# Executable verifier scan steps with inherited state

Every supported successful forward query extends the scan on a good successor trace.
The proof covers all executable branches, including inherited table and cache hits.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.Backtrack DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Hyb0Hyb1

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [VCVCompatible StmtIn] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [∀ i, VCVCompatible (pSpec.Challenge i)]

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- Scan extension for the real raw D2S forward step; no branch is assumed fresh. -/
theorem d2sQueryStep_forward_scan
    (state : CanonicalSpongeState U)
    (qs : QState)
    (hMirror : qs.trΔ.MirrorsQueryLog qs.trace)
    {stmt : StmtIn} {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    (hs : HonestScanPrefix (forwardIndexNabla qs.trace qs.trΔ) stmt rem state) :
    ∀ z ∈ support (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (dsPermQuery state)).run qs).run),
      ∀ answer next, z = some (answer, next) → ¬ BadEventDS.E next.trace →
        HonestScanPrefix (forwardIndexNabla next.trace next.trΔ)
          stmt ((state, answer) :: rem) answer := by
  intro z hz answer next he hE
  have ht := ProverTransform.d2sQueryStep_trace_append (dsPermQuery state) qs z hz answer next he
  have hm := d2sQueryStep_mirrors (dsPermQuery state) qs hMirror z hz answer next he
  rw [ht] at hm hE ⊢
  exact honestScanPrefix_append_forward (ForwardFirstCover.of_mirrorsQueryLog hMirror)
    hs next.trΔ hm hE

variable {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]

local notation "Memo" => D2SAlgoMemo StmtIn U δ Salt pSpec
local notation "DIPCarrier" => QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id
local notation "hybVerifierMessageImplₚ" => hybVerifierMessageImpl (U := U)
local notation "CodecBridgeMemo" => d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "hyb3StackStepₚ" => hyb3StackStep (T_H := T_H) (T_P := T_P)

noncomputable local instance globalScanStepSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

omit [VCVCompatible Salt] [VCVCompatible StmtIn] in
/-- Scan extension through the actual memoized and logged hybrid step. -/
theorem hyb3StackStep_forward_scan
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (state : CanonicalSpongeState U)
    (qs : QState)
    (memo : Memo)
    (hMirror : qs.trΔ.MirrorsQueryLog qs.trace)
    {stmt : StmtIn} {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    (hs : HonestScanPrefix (forwardIndexNabla qs.trace qs.trΔ) stmt rem state)
    (kc : DIPCarrier) :
    ∀ z ∈ support (hyb3StackStepₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (Sum.inr (dsPermQuery state)) qs memo kc),
      ∀ answer next memo', z.1.1 = some ((answer, next), memo') →
        ¬ BadEventDS.E next.trace →
        HonestScanPrefix (forwardIndexNabla next.trace next.trΔ)
          stmt ((state, answer) :: rem) answer := by
  intro z hz answer next memo' he hE
  exact d2sQueryStep_forward_scan state qs hMirror hs _
    (hyb3StackStep_duplex_raw_support oSpecImpl (dsPermQuery state) qs memo kc
      z hz answer next memo' he) answer next rfl hE

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- An interior call of a recorded answer path returns without emitting another public
verifier message. The source cache entry may already have been consumed or replaced. -/
theorem hyb3StackStep_partial_response
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (hnd : NondegenerateRounds pSpec)
    (qs : QState)
    (memo : Memo)
    (kc : DIPCarrier)
    (hgood : ¬ BadEventDS.E qs.trace)
    (hc : DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover qs.trace qs.trΔ)
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    {start state : CanonicalSpongeState U} {rates : List (Vector U (SpongeSize.R U))}
    (hf : RecordedSourceFiring T_H T_P out qs.trace start)
    (hp : RateOnlySourcePath qs.trace start rates state)
    (hpositive : 0 < rates.length) (hpartial : rates.length < pSpec.Lᵥᵢ (U := U) out.roundIdx) :
    ∀ z ∈ support (hyb3StackStepₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (Sum.inr (dsPermQuery state)) qs memo kc),
      ∃ answer next, z.1.1 = some ((answer, next), memo) ∧ z.2 = kc ∧
        filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.2 = [] := by
  intro z hz
  exact hyb3StackStep_noResult_returns oSpecImpl state qs memo kc
    (hf.backTrackFwd_noResult_of_partial_path hp hnd hgood qs.h_inv hc hpositive hpartial) hz

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- A good forward-first scan at a non-verifier message block cannot dispatch a codec query.
The depth bound and scan freshness follow from goodness, even with inherited inverse history. -/
theorem backTrackFwd_noResult_of_nonboundary_scan
    (qs : QState)
    (hgood : ¬ BadEventDS.E qs.trace)
    {stmt : StmtIn} {state : CanonicalSpongeState U}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    (hscan : HonestScanPrefix (forwardIndexNabla qs.trace qs.trΔ) stmt rem state)
    (hno : ∀ i ∈ verifierMessageIdxList (pSpec := pSpec),
      exactFitBlocks (U := U) (δ := δ) i ≠ rem.length + 1) :
    backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv state
      (qs.trace.length + 1) = .noResult := by
  rw [backTrackFwd_eq_backTrack_forwardIndexNabla]
  exact backTrack_eq_noResult_of_honestScanPrefix qs.h_inv.forwardIndex hscan
    (by have := honestScanPrefixFwd_length_le_of_not_E qs.trace qs.trΔ hgood hscan; omega)
    (honestScanPrefixFwd_fresh_of_not_E qs.trace qs.trΔ hgood hscan)
    (honestScanPrefixFwd_capacities_nodup_of_not_E qs.trace qs.trΔ hgood hscan) hno

omit [VCVCompatible U] [VCVCompatible StmtIn]
  [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- A recorded good scan away from protocol verifier message boundaries has zero codec cost. -/
theorem d2sQueryStep_nonboundary_codec_bound_zero
    [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (state : CanonicalSpongeState U)
    (st : QState)
    (hgood : ¬ BadEventDS.E st.trace)
    {stmt : StmtIn} {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    (hscan : HonestScanPrefix
      (DuplexSpongeFS.Hyb0Hyb1.forwardIndexNabla st.trace st.trΔ) stmt rem state)
    (hno : ∀ i ∈ verifierMessageIdxList (pSpec := pSpec),
      exactFitBlocks (U := U) (δ := δ) i ≠ rem.length + 1) :
    IsQueryBoundP (((d2sQueryStep (Sum.inr (Sum.inl state))).run st).run)
      isD2SCodecRequest 0 := by
  exact d2sQueryStep_noResult_codec_bound_zero state st
    (backTrackFwd_noResult_of_nonboundary_scan st hgood hscan hno)


omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- An absorb-position query returns silently on a good reachable scan, whether its answer
comes from a table hit, a live cache tail, or a fresh sample. -/
theorem hyb3StackStep_nonboundary_scan
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (qs : QState)
    (memo : Memo)
    (kc : DIPCarrier)
    (hgood : ¬ BadEventDS.E qs.trace)
    {stmt : StmtIn} {state : CanonicalSpongeState U}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    (hscan : HonestScanPrefix (forwardIndexNabla qs.trace qs.trΔ) stmt rem state)
    (hno : ∀ i ∈ verifierMessageIdxList (pSpec := pSpec),
      exactFitBlocks (U := U) (δ := δ) i ≠ rem.length + 1) :
    ∀ z ∈ support (hyb3StackStepₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (Sum.inr (dsPermQuery state)) qs memo kc),
      ∃ answer next, z.1.1 = some ((answer, next), memo) ∧ z.2 = kc ∧
        filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.2 = [] := by
  intro z hz
  exact hyb3StackStep_noResult_returns oSpecImpl state qs memo kc
    (backTrackFwd_noResult_of_nonboundary_scan qs hgood hscan hno) hz

end DuplexSpongeFS.KeyLemma
