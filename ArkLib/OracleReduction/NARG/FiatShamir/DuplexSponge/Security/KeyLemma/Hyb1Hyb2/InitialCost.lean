/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.VerifierCost

/-!
# Codec cost of verifier initialization

Salt absorption costs no decoding bias and establishes the layout required by the
full transcript bound, even when the root and lookup tables came from the prover.
-/

@[expose] public section

open OracleComp.ProgramLogic.Relational (loggedRun_fst)
open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [codec : Codec pSpec U] {δ : ℕ}
  [VCVCompatible StmtIn] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {ι α : Type} {oSpec : OracleSpec ι}

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Cache" => OracleSpec.QueryCache (gSpec (U := U) StmtIn pSpec δ)

/-- Salt initialization adds zero codec cost and supplies the initial verifier layout. -/
theorem inheritedSalt_logged_bind_le
    (ambient : QueryImpl oSpec ProbComp) (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) (qs : QState) (cache : Cache)
    (hm : qs.trΔ.MirrorsQueryLog qs.trace) (hgood : ¬ BadEventDS.E qs.trace)
    (hh : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ qs.trace)
    (cont : CanonicalDuplexSponge U → OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (C : ℝ≥0∞)
    (hrest : ∀ (answer : CanonicalDuplexSponge U) (next : QState) (cache' : Cache),
      InheritedRoundLayout cap stmt π 0 answer next → ¬ BadEventDS.E next.trace →
      ENNReal.ofReal (discreteTVDist
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient) (cont answer) next
            cache')
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient) (cont answer) next
            cache')) ≤
      C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
                 (cont answer) next cache'}[BadEventDS.E r.1.2.1.trace]) :
    ENNReal.ofReal (discreteTVDist
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.absorb (rateOnlyStartSponge (U := U) cap) π.1.toList) >>= cont) qs cache)
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.absorb (rateOnlyStartSponge (U := U) cap) π.1.toList) >>= cont) qs cache)) ≤
    C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
               (permWide (oSpec := oSpec) (StmtIn := StmtIn)
               (DuplexSponge.absorb (rateOnlyStartSponge (U := U) cap) π.1.toList) >>= cont) qs
               cache}[BadEventDS.E r.1.2.1.trace] := by
  have hs : HonestScanPrefix (DuplexSpongeFS.Hyb0Hyb1.forwardIndexNabla qs.trace qs.trΔ)
      stmt [] (rateOnlyStartSponge (U := U) cap).state := by
    apply honestScanPrefix_of_recorded_hash qs.h_inv
      (DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover.of_mirrorsQueryLog hm) hgood
    simpa only [show (rateOnlyStartSponge (U := U) cap).state.capacitySegment = cap from
      CanonicalSpongeState.capacitySegment_startState cap (by simp)] using hh
  apply verifierMessageRawLogged_absorb_bind_le ambient stmt cont C π.1.toList _ qs cache []
    hm hs hgood
  · simpa only [List.length_nil, Nat.zero_add] using
      salt_absorb_nonboundary (pSpec := pSpec) cap π.1
  · intro z hz answer he hg
    obtain ⟨hl⟩ := inheritedSalt_raw_layout false ambient cap stmt π qs cache hm hh z hz answer he
    exact hrest answer z.2.1 z.2.2 hl hg

/-- The full verifier walk, including its hash and salt, costs the sum of round biases.
An initially bad inherited state is allowed and paid by the same final bad event. -/
theorem inheritedWalk_logged_bind_le
    (decoderBias : Codec.DecoderBias codec)
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (stmt : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (qs : QState) (cache : Cache) (hm : qs.trΔ.MirrorsQueryLog qs.trace)
    (cont : (CanonicalDuplexSponge U × pSpec.Transcript (Fin.last n)) →
      OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) (C : ℝ≥0∞)
    (hrest : ∀ (cap : Vector U (SpongeSize.C U))
        (answer : CanonicalDuplexSponge U × pSpec.Transcript (Fin.last n))
        (next : QState) (cache' : Cache),
      InheritedRoundLayout cap stmt π (Fin.last n) answer.1 next → ¬ BadEventDS.E next.trace →
      ENNReal.ofReal (discreteTVDist
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient) (cont answer) next
            cache')
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient) (cont answer) next
            cache')) ≤
      C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
                 (cont answer) next cache'}[BadEventDS.E r.1.2.1.trace]) :
    ENNReal.ofReal (discreteTVDist
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
        (hyb3WalkComp (oSpec := oSpec) stmt π >>= cont) qs cache)
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient)
        (hyb3WalkComp (oSpec := oSpec) stmt π >>= cont) qs cache)) ≤
    (∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) + C +
      Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
             (hyb3WalkComp (oSpec := oSpec) stmt π >>= cont) qs cache}[BadEventDS.E
             r.1.2.1.trace] := by
  rw [hyb3WalkComp_eq_rateOnly_query_bind, bind_assoc]
  have heq := verifierMessageCacheRaw_logged_eq_of_zero ambient _
    (d2sQueryStep_hash_codec_bound_zero stmt qs) cache
  have h := verifierMessageRawLogged_query_bind_le ambient (dsHashQuery stmt)
    (fun cap => rateOnlyWalkAfterStart (oSpec := oSpec) (StmtIn := StmtIn) cap π >>= cont)
    qs cache 0 ((∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) + C)
    (by rw [heq, discreteTVDist.self, ENNReal.ofReal_zero]) ?_
  · rw [zero_add] at h
    exact h
  · intro cap mid log midCache hp hgoodMid
    change Vector U (SpongeSize.C U) at cap
    have hraw := OracleComp.ProgramLogic.Relational.mem_support_of_mem_support_loggedRun
      (verifierMessageCacheRawImpl false ambient) cache _ hp
    have hm' := d2sQueryStep_mirrors (dsHashQuery stmt) qs hm _ hraw cap mid rfl
    have ht := ProverTransform.d2sQueryStep_trace_append
      (dsHashQuery stmt) qs _ hraw cap mid rfl
    have hh : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈
        mid.trace := by
      rw [ht]
      exact List.mem_append_right _ (by simp)
    simp only [rateOnlyWalkAfterStart, bind_assoc]
    apply inheritedSalt_logged_bind_le ambient cap stmt π mid midCache hm' hgoodMid hh
      _ ((∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) + C)
    intro sponge next cache' hl hg
    have hd := inheritedDerive_logged_bind_le decoderBias ambient hnd cap stmt π sponge next cache'
      hl hg (Fin.last n) cont C (hrest cap)
    simpa only [verifierMessagePrefixCost_last] using hd

set_option backward.isDefEq.respectTransparency false in
/-- The actual verifier phase has the sum-of-biases bound plus one terminal bad event,
including initialization, rejection, inherited state, and the full public log. -/
theorem inheritedVerifier_logged_le {StmtOut : Type}
    (decoderBias : Codec.DecoderBias codec)
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (stmt : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (qs : QState) (cache : Cache) (hm : qs.trΔ.MirrorsQueryLog qs.trace) :
    ENNReal.ofReal (discreteTVDist
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
        (runForwardVerifierWide δ V stmt π) qs cache)
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient)
        (runForwardVerifierWide δ V stmt π) qs cache)) ≤
    (∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ)) +
      Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
             (runForwardVerifierWide δ V stmt π) qs cache}[BadEventDS.E r.1.2.1.trace] := by
  rw [runForwardVerifierWide_eq_ambientWide]
  simp only [← bind_assoc]
  rw [← add_zero (∑ j, ENNReal.ofReal (decoderBias.bound j : ℝ))]
  apply inheritedWalk_logged_bind_le decoderBias ambient hnd stmt π qs cache hm _ 0
  intro cap answer next cache' _ _
  rw [statefulRawLoggedRun_ambientWide_eq ambient
    (verifierMessageCacheRawImpl false ambient) (verifierMessageCacheRawImpl true ambient),
    discreteTVDist.self, ENNReal.ofReal_zero]
  exact zero_le

end DuplexSpongeFS.KeyLemma
