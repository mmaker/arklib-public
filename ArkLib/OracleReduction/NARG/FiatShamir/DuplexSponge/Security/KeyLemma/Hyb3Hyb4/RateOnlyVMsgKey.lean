/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.MessageCoverage
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ScanMonotone
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.ChainAgreement

/-!
# Honest Backtrack key for the rate-only Claim 5.24 walk

`BacktrackRound.backTrack_fires_of_walk` is already phrased over the rate-only start state,
schedule, and certified-marker block shape.  This file performs only its final, paper-critical
conversion: the firing result is the honest verifier message-oracle key that the `Hyb_3`
codec-image branch queries.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

open DuplexSpongeFS.Backtrack DuplexSpongeFS.TraceTransform DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [codec : Codec pSpec U]
  {δ : Nat} {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

-- Reuse the parser and block-window results with a forward-first scan instead of a fresh key.
omit [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible U] in
/-- verifier message-key recovery with inherited history. Unlike the fresh-state walk lemma, this
requires neither a fresh permutation input nor absence of inverse queries. A good trace
supplies the scan's cycle checks; the verifier layout supplies the round and prover-message
windows. -/
theorem rateOnly_backTrack_key_of_forwardScan (hnd : NondegenerateRounds pSpec)
    (cap : Vector U (SpongeSize.C U))
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {trΔ : TraceNabla T_H T_P StmtIn U} (h_trΔ : trΔ.IsSubsetOfQueryLog trace)
    (hgood : ¬ BadEventDS.E trace)
    {stmt : StmtIn} (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    {ch : List (ChainLink U)} {prev state : CanonicalSpongeState U} {pend : List U}
    {i : pSpec.ChallengeIdx} {depthBound : ℕ}
    (hlink : ChainLinked (rateOnlyStartSponge (U := U) cap).state ch prev)
    (hstate : state = writeUnits prev 0 pend)
    (hscan : HonestScanPrefix (DuplexSpongeFS.Hyb0Hyb1.forwardIndexNabla trace trΔ)
      stmt (chainRem ch) state)
    (hfuel : ch.length < depthBound)
    (hlen : ch.length = Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i)
    (hpend : pend.length = Backtrack.roundEndCursor (U := U) (pSpec := pSpec) (δ := δ) i)
    (hshape : ∀ y : pSpec.ChallengeIdx, (y.1 : ℕ) < (i.1 : ℕ) →
      RateOnlyVerifierMessageBlockShape (pSpec := pSpec) (U := U) δ (chainBlockList ch) y)
    (hsaltW : AbsorbWindow ch pend 0 0 π.1.toList)
    (hmsgW : ∀ j : pSpec.MessageIdx, (j.1 : ℕ) < (i.1 : ℕ) → AbsorbWindow ch pend
      (rateOnlySchedAt (pSpec := pSpec) (U := U) δ j.1.castSucc).1
      (rateOnlySchedAt (pSpec := pSpec) (U := U) δ j.1.castSucc).2.1
      ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize (π.2 j)).toList) :
    ∃ out, Backtrack.backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ state depthBound
        = .some out ∧ out.roundIdx = i ∧ out.stmt = stmt ∧ out.salt = π.1 ∧
      d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true ∧
      hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
          out.roundIdx out.encodedProverMessages
        = some ((π.2 : pSpec.MessagesUpTo (Fin.last n)).take out.roundIdx.1.castSucc) := by
  have hpendle : pend.length ≤ (SpongeSize.R U) := by
    rw [hpend]
    exact Backtrack.roundEndCursor_le (pSpec := pSpec) (δ := δ) i
  have hsaltLen : δ ≤ (ch.length + 1) * (SpongeSize.R U) := by
    rw [hlen]
    exact Backtrack.salt_le_roundEndBlock_succ_mul i
  obtain ⟨pre, post, hsplit, hpre⟩ := Backtrack.verifierMessageIdxList_split i
  have hin : HonestScanPrefix.inputStates (chainRem ch) state = chainInputs ch ++ [state] :=
    inputStates_chainRem ch state
  have hout : HonestScanPrefix.outputStates (chainRem ch) = chainOutputs ch :=
    outputStates_chainRem ch
  have hcov : ProverMessagesCovered pSpec i := proverMessagesCovered_of_nondegenerate hnd i
  obtain ⟨out, hbt, hround, hstmt, hsalt, hmsg⟩ :=
    Backtrack.backTrack_eq_some_of_honestScanPrefix' (δ := δ) h_trΔ.forwardIndex hscan
      (by rw [chainRem_length]; exact hfuel)
      (DuplexSpongeFS.Hyb0Hyb1.honestScanPrefixFwd_fresh_of_not_E trace trΔ hgood hscan)
      (DuplexSpongeFS.Hyb0Hyb1.honestScanPrefixFwd_capacities_nodup_of_not_E
        trace trΔ hgood hscan)
      (by rw [chainRem_length]; exact hsaltLen) hsplit
      (fun j => by
        obtain ⟨x, hxle, hlast⟩ := hcov j.1 (by simpa using j.2)
        exact ⟨x, mem_pre_append_of_le hsplit hxle, hlast⟩)
      (fun x hx => by
        rw [hin, hout]
        exact roundPassesThrough_of_chain hnd cap hlink (hshape x (hpre x hx)) hlen (hpre x hx))
      (by rw [hin, hout]; exact roundExactFit_of_chain hnd cap hlink hstate hlen hpend)
  have hsaltEq : out.salt = π.1 := by
    apply Vector.toList_inj.mp
    rw [hsalt, hin]
    exact chainRateUnits_take_of_walk hlink hstate hpendle (by simp) hsaltW
  have hall : ∀ j : pSpec.ProverMessageIdxBefore out.roundIdx.1.castSucc,
      out.encodedProverMessages j =
        (Codec.instSerializeMessage (pSpec := pSpec) (U := U) j.1).serialize (π.2 j.1) := by
    intro j
    have hlt' : (j.1.1 : ℕ) < (out.roundIdx.1 : ℕ) := by simpa using j.2
    have hlt : (j.1.1 : ℕ) < (i.1 : ℕ) := by simpa only [hround] using hlt'
    obtain ⟨y, hyle, hy⟩ := hcov j.1 hlt
    apply Vector.toList_inj.mp
    rw [hmsg y (mem_pre_append_of_le hsplit hyle) j.1 hy hlt', hin]
    exact chainProverMessageWindowUnits_of_walk hlink hstate hpendle π.2 hy (hmsgW j.1 hlt)
  refine ⟨out, ?_, hround, hstmt, hsaltEq, ?_, ?_⟩
  · rw [DuplexSpongeFS.Hyb0Hyb1.backTrackFwd_eq_backTrack_forwardIndexNabla]
    exact hbt
  · rw [d2sInCodecImagePredicate, backtrackOutputProverMessagesInImage]
    refine List.all_eq_true.mpr fun p _ => ?_
    exact decide_eq_true
      ⟨π.2 p.1, (hall ⟨p.1, Backtrack.mem_proverMessageIdxListBefore.mp p.2⟩).symm⟩
  · exact hybEncodedProverMessagesBefore?_of_serialize'
      out.roundIdx π.2 out.encodedProverMessages hall

omit [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible U] in
/-- Recover the verifier's verifier message key from its recorded layout on a good trace.
The executable fuel bound follows from the scan rank, and neither fresh keys, an empty
cache, nor absence of inverse queries is required. -/
theorem rateOnly_backTrack_key_of_recordedLayout (hnd : NondegenerateRounds pSpec)
    (cap : Vector U (SpongeSize.C U))
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {trΔ : TraceNabla T_H T_P StmtIn U} (h_trΔ : trΔ.IsSubsetOfQueryLog trace)
    (hc : DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover trace trΔ)
    (hgood : ¬ BadEventDS.E trace)
    {stmt : StmtIn} (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    {ch : List (ChainLink U)} {prev : CanonicalSpongeState U} {pend : List U}
    {sponge : CanonicalDuplexSponge U} {i : pSpec.ChallengeIdx}
    (hlayout : LayoutInv sponge prev pend)
    (hlink : ChainLinked (rateOnlyStartSponge (U := U) cap).state ch prev)
    (hhash : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ trace)
    (hrecorded : ∀ t ∈ ch, (⟨.inr (.inl t.1), t.2.1⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ trace)
    (hsize : ∀ t ∈ ch, t.2.2.length ≤ (SpongeSize.R U))
    (hlen : ch.length = Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i)
    (hpend : pend.length = Backtrack.roundEndCursor (U := U) (pSpec := pSpec) (δ := δ) i)
    (hshape : ∀ y : pSpec.ChallengeIdx, (y.1 : ℕ) < (i.1 : ℕ) →
      RateOnlyVerifierMessageBlockShape (pSpec := pSpec) (U := U) δ (chainBlockList ch) y)
    (hsaltW : AbsorbWindow ch pend 0 0 π.1.toList)
    (hmsgW : ∀ j : pSpec.MessageIdx, (j.1 : ℕ) < (i.1 : ℕ) → AbsorbWindow ch pend
      (rateOnlySchedAt (pSpec := pSpec) (U := U) δ j.1.castSucc).1
      (rateOnlySchedAt (pSpec := pSpec) (U := U) δ j.1.castSucc).2.1
      ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize (π.2 j)).toList) :
    ∃ out, Backtrack.backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ
        sponge.state (trace.length + 1) = .some out
      ∧ out.roundIdx = i ∧ out.stmt = stmt ∧ out.salt = π.1 ∧
      d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true ∧
      hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
          out.roundIdx out.encodedProverMessages
        = some ((π.2 : pSpec.MessagesUpTo (Fin.last n)).take out.roundIdx.1.castSucc) := by
  have hbase : HonestScanPrefix (DuplexSpongeFS.Hyb0Hyb1.forwardIndexNabla trace trΔ)
      stmt [] (rateOnlyStartSponge (U := U) cap).state := by
    apply honestScanPrefix_of_recorded_hash h_trΔ hc hgood
    simpa only [show (rateOnlyStartSponge (U := U) cap).state.capacitySegment = cap from
      CanonicalSpongeState.capacitySegment_startState cap (by simp)] using hhash
  have hscan := hlayout.forwardScan_of_recorded hc hgood hlink hbase hrecorded hsize
  have hbound := DuplexSpongeFS.Hyb0Hyb1.honestScanPrefixFwd_length_le_of_not_E
    trace trΔ hgood hscan
  rw [chainRem_length] at hbound
  exact rateOnly_backTrack_key_of_forwardScan hnd cap h_trΔ hgood π hlink
    hlayout.state hscan (by omega) hlen hpend hshape hsaltW hmsgW

end DuplexSpongeFS.KeyLemma
