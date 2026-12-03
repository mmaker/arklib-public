/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.MessageCost

/-!
# Accumulated codec cost of the verifier transcript

Only verifier message rounds contribute to the cost. The continuation-passing estimates
retain one terminal bad-event term across the entire transcript derivation.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n}

/-- A prover-message round costs zero; a verifier message round costs its own decoding bias. -/
def verifierMessageRoundCost (ε : pSpec.ChallengeIdx → ℝ≥0∞) (k : Fin n) : ℝ≥0∞ :=
  if h : pSpec.dir k = .V_to_P then ε ⟨k, h⟩ else 0

/-- Sum of decoding biases of the verifier message rounds in a transcript prefix. -/
noncomputable def verifierMessagePrefixCost (ε : pSpec.ChallengeIdx → ℝ≥0∞)
    (i : Fin (n + 1)) : ℝ≥0∞ :=
  ∑ j : pSpec.ChallengeIdx, if (j.1 : ℕ) < i then ε j else 0

theorem verifierMessagePrefixCost_zero (ε : pSpec.ChallengeIdx → ℝ≥0∞) :
    verifierMessagePrefixCost ε 0 = 0 := by simp [verifierMessagePrefixCost]

theorem verifierMessagePrefixCost_last (ε : pSpec.ChallengeIdx → ℝ≥0∞) :
    verifierMessagePrefixCost ε (Fin.last n) = ∑ j, ε j := by
  simp only [verifierMessagePrefixCost, Fin.val_last, Fin.isLt, ↓reduceIte]

theorem verifierMessagePrefixCost_succ (ε : pSpec.ChallengeIdx → ℝ≥0∞) (k : Fin n) :
    verifierMessagePrefixCost ε k.succ =
      verifierMessagePrefixCost ε k.castSucc + verifierMessageRoundCost ε k := by
  classical
  have hsplit : ∀ j : pSpec.ChallengeIdx,
      (if (j.1 : ℕ) < (k.succ : ℕ) then ε j else 0) =
        (if (j.1 : ℕ) < (k.castSucc : ℕ) then ε j else 0) +
        (if j.1 = k then ε j else 0) := by
    intro j
    by_cases he : j.1 = k
    · simp [he]
    · have hv : (j.1 : ℕ) ≠ (k : ℕ) := fun hv => he (Fin.ext hv)
      have hh : ((j.1 : ℕ) < (k.succ : ℕ)) ↔ ((j.1 : ℕ) < (k.castSucc : ℕ)) := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      simp only [hh, he, ↓reduceIte, add_zero]
  simp only [verifierMessagePrefixCost, hsplit, Finset.sum_add_distrib]
  congr 1
  by_cases hd : pSpec.dir k = .V_to_P
  · simp only [verifierMessageRoundCost, hd, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨k, hd⟩ : pSpec.ChallengeIdx)]
    · simp
    · intro j _ hj
      have hne : j.1 ≠ k := fun he => hj (Subtype.ext he)
      simp only [hne, ↓reduceIte]
    · simp
  · simp only [verifierMessageRoundCost, hd, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro j _
    have hne : j.1 ≠ k := by
      intro he
      exact hd (he ▸ j.2)
    simp only [hne, ↓reduceIte]

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U] [codec : Codec pSpec U] {δ : ℕ}
  [VCVCompatible StmtIn] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {ι α : Type} {oSpec : OracleSpec ι}

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Cache" => OracleSpec.QueryCache (gSpec (U := U) StmtIn pSpec δ)

/-- The actual round body adds precisely its round allowance to a continuation bound. -/
theorem inheritedRound_logged_bind_le
    (decoderBias : Codec.DecoderBias codec)
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (k : Fin n) (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) (sponge : CanonicalDuplexSponge U)
    (tr : pSpec.Transcript k.castSucc) (qs : QState) (cache : Cache)
    (layout : InheritedRoundLayout cap stmt π k.castSucc sponge qs)
    (hgood : ¬ BadEventDS.E qs.trace)
    (cont : (CanonicalDuplexSponge U × pSpec.Transcript k.succ) →
      OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) (C : ℝ≥0∞)
    (hrest : ∀ (answer : CanonicalDuplexSponge U × pSpec.Transcript k.succ)
        (next : QState) (cache' : Cache),
      InheritedRoundLayout cap stmt π k.succ answer.1 next → ¬ BadEventDS.E next.trace →
      ENNReal.ofReal (discreteTVDist
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient) (cont answer) next
            cache')
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient) (cont answer) next
            cache')) ≤
      C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
                 (cont answer) next cache'}[BadEventDS.E r.1.2.1.trace]) :
    ENNReal.ofReal (discreteTVDist
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
        (narrowWide (rateOnlyDeriveRoundBody (oSpec := oSpec) (StmtIn := StmtIn)
          π.2 k (sponge, tr)) >>= cont) qs cache)
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient)
        (narrowWide (rateOnlyDeriveRoundBody (oSpec := oSpec) (StmtIn := StmtIn)
          π.2 k (sponge, tr)) >>= cont) qs cache)) ≤
    verifierMessageRoundCost (fun j => ENNReal.ofReal (decoderBias.bound j : ℝ)) k + C +
      Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
             (narrowWide (rateOnlyDeriveRoundBody (oSpec := oSpec) (StmtIn := StmtIn)
            π.2 k (sponge, tr)) >>= cont) qs cache}[BadEventDS.E r.1.2.1.trace] := by
  cases hd : pSpec.dir k with
  | P_to_V =>
    rw [rateOnlyDeriveRoundBody_proverMessage π.2 hd, narrowWide_bind, narrowWide_liftM_perm]
    simp only [narrowWide_pure, bind_assoc, pure_bind, verifierMessageRoundCost, hd,
      reduceCtorEq, ↓reduceDIte, zero_add]
    apply inheritedProverMessage_logged_bind_le ambient hnd ⟨k, hd⟩ cap stmt π sponge qs cache
      layout hgood _ C
    intro answer next cache' hl hg
    exact hrest _ next cache' hl hg
  | V_to_P =>
    rw [rateOnlyDeriveRoundBody_verifierMessage π.2 hd, rateOnlyVerifierMessageRoundBody,
      narrowWide_bind, narrowWide_liftM_perm]
    simp only [narrowWide_pure, bind_assoc, pure_bind, verifierMessageRoundCost, hd, ↓reduceDIte]
    apply inheritedVerifierMessage_logged_bind_le decoderBias ambient hnd ⟨k, hd⟩
      cap stmt π sponge qs cache
      layout hgood _ C
    intro answer next cache' hl hg
    exact hrest _ next cache' hl hg

/-- The complete recursive transcript prefix costs the sum of its verifier message biases,
with one terminal bad-event charge shared with the continuation. -/
theorem inheritedDerive_logged_bind_le
    (decoderBias : Codec.DecoderBias codec)
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) (sponge : CanonicalDuplexSponge U)
    (qs : QState) (cache : Cache)
    (layout : InheritedRoundLayout cap stmt π 0 sponge qs)
    (hgood : ¬ BadEventDS.E qs.trace) (i : Fin (n + 1))
    (cont : (CanonicalDuplexSponge U × pSpec.Transcript i) →
      OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) (C : ℝ≥0∞)
    (hrest : ∀ (answer : CanonicalDuplexSponge U × pSpec.Transcript i)
        (next : QState) (cache' : Cache),
      InheritedRoundLayout cap stmt π i answer.1 next → ¬ BadEventDS.E next.trace →
      ENNReal.ofReal (discreteTVDist
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient) (cont answer) next
            cache')
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient) (cont answer) next
            cache')) ≤
      C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
                 (cont answer) next cache'}[BadEventDS.E r.1.2.1.trace]) :
    ENNReal.ofReal (discreteTVDist
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
        (narrowWide (ProtocolSpec.Messages.deriveTranscriptDSFSAux (pSpec := pSpec)
          (oSpec := oSpec) (StmtIn := StmtIn) (U := U) sponge π.2 i) >>= cont) qs cache)
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient)
        (narrowWide (ProtocolSpec.Messages.deriveTranscriptDSFSAux (pSpec := pSpec)
          (oSpec := oSpec) (StmtIn := StmtIn) (U := U) sponge π.2 i) >>= cont) qs cache)) ≤
    verifierMessagePrefixCost (fun j => ENNReal.ofReal (decoderBias.bound j : ℝ)) i + C +
      Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
             (narrowWide (ProtocolSpec.Messages.deriveTranscriptDSFSAux (pSpec := pSpec)
            (oSpec := oSpec) (StmtIn := StmtIn) (U := U) sponge π.2 i) >>= cont) qs
             cache}[BadEventDS.E r.1.2.1.trace] := by
  induction i using Fin.induction generalizing C with
  | zero =>
    simp only [ProtocolSpec.Messages.deriveTranscriptDSFSAux, Fin.induction_zero,
      narrowWide_pure, pure_bind, verifierMessagePrefixCost_zero, zero_add]
    exact hrest _ qs cache layout hgood
  | succ k ih =>
    rw [rateOnlyDeriveTranscriptDSFSAux_succ, narrowWide_bind, bind_assoc,
      verifierMessagePrefixCost_succ]
    have hr := ih
      (fun pair => narrowWide (rateOnlyDeriveRoundBody (oSpec := oSpec)
        (StmtIn := StmtIn) π.2 k pair) >>= cont)
      (verifierMessageRoundCost (fun j => ENNReal.ofReal (decoderBias.bound j : ℝ)) k + C)
      (fun answer next cache' hl hg =>
        inheritedRound_logged_bind_le decoderBias ambient hnd k cap stmt π answer.1 answer.2
          next cache' hl hg cont C hrest)
    simpa only [add_assoc] using hr

end DuplexSpongeFS.KeyLemma
