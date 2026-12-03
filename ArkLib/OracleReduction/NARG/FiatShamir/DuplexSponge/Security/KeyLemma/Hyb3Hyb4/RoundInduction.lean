/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.HonestChain
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyVMsgKey

/-!
# Executable verifier round equations

These prover-message and verifier-message equations are shared by the inherited-state layout and
cost proofs.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ENNReal

namespace DuplexSpongeFS.KeyLemma

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack
open DuplexSpongeFS.TraceTransform

section Unfold

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U]

/-- The concrete verifier computation at a `V_to_P` round. -/
def rateOnlyVerifierMessageRoundBody {k : Fin n} (hDir : pSpec.dir k = .V_to_P)
    (y : CanonicalDuplexSponge U × pSpec.Transcript k.castSucc) :
    OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U)
      (CanonicalDuplexSponge U × pSpec.Transcript k.succ) :=
  (liftM (DuplexSponge.squeeze y.1
      (verifierMessageSize (⟨k, hDir⟩ : pSpec.ChallengeIdx)))) >>= fun r =>
    pure (r.2, y.2.concat
      ((Codec.instDeserializeChallenge (pSpec := pSpec) (U := U)
        (⟨k, hDir⟩ : pSpec.ChallengeIdx)).deserialize r.1))

/-- One branch of the honest verifier transcript recursion. -/
def rateOnlyDeriveRoundBody (messages : pSpec.Messages) (k : Fin n)
    (y : CanonicalDuplexSponge U × pSpec.Transcript k.castSucc) :
    OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U)
      (CanonicalDuplexSponge U × pSpec.Transcript k.succ) :=
  match hDir : pSpec.dir k with
  | .V_to_P => rateOnlyVerifierMessageRoundBody (oSpec := oSpec) (StmtIn := StmtIn) hDir y
  | .P_to_V =>
      (liftM (DuplexSponge.absorb y.1
        ((Codec.instSerializeMessage (pSpec := pSpec) (U := U)
          (⟨k, hDir⟩ : pSpec.MessageIdx)).serialize
            (messages (⟨k, hDir⟩ : pSpec.MessageIdx))).toList)) >>= fun s =>
        pure (s, y.2.concat (messages (⟨k, hDir⟩ : pSpec.MessageIdx)))

/-- The verifier message branch of `rateOnlyDeriveRoundBody` is the direct squeeze body. -/
lemma rateOnlyDeriveRoundBody_verifierMessage (messages : pSpec.Messages) {k : Fin n}
    (hDir : pSpec.dir k = .V_to_P)
    (y : CanonicalDuplexSponge U × pSpec.Transcript k.castSucc) :
    rateOnlyDeriveRoundBody (oSpec := oSpec) (StmtIn := StmtIn) messages k y
      = rateOnlyVerifierMessageRoundBody (oSpec := oSpec) (StmtIn := StmtIn) hDir y := by
  rw [rateOnlyDeriveRoundBody]
  split
  · rfl
  · next h => exact absurd (h.symm.trans hDir) (by simp)

/-- The message branch of `rateOnlyDeriveRoundBody` is an absorb followed by a pure transcript
append. -/
lemma rateOnlyDeriveRoundBody_proverMessage (messages : pSpec.Messages) {k : Fin n}
    (hDir : pSpec.dir k = .P_to_V)
    (y : CanonicalDuplexSponge U × pSpec.Transcript k.castSucc) :
    rateOnlyDeriveRoundBody (oSpec := oSpec) (StmtIn := StmtIn) messages k y
      = (liftM (DuplexSponge.absorb y.1
          ((Codec.instSerializeMessage (pSpec := pSpec) (U := U)
            (⟨k, hDir⟩ : pSpec.MessageIdx)).serialize
              (messages (⟨k, hDir⟩ : pSpec.MessageIdx))).toList) :
          OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) (CanonicalDuplexSponge U)) >>=
        fun s => pure (s, y.2.concat (messages (⟨k, hDir⟩ : pSpec.MessageIdx))) := by
  rw [rateOnlyDeriveRoundBody]
  split
  · next h => exact absurd (h.symm.trans hDir) (by simp)
  · rfl

/-- The transcript derivation at `k.succ`, peeled into its prefix and one direct round body. -/
lemma rateOnlyDeriveTranscriptDSFSAux_succ (sponge : CanonicalDuplexSponge U)
    (messages : pSpec.Messages) (k : Fin n) :
    ProtocolSpec.Messages.deriveTranscriptDSFSAux (pSpec := pSpec) (oSpec := oSpec)
        (StmtIn := StmtIn) (U := U) sponge messages k.succ
      = ProtocolSpec.Messages.deriveTranscriptDSFSAux (pSpec := pSpec) (oSpec := oSpec)
          (StmtIn := StmtIn) (U := U) sponge messages k.castSucc >>= fun y =>
        rateOnlyDeriveRoundBody (oSpec := oSpec) (StmtIn := StmtIn) messages k y := rfl

end Unfold

section MessageRound

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [codec : Codec pSpec U] {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

noncomputable local instance rateOnlyRoundInductionSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

local notation "QState" => ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "CodecBridgeMemo" => d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn)
  (pSpec := pSpec) (δ := δ) (Salt := Salt)
local notation "rateOnlySchedAtₚ" => rateOnlySchedAt (pSpec := pSpec) (U := U)
local notation "serMsgₚ" => Codec.instSerializeMessage (pSpec := pSpec) (U := U)
local notation "fsDerivedAuxₚ" => fsDerivedAux (oSpec := oSpec) (U := U)
local notation "capCardC" => ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U))
local notation:max "HybImplC " o:max => hybVerifierMessageImpl (oSpec := oSpec) (U := U)
  (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec) o
local notation:max "Hyb3StackC " o:max => hyb3Stack (T_H := T_H) (T_P := T_P) (HybImplC o)
  CodecBridgeMemo

omit [DecidableEq U] [VCVCompatible U] in
/-- The rate-only induction needs only this cache-independent block-list orientation fact. -/
lemma rateOnly_chainBlockList_append (l ch : List (ChainLink U)) :
    chainBlockList (l ++ ch) = chainBlockList ch ++ chainBlockList l := by
  simp [chainBlockList]

end MessageRound

end DuplexSpongeFS.KeyLemma
