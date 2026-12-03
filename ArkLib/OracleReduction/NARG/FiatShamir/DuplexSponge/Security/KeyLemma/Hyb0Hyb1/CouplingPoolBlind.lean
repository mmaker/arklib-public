/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostEagerReshape

/-!
# Padded reshaping preserves the verifier-message read-out

Re-carving an encoded verifier message into rate blocks with fresh final-block padding reads back
the same verifier message.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleReduction

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage
open OracleComp.ProgramLogic.Relational

noncomputable section

section PoolBlindSection

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  [DecidableEq StmtIn]

-- `show` is used to change the goal to the definitionally equal `blockUnits` unfolding of the
-- carved head block; that is what it is for here.

local notation "blindₐ" => poolBlindImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)] [DecidableEq StmtIn] in
/-- **The carved blocks' units start with the units they were carved from**; the rest is
padding. -/
theorem blockUnits_prefix_of_mem_support_rateBlocksFromUnitsM :
    ∀ (m : ℕ) (l : List U), l.length ≤ m * (SpongeSize.R U) →
      ∀ b ∈ support (simulateQ blindₐ
        (d2sRateBlocksFromUnitsM (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) m l)),
        ∃ z, blockUnits b.1 = l ++ z := by
  intro m l hl b hb
  let : MeasurableSpace (List (Vector U (SpongeSize.R U))) := ⊤
  have hlaw := evalDist_simulateQ_poolBlind_rateBlocksFromUnitsM
    (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) m l hl
    (fun blocks => (pure blocks : ProbComp (List (Vector U (SpongeSize.R U)))))
  have hsrc : b.1 ∈ support (simulateQ blindₐ
      (d2sRateBlocksFromUnitsM (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) m l)
        >>= fun q => (pure q.1 : ProbComp (List (Vector U (SpongeSize.R U))))) :=
    (mem_support_bind_iff _ _ _).mpr ⟨b, hb, (mem_support_pure_iff _ _).mpr rfl⟩
  rw [OracleComp.mem_support_iff_evalDist_singleton_pos, hlaw] at hsrc
  obtain ⟨pad, -, hpad⟩ := (mem_support_bind_iff _ _ _).mp
    ((OracleComp.mem_support_iff_evalDist_singleton_pos _ b.1).mpr hsrc)
  have hcarve := (mem_support_pure_iff _ _).mp hpad
  refine ⟨pad.toList, ?_⟩
  rw [hcarve]
  exact blockUnits_chunkBlocks m _ (by simp only [List.length_append, Vector.length_toList]; omega)

omit [DecidableEq U] [DecidableEq StmtIn] [VCVCompatible StmtIn]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- **The reshaped blocks read back as the verifier message they were built from.** -/
theorem blocksToVerifierMessage_of_mem_support_rateBlocksFromVerifierMessage
    {i : pSpec.ChallengeIdx}
    (ρ : Vector U (verifierMessageSize (pSpec := pSpec) i))
    (rbs : Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) i))
    (hrbs : rbs ∈ support (simulateQ blindₐ
      (d2sRateBlocksFromVerifierMessage (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
        (i := i) ρ))) :
    BlockPool.blocksToVerifierMessage (U := U) i rbs.toList = ρ := by
  rw [d2sRateBlocksFromVerifierMessage, simulateQ_bind] at hrbs
  obtain ⟨t, ht, hrbs⟩ := (mem_support_bind_iff _ _ _).mp hrbs
  rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hrbs
  obtain ⟨z, hz⟩ := blockUnits_prefix_of_mem_support_rateBlocksFromUnitsM
    (pSpec.Lᵥᵢ (U := U) i) ρ.toList
    (by
      rw [Vector.length_toList]
      exact DuplexSpongeFS.Lookahead.verifierMessageSize_le_Lvi_mul_R (pSpec := pSpec) i) t ht
  have hlist : rbs.toList = t.1 := by rw [hrbs]; simp
  rw [BlockPool.blocksToVerifierMessage, hlist, hz, padTake_toList_append]

local instance instSampleableURateBlocksJoint : SampleableType U := (SampleableType.ofFintype _)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [DecidableEq U] [DecidableEq StmtIn] in
/-- A fresh verifier message paired with its reshaped blocks has the law of fresh blocks paired
with their read-out. -/
lemma uniform_rateBlocks_joint
    (κ : GKey StmtIn pSpec U δ)
    {A : Type} [MeasurableSpace A]
    (K : Vector U (verifierMessageSize (pSpec := pSpec) κ.1) →
      List (Vector U (SpongeSize.R U)) → ProbComp A) :
    𝒟[do
      let message ← ($ᵗ (Vector U (verifierMessageSize (pSpec := pSpec) κ.1)) : ProbComp _)
      let blocks ← simulateQ blindₐ
        (d2sRateBlocksFromVerifierMessage (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
          (δ := δ) (i := κ.1) message)
      K message blocks.toList] =
    𝒟[do
      let blocks ← freshList (Vector U (SpongeSize.R U)) (blockCount (U := U) (δ := δ) κ)
      K (BlockPool.blocksToVerifierMessage (U := U) κ.1 blocks) blocks] := by
  let cont := fun message : Vector U (verifierMessageSize (pSpec := pSpec) κ.1) => do
    let blocks ← simulateQ blindₐ
      (d2sRateBlocksFromVerifierMessage (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
        (δ := δ) (i := κ.1) message)
    K message blocks.toList
  have readLaw := evalDist_freshList_padTake_bind (0 : U) (SpongeSize.R U)
    (blockCount (U := U) (δ := δ) κ) (verifierMessageSize (pSpec := pSpec) κ.1)
    (verifierMessageSize_le_blockCount_mul_R (StmtIn := StmtIn) (U := U) (δ := δ) κ) cont
  change 𝒟[($ᵗ (Vector U (verifierMessageSize (pSpec := pSpec) κ.1)) : ProbComp _) >>= cont] = _
  rw [← readLaw]
  refine Eq.trans ?_ (evalDist_freshList_rateBlocksFromVerifierMessage (StmtIn := StmtIn) κ
    (fun blocks => K (BlockPool.blocksToVerifierMessage (U := U) κ.1 blocks) blocks))
  apply evalDist_bind_congr
  intro blocks
  dsimp only [cont]
  apply evalDist_bind_congr_of_support
  intro reshaped hreshaped
  rw [← blocksToVerifierMessage_of_mem_support_rateBlocksFromVerifierMessage _ reshaped hreshaped]

end PoolBlindSection

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
