/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.EagerChunkLaw
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.EagerSampling

/-!
# `Hyb₁`'s reshaping in normal form

`d2sRateBlocksFromUnitsM` samples the units the verifier message does not supply and then carves
the units into rate blocks.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleReduction

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage

noncomputable section

section Reshape

variable {n : ℕ} {pSpec : ProtocolSpec n}
  {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  [DecidableEq StmtIn]

local instance instSampleableURRs : SampleableType U := (SampleableType.ofFintype _)

omit [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible U] [DecidableEq U] [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)]
  [DecidableEq StmtIn] in
/-- **A full head block is carved, not sampled.** -/
lemma d2sRateBlocksFromUnitsM_full (m : ℕ) (l : List U) (h : (SpongeSize.R U) ≤ l.length) :
    d2sRateBlocksFromUnitsM (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) (m + 1) l
      = d2sRateBlocksFromUnitsM (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) m
          (l.drop (SpongeSize.R U)) >>= fun t =>
            pure ⟨padTake (0 : U) (SpongeSize.R U) l :: t.1,
              by rw [List.length_cons, t.2]⟩ := by
  have hFull : (l.take (SpongeSize.R U)).length = (SpongeSize.R U) := by
    rw [List.length_take]; omega
  rw [d2sRateBlocksFromUnitsM, dite_eq_left hFull, pure_bind]
  refine bind_congr fun t => ?_
  rcases t with ⟨tail, hTail⟩
  refine congrArg pure (Subtype.ext ?_)
  change (Vector.ofFn _) :: tail = padTake (0 : U) (SpongeSize.R U) l :: tail
  refine congrArg (fun v => v :: tail) ?_
  ext i hi
  simp only [Vector.getElem_ofFn, padTake, List.get_eq_getElem, List.getElem_take]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

omit [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible U] [DecidableEq U] [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)]
  [DecidableEq StmtIn] in
/-- **A partial head block is completed with fresh units, then carved.** -/
lemma d2sRateBlocksFromUnitsM_partial (m : ℕ) (l x : List U)
    (hx : l.take (SpongeSize.R U) = x) (h : x.length < (SpongeSize.R U)) :
    d2sRateBlocksFromUnitsM (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) (m + 1) l
      = d2sSampleVector (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
          ((SpongeSize.R U) - x.length) >>= fun pad0 =>
        d2sRateBlocksFromUnitsM (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) m
          (l.drop (SpongeSize.R U)) >>= fun t =>
            pure ⟨padTake (0 : U) (SpongeSize.R U) (x ++ pad0.toList) :: t.1,
              by rw [List.length_cons, t.2]⟩ := by
  subst hx
  have hFull : ¬ ((l.take (SpongeSize.R U)).length = (SpongeSize.R U)) := by omega
  rw [d2sRateBlocksFromUnitsM, dite_eq_right hFull]
  simp only [d2sSampleVector, bind_assoc, pure_bind]
  refine bind_congr fun xs => ?_
  rcases xs with ⟨xs, hxs⟩
  refine bind_congr fun t => ?_
  rcases t with ⟨tail, hTail⟩
  refine congrArg pure (Subtype.ext ?_)
  change (Vector.ofFn _) :: tail
    = padTake (0 : U) (SpongeSize.R U) (l.take (SpongeSize.R U) ++ (Vector.mk xs hxs).toList) ::
      tail
  refine congrArg (fun v => v :: tail) ?_
  have hlen : (l.take (SpongeSize.R U) ++ (Vector.mk xs hxs).toList).length = (SpongeSize.R U) := by
    simp only [List.length_append, Vector.length_toList]
    omega
  ext i hi
  simp only [Vector.getElem_ofFn, padTake, List.get_eq_getElem]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

omit [DecidableEq U] [DecidableEq StmtIn] [VCVCompatible StmtIn]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- **`Hyb₁`'s reshaping, in normal form.**  When the `(Unit →ₒ U)` slot is answered uniformly,
`d2sRateBlocksFromUnitsM m units` draws the `m·r − |units|` missing units and then carves. -/
theorem evalDist_simulateQ_poolBlind_rateBlocksFromUnitsM :
    ∀ (m : ℕ) (l : List U), l.length ≤ m * (SpongeSize.R U) →
      ∀ {γ : Type} [MeasurableSpace γ] (H : List (Vector U (SpongeSize.R U)) → ProbComp γ),
      𝒟[simulateQ (poolBlindImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
          (d2sRateBlocksFromUnitsM (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) m l)
            >>= fun b => H b.1]
        = 𝒟[($ᵗ (Vector U (m * (SpongeSize.R U) - l.length)) : ProbComp _) >>= fun pad =>
              H (chunkBlocks (U := U) m (l ++ pad.toList))] := by
  intro m
  induction m with
  | zero =>
      intro l h γ _ H
      have hl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst hl
      rw [show d2sRateBlocksFromUnitsM (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
          0 ([] : List U) = pure ⟨[], rfl⟩ from rfl, simulateQ_pure, pure_bind,
        show (0 * (SpongeSize.R U) - ([] : List U).length) = 0 from by simp]
      exact (OracleComp.evalDist_bind_const _ _).symm
  | succ m ih =>
      intro l h γ _ H
      by_cases hcase : (SpongeSize.R U) ≤ l.length
      · have hdroplen : (l.drop (SpongeSize.R U)).length ≤ m * (SpongeSize.R U) := by
          rw [List.length_drop]
          rw [Nat.succ_mul] at h
          omega
        rw [d2sRateBlocksFromUnitsM_full m l hcase]
        simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
        refine Eq.trans (ih (l.drop (SpongeSize.R U)) hdroplen
          (fun bs => H (padTake (0 : U) (SpongeSize.R U) l :: bs))) ?_
        have harith : (m + 1) * (SpongeSize.R U) - l.length
            = m * (SpongeSize.R U) - (l.drop (SpongeSize.R U)).length := by
          rw [List.length_drop, Nat.succ_mul]
          omega
        rw [harith]
        refine evalDist_bind_congr _ _ _ fun pad => ?_
        rw [chunkBlocks_succ, padTake_append_of_le (0 : U) (SpongeSize.R U) l pad.toList hcase,
          List.drop_append_of_le_length hcase]
      · have hlt : l.length < (SpongeSize.R U) := by omega
        have hltake : l.take (SpongeSize.R U) = l := List.take_of_length_le (le_of_lt hlt)
        have hdrop : l.drop (SpongeSize.R U) = [] := List.drop_eq_nil_of_le (le_of_lt hlt)
        rw [d2sRateBlocksFromUnitsM_partial m l l hltake hlt, hdrop,
          d2sSampleVector_eq_d2sIidVector]
        simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
        refine Eq.trans (((evalDistEq_iff_evalDist_eq.mpr
          (evalDist_simulateQ_d2sIidVector
            (poolBlindImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
            (poolBlindImpl_unit (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) _)).bind_left
              _).evalDist_eq) ?_
        refine Eq.trans (evalDist_bind_congr _ _ _ fun pad0 =>
          ih ([] : List U) (by simp)
            (fun bs => H (padTake (0 : U) (SpongeSize.R U) (l ++ pad0.toList) :: bs))) ?_
        have hchunk : ∀ (pad0 : Vector U ((SpongeSize.R U) - l.length))
            (pad1 : Vector U (m * (SpongeSize.R U) - ([] : List U).length)),
            chunkBlocks (U := U) (m + 1) (l ++ (pad0.toList ++ pad1.toList))
              = padTake (0 : U) (SpongeSize.R U) (l ++ pad0.toList) ::
                  chunkBlocks (U := U) m ([] ++ pad1.toList) := by
          intro pad0 pad1
          have hlen0 : (l ++ pad0.toList).length = (SpongeSize.R U) := by
            simp only [List.length_append, Vector.length_toList]
            omega
          rw [← List.append_assoc, chunkBlocks_succ,
            padTake_append_of_le (0 : U) (SpongeSize.R U) (l ++ pad0.toList) pad1.toList
              (by omega),
            List.drop_append_of_le_length (by omega),
            show (l ++ pad0.toList).drop (SpongeSize.R U) = [] from
              List.drop_eq_nil_of_le (by omega),
            List.nil_append]
        have h3 := evalDist_uniformSample_vector_append_bind (U := U)
          ((SpongeSize.R U) - l.length) (m * (SpongeSize.R U) - ([] : List U).length)
          (fun ll => H (chunkBlocks (U := U) (m + 1) (l ++ ll)))
        have harith : (SpongeSize.R U) - l.length + (m * (SpongeSize.R U) - ([] : List U).length)
            = (m + 1) * (SpongeSize.R U) - l.length := by
          rw [Nat.succ_mul]
          simp only [List.length_nil, Nat.sub_zero]
          omega
        rw [harith] at h3
        refine Eq.trans ?_ h3
        refine evalDist_bind_congr _ _ _ fun pad0 => ?_
        refine evalDist_bind_congr _ _ _ fun pad1 => ?_
        rw [hchunk pad0 pad1]

omit [DecidableEq U] [DecidableEq StmtIn] [VCVCompatible StmtIn]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- **Drawing a key's blocks and reshaping their read-out gives, in law, the key's blocks.** -/
theorem evalDist_freshList_rateBlocksFromVerifierMessage
    (κ : GKey StmtIn pSpec U δ) {γ : Type}
    [MeasurableSpace γ] (K : List (Vector U (SpongeSize.R U)) → ProbComp γ) :
    𝒟[do
        let bs ← freshList (Vector U (SpongeSize.R U)) (blockCount (U := U) (δ := δ) κ)
        let rbs ← simulateQ (poolBlindImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
          (δ := δ)) (d2sRateBlocksFromVerifierMessage (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
            (δ := δ) (i := κ.1) (BlockPool.blocksToVerifierMessage (U := U) κ.1 bs))
        K rbs.toList]
      = 𝒟[freshList (Vector U (SpongeSize.R U)) (blockCount (U := U) (δ := δ) κ) >>= K] := by
  have hfit : verifierMessageSize (pSpec := pSpec) κ.1
      ≤ blockCount (U := U) (δ := δ) κ * (SpongeSize.R U) :=
    verifierMessageSize_le_blockCount_mul_R (StmtIn := StmtIn) (U := U) (δ := δ) κ
  have hL : ∀ ρ : Vector U (verifierMessageSize (pSpec := pSpec) κ.1),
      (simulateQ (poolBlindImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
          (d2sRateBlocksFromVerifierMessage (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
            (i := κ.1) ρ) >>= fun rbs => K rbs.toList)
        = simulateQ (poolBlindImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
            (d2sRateBlocksFromUnitsM (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
              (blockCount (U := U) (δ := δ) κ) ρ.toList) >>= fun b => K b.1 := by
    intro ρ
    rw [d2sRateBlocksFromVerifierMessage, simulateQ_bind, bind_assoc]
    refine bind_congr fun b => ?_
    rcases b with ⟨blocks, hBlocks⟩
    rw [simulateQ_pure, pure_bind]
    exact congrArg K (by simp)
  refine Eq.trans (evalDist_bind_congr _ _
    (fun bs => ($ᵗ (Vector U (blockCount (U := U) (δ := δ) κ * (SpongeSize.R U)
        - verifierMessageSize (pSpec := pSpec) κ.1)) : ProbComp _) >>= fun pad =>
      K (chunkBlocks (U := U) (blockCount (U := U) (δ := δ) κ)
        ((padTake (0 : U) (verifierMessageSize (pSpec := pSpec) κ.1) (blockUnits bs)).toList
          ++ pad.toList)))
    fun bs => ?_) ?_
  · refine Eq.trans (congrArg _ (hL _)) ?_
    refine Eq.trans (evalDist_simulateQ_poolBlind_rateBlocksFromUnitsM
      (blockCount (U := U) (δ := δ) κ)
      (BlockPool.blocksToVerifierMessage (U := U) κ.1 bs).toList (by simpa using hfit) K) ?_
    rw [show (BlockPool.blocksToVerifierMessage (U := U) κ.1 bs).toList.length
      = verifierMessageSize (pSpec := pSpec) κ.1 from by simp]
    rfl
  · exact evalDist_freshList_chunk_padTake_bind (blockCount (U := U) (δ := δ) κ)
      (verifierMessageSize (pSpec := pSpec) κ.1) hfit K

end Reshape

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
