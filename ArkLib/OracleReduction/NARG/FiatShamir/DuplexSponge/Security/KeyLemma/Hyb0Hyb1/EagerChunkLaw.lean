/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.BlockPool

public import Mathlib.Data.List.GetD

/-!
# Re-carving a key's verifier message preserves the block law

Re-carving a key's verifier message into rate blocks with fresh final-block padding has the law
of the key's own blocks.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleReduction

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage

noncomputable section

/-- **A total read-out of a prefix ignores what is appended past it.** -/
lemma padTake_append_of_le {α : Type} (d : α) (ℓ : ℕ) (xs ys : List α) (h : ℓ ≤ xs.length) :
    padTake d ℓ (xs ++ ys) = padTake d ℓ xs := by
  ext idx hidx
  simp only [padTake, Vector.getElem_ofFn]
  exact List.getD_append xs ys d idx (by omega)

section Chunk

variable {n : ℕ} {pSpec : ProtocolSpec n}
  {StmtIn : Type} [VCVCompatible StmtIn]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  [DecidableEq StmtIn]

local instance instSampleableURCk : SampleableType U := (SampleableType.ofFintype _)

/-! ## 1. The deterministic reshaping -/

/-- **`m` rate blocks carved out of a unit list**, padding with `0` past its end: the carving
step of `ProverTransform.d2sRateBlocksFromUnitsM`. -/
def chunkBlocks : ℕ → List U → List (Vector U (SpongeSize.R U))
  | 0, _ => []
  | m + 1, l => padTake (0 : U) (SpongeSize.R U) l :: chunkBlocks m (l.drop (SpongeSize.R U))

omit [VCVCompatible U] [DecidableEq U] in
lemma chunkBlocks_succ (m : ℕ) (l : List U) :
    chunkBlocks (U := U) (m + 1) l
      = padTake (0 : U) (SpongeSize.R U) l :: chunkBlocks m (l.drop (SpongeSize.R U)) := rfl

omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U] in
/-- A total read-out of a list at least as long as the window is the plain `take`. -/
lemma padTake_toList_take (d : U) (ℓ : ℕ) (xs : List U) (h : ℓ ≤ xs.length) :
    (padTake d ℓ xs).toList = xs.take ℓ := by
  refine List.ext_getElem (by simp; omega) fun j hj hj' => ?_
  have hjl : j < ℓ := by simpa using hj
  simp only [padTake, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_take]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

omit [DecidableEq U] [VCVCompatible U] in
/-- **Carving `m` blocks out of `m` blocks' units returns those blocks.** -/
lemma chunkBlocks_blockUnits : ∀ (m : ℕ) (bs : List (Vector U (SpongeSize.R U))),
    bs.length = m → chunkBlocks (U := U) m (blockUnits bs) = bs
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | m + 1, [], h => by simp at h
  | m + 1, b :: bs, h => by
      have hb : b.toList.length = (SpongeSize.R U) := by simp
      rw [chunkBlocks_succ, blockUnits_cons, padTake_toList_append,
        List.drop_left' hb, chunkBlocks_blockUnits m bs (by simpa using h)]

omit [VCVCompatible U] [DecidableEq U] in
/-- Carving a full block budget and concatenating its units recovers the supplied list. -/
lemma blockUnits_chunkBlocks : ∀ (m : ℕ) (units : List U),
    units.length = m * (SpongeSize.R U) → blockUnits (chunkBlocks (U := U) m units) = units
  | 0, units, h => by
      have hnil : units = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst hnil
      rfl
  | m + 1, units, h => by
      have hfull : (SpongeSize.R U) ≤ units.length := by rw [Nat.succ_mul] at h; omega
      rw [chunkBlocks_succ, blockUnits_cons, padTake_toList_take _ _ _ hfull,
        blockUnits_chunkBlocks m (units.drop (SpongeSize.R U)) (by
          rw [List.length_drop, h, Nat.succ_mul]; omega), List.take_append_drop]

/-! ## 2. The law -/

omit [DecidableEq U] in
/-- **Re-chunking a key's read-out with fresh padding gives fresh blocks**, with the split of
`m·r` into verifier message and padding given explicitly. -/
theorem evalDist_freshList_chunk_padTake_bind' (m ℓ k : ℕ) (hk : ℓ + k = m * (SpongeSize.R U))
    {γ : Type} [MeasurableSpace γ] (K : List (Vector U (SpongeSize.R U)) → ProbComp γ) :
    𝒟[do
        let bs ← freshList (Vector U (SpongeSize.R U)) m
        let pad ← ($ᵗ (Vector U k) : ProbComp _)
        K (chunkBlocks (U := U) m
          ((padTake (0 : U) ℓ (blockUnits bs)).toList ++ pad.toList))]
      = 𝒟[freshList (Vector U (SpongeSize.R U)) m >>= K] := by
  have hℓ : ℓ ≤ m * (SpongeSize.R U) := by omega
  have h1 := evalDist_freshList_blockUnits_bind (U := U) (SpongeSize.R U) m
    (fun l => do
      let pad ← ($ᵗ (Vector U k) : ProbComp _)
      K (chunkBlocks (U := U) m ((padTake (0 : U) ℓ l).toList ++ pad.toList)))
  have h2 := evalDist_padTake_uniformSample_vector_bind (U := U) (0 : U)
    (N := m * (SpongeSize.R U)) (ℓ := ℓ) hℓ
    (fun u => do
      let pad ← ($ᵗ (Vector U k) : ProbComp _)
      K (chunkBlocks (U := U) m (u.toList ++ pad.toList)))
  have h3 := evalDist_uniformSample_vector_append_bind (U := U) ℓ k
    (fun l => K (chunkBlocks (U := U) m l))
  rw [hk] at h3
  have h4 := evalDist_freshList_blockUnits_bind (U := U) (SpongeSize.R U) m
    (fun l => K (chunkBlocks (U := U) m l))
  refine Eq.trans h1 (Eq.trans h2 (Eq.trans h3 (Eq.trans h4.symm ?_)))
  exact congrArg _ (freshList_bind_congr _ _ _ _
    fun l hl => by rw [chunkBlocks_blockUnits m l hl])

omit [DecidableEq U] in
/-- **Re-chunking a key's read-out with fresh padding gives fresh blocks**: drawing `m` uniform
rate blocks, keeping the first `ℓ` units and re-carving them with `m·r − ℓ` fresh units is,
jointly, `m` uniform rate blocks. -/
theorem evalDist_freshList_chunk_padTake_bind (m ℓ : ℕ) (hℓ : ℓ ≤ m * (SpongeSize.R U)) {γ : Type}
    [MeasurableSpace γ]
    (K : List (Vector U (SpongeSize.R U)) → ProbComp γ) :
    𝒟[do
        let bs ← freshList (Vector U (SpongeSize.R U)) m
        let pad ← ($ᵗ (Vector U (m * (SpongeSize.R U) - ℓ)) : ProbComp _)
        K (chunkBlocks (U := U) m
          ((padTake (0 : U) ℓ (blockUnits bs)).toList ++ pad.toList))]
      = 𝒟[freshList (Vector U (SpongeSize.R U)) m >>= K] :=
  evalDist_freshList_chunk_padTake_bind' m ℓ (m * (SpongeSize.R U) - ℓ) (by omega) K

end Chunk

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
