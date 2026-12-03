/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Bounds

/-!
# Capacity marginal of a uniform permutation state

This is the small, trace-independent probability primitive required by the ordinary fresh
forward and inverse D2S branches.  A full state is sampled uniformly, but Lemma 5.8 charges only
its capacity suffix.  Keeping the finite-fiber argument here keeps the rate-only bad-event
proof independent of the verifier walk.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal

namespace DuplexSpongeFS.BadEventDS

section StateCapacityMarginal

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U] [Fintype U]

omit [SpongeUnit U] in
/-- A fixed capacity target leaves at most one free rate segment for each possible rate block. -/
private lemma card_states_with_capacity_in_le (S : Finset (Vector U (SpongeSize.C U))) :
    (Finset.univ.filter (fun v : Vector U (SpongeSize.N U) =>
      CanonicalSpongeState.capacitySegment v ∈ S)).card
      ≤ S.card * (Fintype.card U) ^ (SpongeSize.R U) := by
  classical
  have hMin : min (SpongeSize.R U) (SpongeSize.N U) = (SpongeSize.R U) :=
    Nat.min_eq_left (le_of_lt (SpongeSize.R_lt_N (U := U)))
  have hProductCard :
      (S ×ˢ (Finset.univ : Finset (Vector U (min (SpongeSize.R U) (SpongeSize.N U))))).card
        = S.card * (Fintype.card U) ^ (SpongeSize.R U) := by
    rw [Finset.card_product, Finset.card_univ, KeyLemma.card_rootVector, hMin]
  rw [← hProductCard]
  refine Finset.card_le_card_of_injOn
    (fun v => (CanonicalSpongeState.capacitySegment v, v.take (SpongeSize.R U))) ?_ ?_
  · intro v hv
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩
  · intro v _ w _ hvw
    apply CanonicalSpongeState.rate_capacity_injective
    exact Prod.ext
      (congrArg (fun x : Vector U (min (SpongeSize.R U) (SpongeSize.N U)) => x.cast hMin)
        (congrArg Prod.snd hvw)) (congrArg Prod.fst hvw)

omit [DecidableEq U] in
/-- A uniform full permutation state has a capacity suffix in a target set of cardinality at
most `N` with probability at most `N / |Σ|^c`. -/
lemma prEvent_uniformSample_state_capacity_mem_le [SampleableType (CanonicalSpongeState U)]
    (S : Finset (Vector U (SpongeSize.C U))) (N : ℕ) (hS : S.card ≤ N) :
    Pr{let v ← ($ᵗ (CanonicalSpongeState U) :
        ProbComp (CanonicalSpongeState U))}[v.capacitySegment ∈ S]
      ≤ (N : ℝ≥0∞) / ((Fintype.card U : ℝ≥0∞) ^ (SpongeSize.C U)) := by
  classical
  have hCard := (card_states_with_capacity_in_le (U := U) S).trans
    (Nat.mul_le_mul_right ((Fintype.card U) ^ (SpongeSize.R U)) hS)
  rw [SampleableType.prEvent_uniformSample, KeyLemma.card_rootVector]
  refine (ENNReal.div_le_div_right (show
    ((Finset.univ.filter (fun state : Vector U (SpongeSize.N U) =>
      CanonicalSpongeState.capacitySegment state ∈ S)).card : ℝ≥0∞) ≤
        ((N * (Fintype.card U) ^ (SpongeSize.R U) : ℕ) : ℝ≥0∞) by
      exact_mod_cast hCard) _).trans_eq ?_
  have : Nonempty U := ⟨0⟩
  have hcard : (Fintype.card U : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  push_cast
  rw [← SpongeSize.R_plus_C_eq_N, pow_add, mul_comm (N : ℝ≥0∞),
    ENNReal.mul_div_mul_left _ _ (pow_ne_zero _ hcard)
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]


end StateCapacityMarginal

end DuplexSpongeFS.BadEventDS
