/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Layout
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Schedule
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.ScheduleArith
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Coupling

/-!
# Pure schedule data for rate-only Claim 5.24

The verifier's schedule and completed-verifier message block shape are independent of cache
sampling.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ENNReal

namespace DuplexSpongeFS.KeyLemma

section RateOnlySchedule

variable {n : Nat} {pSpec : ProtocolSpec n} {U : Type}
  [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U] {δ : Nat}

open DuplexSpongeFS.Backtrack

/-- The pure verifier schedule after a given number of protocol rounds. -/
def rateOnlySchedAt (δ : Nat) (i : Fin (n + 1)) : Nat × Nat × Nat :=
  scheduleState (pSpec := pSpec) (U := U) (initialScheduleState (U := U) δ) i

local notation "rateOnlySchedAtₚ" => rateOnlySchedAt (pSpec := pSpec) (U := U)

omit [SpongeUnit U] in
@[simp] lemma rateOnlySchedAt_zero : rateOnlySchedAtₚ δ 0 = initialScheduleState (U := U) δ :=
  scheduleState_zero (U := U) _

omit [SpongeUnit U] in
lemma rateOnlySchedAt_succ_verifierMessage (i : Fin n) (hDir : pSpec.dir i = .V_to_P) :
    rateOnlySchedAtₚ δ i.succ =
      squeezeStep (U := U) (rateOnlySchedAtₚ δ i.castSucc)
        (verifierMessageSize (⟨i, hDir⟩ : pSpec.ChallengeIdx)) :=
  scheduleState_succ_verifierMessage (U := U) _ i hDir

omit [SpongeUnit U] in
lemma rateOnlySchedAt_succ_proverMessage (i : Fin n) (hDir : pSpec.dir i = .P_to_V) :
    rateOnlySchedAtₚ δ i.succ =
      absorbStep (U := U) (rateOnlySchedAtₚ δ i.castSucc)
        (proverMessageSize (⟨i, hDir⟩ : pSpec.MessageIdx)) :=
  scheduleState_succ_proverMessage (U := U) _ i hDir

lemma rateOnlySchedAt_eq_walkPos (i : Fin (n + 1)) :
    rateOnlySchedAtₚ δ i = Backtrack.walkPos (U := U) (pSpec := pSpec) δ i := by
  rw [rateOnlySchedAt, ← scheduleStateOfSizes_eq_scheduleState (U := U),
    ← walkPos_eq_scheduleStateOfSizes]

lemma rateOnlyRoundEndBlock_eq_schedAt (x : pSpec.ChallengeIdx) :
    Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) x =
      (rateOnlySchedAtₚ δ x.1.castSucc).1 := by
  rw [Backtrack.roundEndBlock, rateOnlySchedAt_eq_walkPos (U := U)]

lemma rateOnlyRoundEndCursor_eq_schedAt (x : pSpec.ChallengeIdx) :
    Backtrack.roundEndCursor (U := U) (pSpec := pSpec) (δ := δ) x =
      (rateOnlySchedAtₚ δ x.1.castSucc).2.1 := by
  rw [Backtrack.roundEndCursor, rateOnlySchedAt_eq_walkPos (U := U)]

lemma rateOnlyRoundSqueezeEndBlock_eq_schedAt (x : pSpec.ChallengeIdx) :
    Backtrack.roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) x =
      (rateOnlySchedAtₚ δ x.1.succ).1 := by
  rw [Backtrack.roundSqueezeEndBlock, rateOnlySchedAt_eq_walkPos (U := U)]

omit [SpongeUnit U] in
/-- A verifier message entered at the armed squeeze cursor makes exactly `Lᵥᵢ` permutation calls.
This is the rate-only name for the cache-independent schedule identity. -/
lemma rateOnlyDuplexOpQueryCount_rate_eq_Lvi (i : pSpec.ChallengeIdx) :
    duplexOpQueryCount (SpongeSize.R U) (SpongeSize.R U) (verifierMessageSize (pSpec := pSpec) i) =
      pSpec.Lᵥᵢ (U := U) i := by
  have : NeZero (SpongeSize.R U) := ⟨(SpongeSize.R_pos U).ne'⟩
  rw [duplexOpQueryCount_eq_div (SpongeSize.R U)
    (verifierMessageSize (pSpec := pSpec) i) (SpongeSize.R U) le_rfl]
  change _ = pSpec.numPermQueriesVerifierMessage (U := U) i
  exact (numPermQueriesVerifierMessage_eq_div (pSpec := pSpec) i).symm

omit [SpongeUnit U] in
/-- The rate-only schedule advances its block counter by precisely the verifier message query count.
-/
lemma rateOnlyRoundSqueezeEndBlock_eq_add
    (hnd : NondegenerateRounds pSpec) (i : pSpec.ChallengeIdx) :
    Backtrack.roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) i =
      Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i +
        duplexOpQueryCount (SpongeSize.R U) (SpongeSize.R U)
          (verifierMessageSize (pSpec := pSpec) i) := by
  obtain ⟨i, hi⟩ := i
  have hsize : verifierMessageSize (pSpec := pSpec) (⟨i, hi⟩ : pSpec.ChallengeIdx) ≠ 0 :=
    hnd.verifierMessageSize_ne_zero _
  have hcursor : (Backtrack.walkPos (U := U) (pSpec := pSpec) δ i.castSucc).2.2 =
    (SpongeSize.R U) :=
    Backtrack.walkPos_squeezeCursor_eq_rate (δ := δ) hnd ⟨i, hi⟩
  rw [Backtrack.roundSqueezeEndBlock, Backtrack.roundEndBlock,
    Backtrack.walkPos_succ_verifierMessage δ i hi, Backtrack.squeezeStepPos, ite_eq_right hsize]
  simp only [hcursor]
  rw [duplexOpQueryCount_eq_div (SpongeSize.R U) _ (SpongeSize.R U) le_rfl,
    Nat.add_comm (SpongeSize.R U) (verifierMessageSize (pSpec := pSpec) (⟨i,
      hi⟩ : pSpec.ChallengeIdx))]

/-- The pure rate-only schedule never moves its permutation counter backwards.  This is the
schedule fact needed to show an ordinary prover-message absorption cannot hit a verifier message's
exact-fit
position. -/
lemma rateOnlySchedAt_fst_mono {i j : Fin (n + 1)} (h : (i : Nat) ≤ (j : Nat)) :
    (rateOnlySchedAtₚ δ i).1 ≤ (rateOnlySchedAtₚ δ j).1 := by
  rw [rateOnlySchedAt_eq_walkPos (U := U), rateOnlySchedAt_eq_walkPos (U := U)]
  exact Backtrack.walkPos_fst_mono δ h

/-- No verifier message exact-fit point lies strictly inside a prover-to-verifier message
absorption.
This is the direct rate-only form of the paper's scheduling separation: an earlier verifier message
has
already completed its squeeze, the current round is a prover message, and a later verifier message
has not yet reached its end block. -/
lemma rateOnly_hno_proverMessage (hnd : NondegenerateRounds pSpec) {k : Fin n}
    (hDir : pSpec.dir k = .P_to_V) {j : Nat}
    (hlo : (rateOnlySchedAtₚ δ k.castSucc).1 < j)
    (hhi : j ≤ (rateOnlySchedAtₚ δ k.succ).1) :
    ∀ y ∈ verifierMessageIdxList (pSpec := pSpec),
      exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) y ≠ j := by
  intro y _
  rcases lt_trichotomy ((y.1 : Nat)) ((k : Nat)) with hy | hy | hy
  · have hbefore : Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) y
        < Backtrack.roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) y :=
      Backtrack.roundEndBlock_lt_roundSqueezeEndBlock hnd y
    have hdone : Backtrack.roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) y
        ≤ (rateOnlySchedAtₚ δ k.castSucc).1 := by
      rw [rateOnlyRoundSqueezeEndBlock_eq_schedAt (U := U)]
      exact rateOnlySchedAt_fst_mono (U := U) (by simp; omega)
    rw [exactFitBlocks]
    omega
  · have hyEq : y.1 = k := Fin.ext hy
    exact absurd (hyEq ▸ y.2) (by rw [hDir]; simp)
  · have hfuture : (rateOnlySchedAtₚ δ k.succ).1
        ≤ Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) y := by
      rw [rateOnlyRoundEndBlock_eq_schedAt (U := U)]
      exact rateOnlySchedAt_fst_mono (U := U) (by simp; omega)
    rw [exactFitBlocks]
    omega

end RateOnlySchedule

section RateOnlyBlockShape

variable {n : Nat} {pSpec : ProtocolSpec n} {U : Type} [SpongeUnit U] [SpongeSize U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : Nat}

/-- The block-shape fact a completed verifier message must leave in the honest chain. -/
def RateOnlyVerifierMessageBlockShape (δ : Nat) (blocks : List (List U))
    (x : pSpec.ChallengeIdx) : Prop :=
  (∃ b, blocks[Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) x]? = some b ∧
      b.length = Backtrack.roundEndCursor (U := U) (pSpec := pSpec) (δ := δ) x)
    ∧ ∀ k < Backtrack.roundSqueezeInnerCalls (U := U) (pSpec := pSpec) (δ := δ) x,
      blocks[Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) x + 1 + k]? = some []

omit [SpongeUnit U] in
lemma RateOnlyVerifierMessageBlockShape.append {blocks t : List (List U)} {x : pSpec.ChallengeIdx}
    (h : RateOnlyVerifierMessageBlockShape (pSpec := pSpec) (U := U) δ blocks x) :
    RateOnlyVerifierMessageBlockShape (pSpec := pSpec) (U := U) δ (blocks ++ t) x := by
  obtain ⟨⟨b, hb, hblen⟩, hnil⟩ := h
  refine ⟨⟨b, ?_, hblen⟩, fun k hk => ?_⟩
  · rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hb).1)]
    exact hb
  · rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp (hnil k hk)).1)]
    exact hnil k hk

end RateOnlyBlockShape

end DuplexSpongeFS.KeyLemma
