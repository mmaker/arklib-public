/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.KeyDeterminacy
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.CacheOrder

/-!
# The duplex schedule pins every `BackTrack` chain

Under `NondegenerateRounds`, every rate unit of an exact-fit chain is fixed by the salt, a message
window, a zero remainder, or the previous permutation output. This discharges the schedule
hypothesis of key determinacy.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.Hyb0Hyb1

open DuplexSpongeFS.Backtrack

/-! ## 1. The absolute rate-unit coordinate of the walk -/

section WalkUnitPos

variable {U : Type} [SpongeSize U]

/-- **The absolute rate-unit position of a walk triple**: block `b` at absorb cursor `c` sits at
chain unit `b · r + c`. -/
def walkUnitPos (p : ℕ × ℕ × ℕ) : ℕ := p.1 * (SpongeSize.R U) + p.2.1

/-- A walk triple's block start never exceeds its unit position. -/
lemma le_walkUnitPos (p : ℕ × ℕ × ℕ) :
    p.1 * (SpongeSize.R U) ≤ walkUnitPos (U := U) p := Nat.le_add_right _ _

/-- **A non-empty absorb advances the unit position by exactly its length.** -/
lemma walkUnitPos_absorbStepPos (p : ℕ × ℕ × ℕ) {k : ℕ} (hk : k ≠ 0) :
    walkUnitPos (U := U) (absorbStepPos (U := U) p k) = walkUnitPos (U := U) p + k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [absorbStepPos_succ, walkUnitPos, walkUnitPos]
  have hdm : (p.2.1 + k') / (SpongeSize.R U) * (SpongeSize.R U) + (p.2.1 + k') % (SpongeSize.R U)
      = p.2.1 + k' := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  simp only [Nat.add_mul]
  omega

/-- **A non-empty squeeze lands the unit position on a block boundary**, because
`DuplexSponge.squeeze` resets the absorb cursor to `0`: the next prover message overwrites that
block in place. -/
lemma walkUnitPos_squeezeStepPos (p : ℕ × ℕ × ℕ) {k : ℕ} (hk : k ≠ 0) :
    walkUnitPos (U := U) (squeezeStepPos (U := U) p k) = (squeezeStepPos (U := U) p k).1 *
      (SpongeSize.R U) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [squeezeStepPos_succ, walkUnitPos]
  simp

end WalkUnitPos

section SchedulePins

-- The schedule statements are pure `ℕ` bookkeeping over `pSpec`, `δ` and the sponge geometry.

variable {n : ℕ} {pSpec : ProtocolSpec n} {U : Type} [SpongeSize U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : ℕ}

/-- The salt absorb leaves the walk at unit `δ` — including at `δ = 0`, where it is a complete
no-op, and when `r ∤ δ`, where the salt ends mid-block. -/
lemma walkUnitPos_walkPos_zero :
    walkUnitPos (U := U) (walkPos (U := U) (pSpec := pSpec) δ 0) = δ := by
  rcases Nat.eq_zero_or_pos δ with h | h
  · rw [walkPos_zero, h, absorbStepPos_zero]
    simp [walkUnitPos]
  · rw [walkPos_zero, walkUnitPos_absorbStepPos (U := U) _ h.ne']
    simp [walkUnitPos]

/-! ## 2. One block of the tiling -/

/-- **One block of `SchedulePinsChain`**: block `b` splits at some cursor `c ≤ r` below which its
rate is pinned absolutely and from which it repeats the previous permutation output.  Unfolds to
the body of `SchedulePinsChain` (`schedulePinsChain_iff_pinnedBlock`). -/
def PinnedBlock (δ : ℕ) (pSpec : ProtocolSpec n) [HasProverMessageSize pSpec]
    [HasVerifierMessageSize pSpec] (i : pSpec.ChallengeIdx) (b : ℕ) : Prop :=
  ∃ c ≤ (SpongeSize.R U),
    (∀ u, b * (SpongeSize.R U) ≤ u → u < b * (SpongeSize.R U) + c → AbsolutePosition
      (U := U) δ pSpec i u) ∧
    (c = (SpongeSize.R U) ∨ (0 < b ∧ InheritedTail (U := U) δ pSpec i b c))

/-- `SchedulePinsChain` is `PinnedBlock` at every block of the exact-fit chain. -/
lemma schedulePinsChain_iff_pinnedBlock (i : pSpec.ChallengeIdx) :
    SchedulePinsChain (U := U) δ pSpec i ↔ ∀ b < exactFitBlocks (U := U) (δ := δ) i, PinnedBlock
      (U := U) δ pSpec i b :=
  Iff.rfl

/-- **The invariant the schedule walk maintains at a position `p`**: every block strictly below
`p`'s block is already tiled, and `p`'s own block is absolutely pinned up to its absorb cursor. -/
def WalkPinsUpTo (δ : ℕ) (pSpec : ProtocolSpec n) [HasProverMessageSize pSpec]
    [HasVerifierMessageSize pSpec] (i : pSpec.ChallengeIdx) (p : ℕ × ℕ × ℕ) : Prop :=
  (∀ b < p.1, PinnedBlock (U := U) δ pSpec i b) ∧
  (∀ u, p.1 * (SpongeSize.R U) ≤ u → u < walkUnitPos (U := U) p → AbsolutePosition
    (U := U) δ pSpec i u)

/-- A position all of whose predecessors are absolutely pinned satisfies the invariant: every
completed block is then pinned outright, with `c = r`.  This starts the walk at the salt. -/
lemma walkPinsUpTo_of_forall_lt {i : pSpec.ChallengeIdx} {p : ℕ × ℕ × ℕ}
    (h : ∀ u, u < walkUnitPos (U := U) p → AbsolutePosition (U := U) δ pSpec i u) :
    WalkPinsUpTo (U := U) δ pSpec i p := by
  refine ⟨fun b hb => ⟨(SpongeSize.R U), le_rfl, fun u _ hu => h u ?_, Or.inl rfl⟩,
    fun u _ hu => h u hu⟩
  have hmul : (b + 1) * (SpongeSize.R U) ≤ p.1 * (SpongeSize.R U) := Nat.mul_le_mul_right _ hb
  have hsucc : (b + 1) * (SpongeSize.R U) = b * (SpongeSize.R U) + (SpongeSize.R U) :=
    Nat.succ_mul b _
  have hle : p.1 * (SpongeSize.R U) ≤ walkUnitPos (U := U) p := le_walkUnitPos p
  omega

/-- **The invariant survives a prover message.**  The absorbed units are exactly the round's
message window, so they extend the absolutely pinned prefix; every block the absorb completes is
then covered end to end. -/
lemma walkPinsUpTo_absorbStepPos {i : pSpec.ChallengeIdx} {p : ℕ × ℕ × ℕ} {k : ℕ} (hk : k ≠ 0)
    (hp : WalkPinsUpTo (U := U) δ pSpec i p)
    (hwin : ∀ u, walkUnitPos (U := U) p ≤ u → u < walkUnitPos (U := U) p + k → AbsolutePosition
      (U := U) δ pSpec i u) :
    WalkPinsUpTo (U := U) δ pSpec i (absorbStepPos (U := U) p k) := by
  have hq : walkUnitPos (U := U) (absorbStepPos (U := U) p k) = walkUnitPos
    (U := U) p + k := walkUnitPos_absorbStepPos p hk
  have hfst : p.1 ≤ (absorbStepPos (U := U) p k).1 := le_absorbStepPos_fst p k
  have hall : ∀ u, p.1 * (SpongeSize.R U) ≤ u → u < walkUnitPos (U := U) (absorbStepPos
    (U := U) p k) →
      AbsolutePosition (U := U) δ pSpec i u := by
    intro u hu hu2
    rcases Nat.lt_or_ge u (walkUnitPos (U := U) p) with h | h
    · exact hp.2 u hu h
    · exact hwin u h (by omega)
  refine ⟨fun b hb => ?_, fun u hu hu2 =>
    hall u (le_trans (Nat.mul_le_mul_right _ hfst) hu) hu2⟩
  rcases Nat.lt_or_ge b p.1 with h | h
  · exact hp.1 b h
  · refine ⟨(SpongeSize.R U), le_rfl, fun u hu hu2 => hall u ?_ ?_, Or.inl rfl⟩
    · exact le_trans (Nat.mul_le_mul_right _ h) hu
    · have h1 : (b + 1) * (SpongeSize.R U) ≤ (absorbStepPos (U := U) p k).1 * (SpongeSize.R U) :=
        Nat.mul_le_mul_right _ hb
      have h2 : (absorbStepPos (U := U) p k).1 * (SpongeSize.R U) ≤ walkUnitPos (U := U)
        (absorbStepPos (U := U) p k) :=
        le_walkUnitPos _
      have h3 : (b + 1) * (SpongeSize.R U) = b * (SpongeSize.R U) + (SpongeSize.R U) :=
        Nat.succ_mul b _
      omega

/-- **A round-end block is tiled.**  Its rate below `roundEndCursor x` is the tail of the salt /
message stream, and the rest is the Step 4(a).iii.B/C remainder, or, when the round ends inside
block `0`, the Step 4(a).iii.C zero remainder. -/
lemma pinnedBlock_roundEndBlock (hnd : NondegenerateRounds pSpec) {i x : pSpec.ChallengeIdx}
    (hx : (x.1 : ℕ) ≤ (i.1 : ℕ))
    (habs : ∀ u, roundEndBlock (U := U) (δ := δ) x * (SpongeSize.R U) ≤ u →
      u < roundEndBlock (U := U) (δ := δ) x * (SpongeSize.R U) + roundEndCursor (U := U)
        (δ := δ) x →
      AbsolutePosition (U := U) δ pSpec i u) :
    PinnedBlock (U := U) δ pSpec i (roundEndBlock (U := U) (δ := δ) x) := by
  by_cases hc : roundEndCursor (U := U) (pSpec := pSpec) (δ := δ) x = (SpongeSize.R U)
  · exact ⟨(SpongeSize.R U), le_rfl, fun u hu hu2 => habs u hu (by omega), Or.inl rfl⟩
  by_cases hb : roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) x = 0
  · have hb0 : roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) x * (SpongeSize.R U) = 0 := by
      rw [hb, Nat.zero_mul]
    refine ⟨(SpongeSize.R U), le_rfl, fun u hu hu2 => ?_, Or.inl rfl⟩
    rcases Nat.lt_or_ge u
        (roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) x * (SpongeSize.R U)
          + roundEndCursor (U := U) (pSpec := pSpec) (δ := δ) x) with h | h
    · exact habs u hu h
    · exact Or.inr (Or.inr ⟨x, hx, roundHasAbsorbBoundary_of_nondegenerate hnd x,
        hc, hb, by omega, by omega⟩)
  · exact ⟨roundEndCursor (U := U) (pSpec := pSpec) (δ := δ) x, roundEndCursor_le x, habs,
      Or.inr ⟨Nat.pos_of_ne_zero hb,
        Or.inl ⟨x, hx, roundHasAbsorbBoundary_of_nondegenerate hnd x, hc, rfl, rfl⟩⟩⟩

/-! ## 3. The walk -/

/-- **The schedule walk pins everything behind it.** Under `NondegenerateRounds`, `WalkPinsUpTo`
holds at every walk position up to verifier message round `i`. -/
theorem walkPos_pins (hnd : NondegenerateRounds pSpec) (i : pSpec.ChallengeIdx)
    (m : Fin (n + 1)) (hm : (m : ℕ) ≤ (i.1 : ℕ)) :
    WalkPinsUpTo (U := U) δ pSpec i (walkPos (U := U) (pSpec := pSpec) δ m) := by
  induction m using Fin.induction with
  | zero =>
      refine walkPinsUpTo_of_forall_lt fun u hu => Or.inl ?_
      rwa [walkUnitPos_walkPos_zero] at hu
  | succ m ih =>
      have hmi : (m : ℕ) < (i.1 : ℕ) := by
        have : ((m.succ : Fin (n + 1)) : ℕ) = (m : ℕ) + 1 := Fin.val_succ m
        omega
      have ihm : WalkPinsUpTo (U := U) δ pSpec i (walkPos (U := U) (pSpec := pSpec) δ m.castSucc) :=
        ih (by simp only [Fin.val_castSucc]; omega)
      cases hDir : pSpec.dir m with
      | P_to_V =>
          rw [walkPos_succ_proverMessage δ m hDir]
          refine walkPinsUpTo_absorbStepPos (hnd.proverMessageSize_ne_zero _) ihm fun u hu hu2 => ?_
          obtain ⟨x, hxi, hlast⟩ :=
            proverMessagesCovered_of_nondegenerate hnd i ⟨m, hDir⟩ (by simpa using hmi)
          have hws : roundProverMessageWindowStart (U := U) (pSpec := pSpec) (δ := δ) x
              = ((walkPos (U := U) (pSpec := pSpec) δ m.castSucc).1,
                (walkPos (U := U) (pSpec := pSpec) δ m.castSucc).2.1) := by
            rw [roundProverMessageWindowStart, hlast]
          have hstart : blockOffset (U := U) (pSpec := pSpec) (δ := δ) x * (SpongeSize.R U)
              + roundProverMessageCursor (U := U) (pSpec := pSpec) (δ := δ) x
              = walkUnitPos (U := U) (walkPos (U := U) (pSpec := pSpec) δ m.castSucc) := by
            rw [blockOffset, roundProverMessageCursor, hws, walkUnitPos]
          exact Or.inr (Or.inl ⟨x, hxi, ⟨m, hDir⟩, hlast, by simpa using hmi,
            by omega, by omega⟩)
      | V_to_P =>
          rw [walkPos_succ_verifierMessage δ m hDir]
          have hk : verifierMessageSize (⟨m, hDir⟩ : pSpec.ChallengeIdx) ≠ 0 :=
            hnd.verifierMessageSize_ne_zero _
          have hend : roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) ⟨m, hDir⟩
              = (walkPos (U := U) (pSpec := pSpec) δ m.castSucc).1 := rfl
          have hcur : roundEndCursor (U := U) (pSpec := pSpec) (δ := δ) ⟨m, hDir⟩
              = (walkPos (U := U) (pSpec := pSpec) δ m.castSucc).2.1 := rfl
          have hsq : roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) ⟨m, hDir⟩
              = (squeezeStepPos (U := U) (walkPos (U := U) (pSpec := pSpec) δ m.castSucc)
                  (verifierMessageSize (⟨m, hDir⟩ : pSpec.ChallengeIdx))).1 := by
            rw [roundSqueezeEndBlock, walkPos_succ_verifierMessage δ m hDir]
          have hunit := walkUnitPos_squeezeStepPos (U := U)
            (walkPos (U := U) (pSpec := pSpec) δ m.castSucc) hk
          refine ⟨fun b hb => ?_, fun u hu hu2 => absurd hu2 (by omega)⟩
          rcases Nat.lt_trichotomy b (walkPos (U := U) (pSpec := pSpec) δ m.castSucc).1 with h |
            h | h
          · exact ihm.1 b h
          · have hb' : b = roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) ⟨m, hDir⟩ := by omega
            subst hb'
            refine pinnedBlock_roundEndBlock hnd (by simpa using hmi.le) fun u hu hu2 => ?_
            exact ihm.2 u hu hu2
          · have hinner : b - (walkPos (U := U) (pSpec := pSpec) δ m.castSucc).1 - 1
                < roundSqueezeInnerCalls (U := U) (pSpec := pSpec) (δ := δ) ⟨m, hDir⟩ := by
              rw [roundSqueezeInnerCalls, roundSqueezeCalls, hsq, hend]
              omega
            exact ⟨0, Nat.zero_le _, fun u hu hu2 => absurd hu2 (by omega),
              Or.inr ⟨by omega, Or.inr ⟨rfl, ⟨m, hDir⟩, by simpa using hmi,
                b - (walkPos (U := U) (pSpec := pSpec) δ m.castSucc).1 - 1, hinner, by omega⟩⟩⟩

/-- **The schedule tiles every exact-fit chain.** Under `NondegenerateRounds`, the extraction's
checks tile every block of an exact-fit chain, for every salt length `δ`. -/
theorem schedulePinsChain_of_nondegenerate (hnd : NondegenerateRounds pSpec) (δ : ℕ)
    (i : pSpec.ChallengeIdx) : SchedulePinsChain (U := U) δ pSpec i := by
  rw [schedulePinsChain_iff_pinnedBlock]
  intro b hb
  obtain ⟨h1, h2⟩ := walkPos_pins (U := U) (δ := δ) hnd i i.1.castSucc le_rfl
  rcases Nat.lt_or_ge b (roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i) with h | h
  · exact h1 b h
  · have hb' : b = roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i := by
      rw [exactFitBlocks] at hb; omega
    subst hb'
    refine pinnedBlock_roundEndBlock hnd le_rfl fun u hu hu2 => h2 u hu ?_
    rw [walkUnitPos]
    exact hu2

end SchedulePins

/-! ## 4. Key determinacy -/

section KeyDeterminacy

open DSTraceStorage BadEventDS

variable {StmtIn : Type} [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec]
  {δ : Nat}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {tr : QueryLog (duplexSpongeOracle StmtIn U)}
  {trΔ : TraceNabla T_H T_P StmtIn U}

/-- **KEY DETERMINACY for the forward-first scan.** Under `NondegenerateRounds`, `¬E` and a
functional hash log, two states at which `backTrackFwd` returns the same output are equal. -/
theorem backTrackFwd_some_state_unique'
    (hnd : NondegenerateRounds pSpec) (hE : ¬ E tr) (hh : HashLogFunctional tr)
    {h_trΔ : trΔ.IsSubsetOfQueryLog tr} {s₁ s₂ : CanonicalSpongeState U} {d₁ d₂ : ℕ}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (h₁ : backTrackFwd (δ := δ) (pSpec := pSpec) tr trΔ h_trΔ s₁ d₁ = .some out)
    (h₂ : backTrackFwd (δ := δ) (pSpec := pSpec) tr trΔ h_trΔ s₂ d₂ = .some out) :
    s₁ = s₂ :=
  backTrackFwd_some_state_unique_of_schedulePinsChain hnd hE hh
    (schedulePinsChain_of_nondegenerate hnd δ out.roundIdx) h₁ h₂

end KeyDeterminacy

end DuplexSpongeFS.Hyb0Hyb1
