/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.GameReduction
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Backtrack

/-!
# The `Hyb_3` schedule arithmetic [CO25, Claim 5.24]

Pure `ℕ`-arithmetic mirror of the honest verifier's lazy duplex-sponge walk, and of the
block counts `BackTrack` compares chain lengths against.  Nothing here is monadic: the walk is
replayed by a three-component state machine `(perm-queries, absorbPos, squeezePos)`.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

/-! The operation pointer and round schedule below are the pure recurrence certified
by the source execution law. A hash call has its own index-zero budget; only
permutations advance the operation counter. -/
noncomputable section

section DuplexOpPos

/-- The rate pointer left by a lazy duplex operation.  From rate position `p`, processing `k`
units ends here: at a full rate (`p = R`) the state is permuted and the unit is processed at
position `0`, leaving the pointer at `1`; otherwise the unit is processed in place and the
pointer advances. -/
def duplexOpFinalPos (R : ℕ) : ℕ → ℕ → ℕ
  | p, 0     => p
  | p, k + 1 => if p = R then duplexOpFinalPos R 1 k else duplexOpFinalPos R (p + 1) k

@[simp] lemma duplexOpFinalPos_zero (R p : ℕ) : duplexOpFinalPos R p 0 = p := rfl

end DuplexOpPos

section TranscriptWalk

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U]

/-- The absorb step of the pure sponge schedule on `(queries so far, absorbPos, squeezePos)`:
absorbing `len` units fires the lazy boundary crossings from `absorbPos` and re-arms the squeeze
pointer at `R` — unless `len = 0`, in which case `DuplexSponge.absorb` returns the sponge
untouched and the whole triple is unchanged. -/
def absorbStep (st : ℕ × ℕ × ℕ) (len : ℕ) : ℕ × ℕ × ℕ :=
  (st.1 + duplexOpQueryCount (SpongeSize.R U) st.2.1 len,
    duplexOpFinalPos (SpongeSize.R U) st.2.1 len, if len = 0 then st.2.2 else (SpongeSize.R U))

omit [SpongeUnit U] in
/-- Absorbing nothing does not move the schedule at all. -/
@[simp] lemma absorbStep_zero (st : ℕ × ℕ × ℕ) : absorbStep (U := U) st 0 = st := by
  simp [absorbStep]

/-- The squeeze step of the pure sponge schedule: squeezing `len` units fires the lazy boundary
crossings from `squeezePos` and resets the absorb pointer to `0` — unless `len = 0`, in which
case `DuplexSponge.squeeze` returns the sponge untouched. -/
def squeezeStep (st : ℕ × ℕ × ℕ) (len : ℕ) : ℕ × ℕ × ℕ :=
  (st.1 + duplexOpQueryCount (SpongeSize.R U) st.2.2 len,
    (if len = 0 then st.2.1 else 0), duplexOpFinalPos (SpongeSize.R U) st.2.2 len)

/-- **The honest verifier's sponge schedule as a pure state machine**: the triple
`(permutation queries so far, absorbPos, squeezePos)` after the first `i` rounds, starting at
`start`.  Verifier message rounds squeeze, prover-message rounds absorb. -/
def scheduleState (start : ℕ × ℕ × ℕ) (i : Fin (n + 1)) : ℕ × ℕ × ℕ :=
  Fin.induction start
    (fun i ih =>
      match hDir : pSpec.dir i with
      | .V_to_P => squeezeStep (U := U) ih (verifierMessageSize (pSpec := pSpec) ⟨i, hDir⟩)
      | .P_to_V => absorbStep (U := U) ih (proverMessageSize (pSpec := pSpec) ⟨i, hDir⟩))
    i

omit [SpongeUnit U] in
@[simp] lemma scheduleState_zero (start : ℕ × ℕ × ℕ) :
    scheduleState (pSpec := pSpec) (U := U) start 0 = start := by
  rw [scheduleState]
  simp only [Fin.induction_zero]

omit [SpongeUnit U] in
/-- A verifier message round squeezes. -/
lemma scheduleState_succ_verifierMessage (start : ℕ × ℕ × ℕ) (i : Fin n)
    (hDir : pSpec.dir i = .V_to_P) :
    scheduleState (pSpec := pSpec) (U := U) start i.succ
      = squeezeStep (U := U) (scheduleState (pSpec := pSpec) (U := U) start i.castSucc)
          (verifierMessageSize (pSpec := pSpec) ⟨i, hDir⟩) := by
  rw [scheduleState]
  simp only [Fin.induction_succ]
  rw [← scheduleState]
  split
  · rfl
  · next h => exact absurd h (by rw [hDir]; simp)

omit [SpongeUnit U] in
/-- A prover-message round absorbs. -/
lemma scheduleState_succ_proverMessage (start : ℕ × ℕ × ℕ) (i : Fin n)
    (hDir : pSpec.dir i = .P_to_V) :
    scheduleState (pSpec := pSpec) (U := U) start i.succ
      = absorbStep (U := U) (scheduleState (pSpec := pSpec) (U := U) start i.castSucc)
          (proverMessageSize (pSpec := pSpec) ⟨i, hDir⟩) := by
  rw [scheduleState]
  simp only [Fin.induction_succ]
  rw [← scheduleState]
  split
  · next h => exact absurd h (by rw [hDir]; simp)
  · rfl

end TranscriptWalk

end

/-! ## 1. `ℕ`-only closed forms for the `ℚ`-`Nat.ceil` block counts -/

section BlockCountDiv

variable {n : ℕ} (pSpec : ProtocolSpec n) {U : Type} [SpongeSize U]

/-- `L_V(i) = ⌈verifierMessageSize i / R⌉` as a `ℕ` division. -/
lemma numPermQueriesVerifierMessage_eq_div [HasVerifierMessageSize pSpec] (i : pSpec.ChallengeIdx) :
    pSpec.numPermQueriesVerifierMessage (U := U) i =
      (verifierMessageSize i + (SpongeSize.R U) - 1) / (SpongeSize.R U) :=
  natCeil_ratCast_div_eq _ (SpongeSize.R U) (SpongeSize.R_pos U)

end BlockCountDiv

/-! ## 2. The rate pointer left by one lazy-duplex operation -/

section FinalPos

/-- One-step unfolding of `duplexOpFinalPos`. -/
lemma duplexOpFinalPos_succ (R p k : ℕ) :
    duplexOpFinalPos R p (k + 1) =
      if p = R then duplexOpFinalPos R 1 k else duplexOpFinalPos R (p + 1) k := rfl

/-- **Exact bookkeeping identity for the lazy duplex**: the units processed are accounted for
by the pointer advance plus `R` units per permutation query. -/
lemma duplexOpFinalPos_add_mul_queryCount (R : ℕ) (hR : 0 < R) :
    ∀ (k p : ℕ), p ≤ R →
      duplexOpFinalPos R p k + R * duplexOpQueryCount R p k = p + k := by
  intro k
  induction k with
  | zero => intro p _; simp
  | succ k ih =>
      intro p hp
      rw [duplexOpFinalPos_succ, duplexOpQueryCount]
      by_cases h : p = R
      · rw [ite_eq_left h, ite_eq_left h, Nat.mul_add, Nat.mul_one]
        have := ih 1 hR
        omega
      · rw [ite_eq_right h, ite_eq_right h]
        have := ih (p + 1) (by omega)
        omega

/-- One-step unfolding of `duplexOpQueryCount`. -/
lemma duplexOpQueryCount_succ (R p k : ℕ) :
    duplexOpQueryCount R p (k + 1) =
      if p = R then 1 + duplexOpQueryCount R 1 k else duplexOpQueryCount R (p + 1) k := rfl

end FinalPos

/-! ## 3. The pure schedule of the honest verifier's walk

`ProtocolSpec.Messages.deriveTranscriptDSFS` runs

  `DuplexSponge.start 𝕩` → `DuplexSponge.absorb salt` → per round, `absorb` a prover message or
  `squeeze` a verifier message,

on the *lazy* duplex of `ArkLib.Data.Hash.DuplexSponge`.  The state machine below replays
exactly that schedule on the triple `(perm-queries so far, absorbPos, squeezePos)`. -/

section Schedule

variable {n : ℕ} {pSpec : ProtocolSpec n} {U : Type} [SpongeSize U]

/-- The schedule state left by `DuplexSponge.start 𝕩` followed by `DuplexSponge.absorb τ` for a
salt `τ` of `δ` units: `start` leaves `(0, absorbPos := 0, squeezePos := R)` and makes no
*permutation* query (its single query is the hash query `h(𝕩)`).  This is exactly the anchor
triple of the source verifier walk. -/
def initialScheduleState (δ : ℕ) : ℕ × ℕ × ℕ :=
  (duplexOpQueryCount (SpongeSize.R U) 0 δ, duplexOpFinalPos (SpongeSize.R U) 0 δ, (SpongeSize.R U))

variable [hMsg : HasProverMessageSize pSpec] [hVMsg : HasVerifierMessageSize pSpec]

/-- `(perm-queries so far, absorbPos, squeezePos)` after the honest verifier has processed the
first `i` rounds, starting from the state `start` left by the salt absorb.

This is `scheduleState` with the `Codec pSpec U` requirement weakened to the
two size classes it actually uses, so that small concrete protocols can be exhibited without
building a codec; `scheduleStateOfSizes_eq_scheduleState` says the two agree on the nose. -/
def scheduleStateOfSizes (start : ℕ × ℕ × ℕ) (i : Fin (n + 1)) : ℕ × ℕ × ℕ :=
  Fin.induction start
    (fun i ih =>
      match hDir : pSpec.dir i with
      | .V_to_P => squeezeStep (U := U) ih (verifierMessageSize (⟨i, hDir⟩ : pSpec.ChallengeIdx))
      | .P_to_V => absorbStep (U := U) ih (proverMessageSize (⟨i, hDir⟩ : pSpec.MessageIdx)))
    i

@[simp] lemma scheduleStateOfSizes_zero (start : ℕ × ℕ × ℕ) :
    scheduleStateOfSizes (U := U) (pSpec := pSpec) start 0 = start := rfl

/-- Unfold `scheduleStateOfSizes` at a prover-message round: one lazy absorb of
`proverMessageSize i` units. -/
lemma scheduleStateOfSizes_succ_proverMessage (start : ℕ × ℕ × ℕ) (i : Fin n)
    (hDir : pSpec.dir i = .P_to_V) :
    scheduleStateOfSizes (U := U) (pSpec := pSpec) start i.succ =
      absorbStep (U := U) (scheduleStateOfSizes (U := U) (pSpec := pSpec) start i.castSucc)
        (proverMessageSize (⟨i, hDir⟩ : pSpec.MessageIdx)) := by
  conv_lhs => rw [scheduleStateOfSizes]
  rw [Fin.induction_succ]
  split
  case _ h => exact absurd (h.symm.trans hDir) (by simp)
  case _ h => rfl

/-- Unfold `scheduleStateOfSizes` at a verifier message round: one lazy squeeze of
`verifierMessageSize i` units. -/
lemma scheduleStateOfSizes_succ_verifierMessage (start : ℕ × ℕ × ℕ) (i : Fin n)
    (hDir : pSpec.dir i = .V_to_P) :
    scheduleStateOfSizes (U := U) (pSpec := pSpec) start i.succ =
      squeezeStep (U := U) (scheduleStateOfSizes (U := U) (pSpec := pSpec) start i.castSucc)
        (verifierMessageSize (⟨i, hDir⟩ : pSpec.ChallengeIdx)) := by
  conv_lhs => rw [scheduleStateOfSizes]
  rw [Fin.induction_succ]
  split
  case _ h => rfl
  case _ h => exact absurd (h.symm.trans hDir) (by simp)

omit hMsg hVMsg in
/-- The size-only schedule is `scheduleState`: whenever a codec is available,
the two state machines are definitionally the same. -/
lemma scheduleStateOfSizes_eq_scheduleState [SpongeUnit U] [codec : Codec pSpec U]
    (start : ℕ × ℕ × ℕ) (i : Fin (n + 1)) :
    scheduleStateOfSizes (U := U) (pSpec := pSpec)
        (hMsg := codec.toHasProverMessageSize) (hVMsg := codec.toHasVerifierMessageSize) start i
      = scheduleState (pSpec := pSpec) (U := U) start i := rfl

end Schedule

/-! ## 4. The legacy `BlockOffset`, and its plain-sum form -/

/-! ## 5. The `(blockIdx, absorbCursor, squeezeCursor)` presentation

The same walk, written with `/` and `%` instead of the recursive `duplexOpQueryCount` /
`duplexOpFinalPos`.  This is the shape the corrected `BlockOffset` analysis is stated in: a unit
entered at cursor `c` from block `b` sits at block `b + (c + t) / R`, rate position
`(c + t) % R`.  `walkPos_eq_scheduleStateOfSizes` certifies it against the source walk’s
already-verified `scheduleState`. -/

section CursorForm

variable {R : ℕ}

/-- Cursor form of the final rate pointer, for a nonempty operation. -/
lemma duplexOpFinalPos_eq_mod (hR : 0 < R) (k p : ℕ) (hp : p ≤ R) (hk : 0 < k) :
    duplexOpFinalPos R p k = (p + k - 1) % R + 1 := by
  have hbook := duplexOpFinalPos_add_mul_queryCount R hR k p hp
  have : NeZero R := ⟨by omega⟩
  rw [duplexOpQueryCount_eq_div R k p hp, show k + p - 1 = p + k - 1 by omega] at hbook
  have hdm := Nat.div_add_mod (p + k - 1) R
  generalize R * ((p + k - 1) / R) = X at hbook hdm
  omega

end CursorForm

/-- The rate pointer never leaves the window `[0, R]`. -/
lemma duplexOpFinalPos_le (R : ℕ) (hR : 0 < R) :
    ∀ (k p : ℕ), p ≤ R → duplexOpFinalPos R p k ≤ R := by
  intro k p hp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hp
  · rw [duplexOpFinalPos_eq_mod hR k p hp hk]
    exact Nat.succ_le_of_lt (Nat.mod_lt _ hR)

section CursorAgreement

variable {n : ℕ} {pSpec : ProtocolSpec n} {U : Type} [SpongeSize U]

/-- `absorbStep` is the cursor-form absorb. -/
lemma absorbStep_eq_backtrack (st : ℕ × ℕ × ℕ) (k : ℕ) (hst : st.2.1 ≤ (SpongeSize.R U)) :
    absorbStep (U := U) st k = Backtrack.absorbStepPos (U := U) st k := by
  have hR : 0 < (SpongeSize.R U) := (SpongeSize.R_pos U)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [absorbStep, Backtrack.absorbStepPos]
  · rw [absorbStep, Backtrack.absorbStepPos, ite_eq_right (by omega), ite_eq_right (by omega),
      duplexOpQueryCount_eq_div (SpongeSize.R U) k st.2.1 hst,
      duplexOpFinalPos_eq_mod hR k st.2.1 hst hk]
    have : k + st.2.1 - 1 = st.2.1 + k - 1 := by omega
    rw [this]

/-- `squeezeStep` is the cursor-form squeeze. -/
lemma squeezeStep_eq_backtrack (st : ℕ × ℕ × ℕ) (k : ℕ) (hst : st.2.2 ≤ (SpongeSize.R U)) :
    squeezeStep (U := U) st k = Backtrack.squeezeStepPos (U := U) st k := by
  have hR : 0 < (SpongeSize.R U) := (SpongeSize.R_pos U)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [squeezeStep, Backtrack.squeezeStepPos]
  · rw [squeezeStep, Backtrack.squeezeStepPos, ite_eq_right (by omega), ite_eq_right (by omega),
      duplexOpQueryCount_eq_div (SpongeSize.R U) k st.2.2 hst,
      duplexOpFinalPos_eq_mod hR k st.2.2 hst hk]
    have : k + st.2.2 - 1 = st.2.2 + k - 1 := by omega
    rw [this]

/-- Both cursors of an absorb stay in `[0, R]`.  An empty absorb leaves the squeeze cursor where
it was, so the squeeze-cursor bound is needed as a hypothesis. -/
lemma absorbStep_cursors_le (st : ℕ × ℕ × ℕ) (k : ℕ) (hst1 : st.2.1 ≤ (SpongeSize.R U))
    (hst2 : st.2.2 ≤ (SpongeSize.R U)) :
    (absorbStep (U := U) st k).2.1 ≤ (SpongeSize.R U) ∧ (absorbStep (U := U) st k).2.2 ≤
      (SpongeSize.R U) := by
  refine ⟨duplexOpFinalPos_le (SpongeSize.R U) (SpongeSize.R_pos U) k st.2.1 hst1, ?_⟩
  rw [absorbStep]
  by_cases h : k = 0
  · simpa [h] using hst2
  · simp [h]

/-- Both cursors of a squeeze stay in `[0, R]`. -/
lemma squeezeStep_cursors_le (st : ℕ × ℕ × ℕ) (k : ℕ) (hst1 : st.2.1 ≤ (SpongeSize.R U))
    (hst2 : st.2.2 ≤ (SpongeSize.R U)) :
    (squeezeStep (U := U) st k).2.1 ≤ (SpongeSize.R U) ∧ (squeezeStep (U := U) st k).2.2 ≤
      (SpongeSize.R U) := by
  refine ⟨?_, duplexOpFinalPos_le (SpongeSize.R U) (SpongeSize.R_pos U) k st.2.2 hst2⟩
  rw [squeezeStep]
  by_cases h : k = 0
  · simpa [h] using hst1
  · simp [h]

variable [hMsg : HasProverMessageSize pSpec] [hVMsg : HasVerifierMessageSize pSpec]

/-- Along the whole schedule both rate cursors stay in `[0, R]`. -/
lemma scheduleStateOfSizes_cursors_le (δ : ℕ) (i : Fin (n + 1)) :
    (scheduleStateOfSizes (U := U) (pSpec := pSpec) (initialScheduleState (U := U) δ) i).2.1 ≤
      (SpongeSize.R U)
      ∧ (scheduleStateOfSizes (U := U) (pSpec := pSpec) (initialScheduleState (U := U) δ) i).2.2
          ≤ (SpongeSize.R U) := by
  induction i using Fin.induction with
  | zero =>
      refine ⟨?_, le_rfl⟩
      exact duplexOpFinalPos_le (SpongeSize.R U) (SpongeSize.R_pos U) δ 0 (Nat.zero_le _)
  | succ i ih =>
      rcases hDir : pSpec.dir i with h | h
      · rw [scheduleStateOfSizes_succ_proverMessage (hDir := hDir)]
        exact absorbStep_cursors_le _ _ ih.1 ih.2
      · rw [scheduleStateOfSizes_succ_verifierMessage (hDir := hDir)]
        exact squeezeStep_cursors_le _ _ ih.1 ih.2

/-- **The cursor machine is the verified walk.** `Backtrack.walkPos`, the block index and
the two `%`-cursors, agrees componentwise with `scheduleState` run from the post-salt anchor.  In
particular the block index `(Backtrack.walkPos δ i).1` *is* the number of permutation queries the
honest verifier has made after `i` rounds. -/
theorem walkPos_eq_scheduleStateOfSizes (δ : ℕ) (i : Fin (n + 1)) :
    Backtrack.walkPos (U := U) (pSpec := pSpec) δ i
      = scheduleStateOfSizes (U := U) (pSpec := pSpec) (initialScheduleState (U := U) δ) i := by
  induction i using Fin.induction with
  | zero =>
      rw [Backtrack.walkPos_zero, scheduleStateOfSizes_zero, initialScheduleState]
      rcases Nat.eq_zero_or_pos δ with rfl | hδ
      · simp [Backtrack.absorbStepPos]
      · rw [Backtrack.absorbStepPos, ite_eq_right (by omega),
          duplexOpQueryCount_eq_div (SpongeSize.R U) δ 0 (Nat.zero_le _),
          duplexOpFinalPos_eq_mod (SpongeSize.R_pos U) δ 0 (Nat.zero_le _) hδ]
        simp
  | succ i ih =>
      have hb := scheduleStateOfSizes_cursors_le (U := U) (pSpec := pSpec) δ i.castSucc
      rcases hDir : pSpec.dir i with h | h
      · rw [Backtrack.walkPos_succ_proverMessage (hDir := hDir),
          scheduleStateOfSizes_succ_proverMessage (hDir := hDir), ih,
          absorbStep_eq_backtrack _ _ hb.1]
      · rw [Backtrack.walkPos_succ_verifierMessage (hDir := hDir),
          scheduleStateOfSizes_succ_verifierMessage (hDir := hDir), ih,
          squeezeStep_eq_backtrack _ _ hb.2]

end CursorAgreement

/-! ## 6. `exactFitBlocks` as a round-indexed block count

`Bounds/GameReduction` already has `roundBlocks` (the paper's per-round block count) and
`transcriptPermBound` (their partial sum).  The theorem below identifies `BackTrack`'s exact-fit
target with `L_δ` plus that partial sum, which turns every statement about `exactFitBlocks` into
a statement about a round-boundary recursion. -/

section BlockCount

variable {n : ℕ} {pSpec : ProtocolSpec n}

/-- The `Backtrack` message index list before `i`, spelled out. -/
lemma proverMessageIdxListBefore_eq (i : pSpec.ChallengeIdx) :
    Backtrack.proverMessageIdxListBefore (pSpec := pSpec) i
      = ((List.finRange n).filterMap fun j =>
          if h : pSpec.dir j = .P_to_V then some (⟨j, h⟩ : pSpec.MessageIdx) else none).filter
          (fun j => decide (j.1.1 < i.1.1)) := rfl

end BlockCount

/-! ## 7. One-round cost lemmas -/

/-! ## 8. The exact size of the gap, without the ordering hypothesis

With a block-aligned salt and block-aligned payloads — but no assumption on the *order* of the
rounds — the honest walk still tracks `BlockOffset`, up to a shortfall equal to the number of
*nonempty prover-message rounds entered at `absorbPos = 0`*, i.e. the number of absorb runs that
follow a squeeze run. -/

/-! ## 9. The bug, and its repair, on three concrete protocols

`BackTrack` [CO25, §5.2 Step 4(a)iii.D] accepts a candidate chain for verifier message round `i`
exactly when the chain length `m_k + 1` equals `exactFitBlocks i`.  For the honest `Hyb_3` walk that
chain length is `(scheduleStateOfSizes (U := U) (initialScheduleState (U := U) δ) i.castSucc).1 +
  1`.

Against the **legacy** offset `BlockOffset(i) + L_P(i)` the identity fails in two independent
ways — a misaligned salt, and an absorb run that follows a squeeze run, which no divisibility
hypothesis can repair.  Against the **corrected** `Backtrack.exactFitBlocks` it holds on the nose
in every one of these instances. -/

namespace Counterexample

/-- Minimal sponge for the counterexamples: rate `R = 2`, width `N = 3`, capacity `C = 1`. -/
@[reducible] def spongeSize2 {U : Type} : SpongeSize U where
  N := 3
  R := 2
  R_lt_N := by omega
  neZero_R := ⟨by omega⟩

attribute [local instance] spongeSize2

/-! ### 9a. Misaligned salt (`R ∤ δ`) -/

/-! ### 9b. Alternation: an absorb run that follows a squeeze run -/

/-! ### 9c. A four-round instance with unaligned sizes -/

end Counterexample

end DuplexSpongeFS.KeyLemma
