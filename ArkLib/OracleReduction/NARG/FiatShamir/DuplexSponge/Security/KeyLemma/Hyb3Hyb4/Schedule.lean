/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Backtrack
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Nondegeneracy

/-!
# Chain lengths at which a round fires [CO25, Claim 5.24]

BackTrack fires round `i` at chain length `roundEndBlock i + 1`. The `j`-th permutation
query of the honest walk is at chain block `j`: every permutation query advances this
index by one, and the other operations leave it unchanged. Thus the no-firing side
condition reduces to excluding the round-end blocks.

The round-end blocks are strictly increasing along verifier-message rounds. The
preceding salt absorb or nonempty prover message arms the squeeze cursor at `R`;
a nonempty verifier message therefore causes at least one permutation query, and
later operations never decrease the block index. These cursor and monotonicity laws
supply the no-firing hypothesis of `HonestChain.memoRun_perm_absorb_of_honestChain`.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.Backtrack

variable {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec]
  {δ : Nat}

/-! ## 1. The squeeze cursor at the start of a verifier message round -/

omit [SpongeUnit U] in
/-- An absorb leaves the squeeze cursor at `R` whenever it started there — whether or not it
was empty.  (A non-empty absorb sets it to `R` outright; an empty one is a no-op:
`absorb s [] = s`.) -/
lemma absorbStepPos_squeezeCursor_of_eq (p : ℕ × ℕ × ℕ) (k : ℕ) (h : p.2.2 = (SpongeSize.R U)) :
    (absorbStepPos (U := U) p k).2.2 = (SpongeSize.R U) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, absorbStepPos_zero]; exact h
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [absorbStepPos_succ]

omit [SpongeUnit U] in
/-- A non-empty squeeze advances the block index by its permutation-call count. -/
lemma squeezeStepPos_fst_of_ne (p : ℕ × ℕ × ℕ) {k : ℕ} (hk : k ≠ 0) :
    (squeezeStepPos (U := U) p k).1 = p.1 + (p.2.2 + k - 1) / (SpongeSize.R U) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [squeezeStepPos_succ]
  simp

omit [SpongeUnit U] in
/-- **The squeeze cursor is `R` at the start of every verifier message round.**  For round `0` this
is the state `DuplexSponge.start` leaves (the salt absorb preserves it, empty or not); for a later
round it is because the preceding round is a *non-empty* prover message, and `absorb` arms the
next squeeze. -/
lemma walkPos_squeezeCursor_eq_rate (h : NondegenerateRounds pSpec) (i : pSpec.ChallengeIdx) :
    (walkPos (U := U) (pSpec := pSpec) δ i.1.castSucc).2.2 = (SpongeSize.R U) := by
  rcases hi : (i.1 : ℕ) with _ | k
  · have hz : i.1.castSucc = (0 : Fin (n + 1)) := by
      apply Fin.ext; simpa using hi
    rw [hz, walkPos_zero]
    exact absorbStepPos_squeezeCursor_of_eq _ _ rfl
  · have hkn : k < n := by omega
    have hsucc : i.1.castSucc = (⟨k, hkn⟩ : Fin n).succ := by
      apply Fin.ext; simpa using hi
    have hdir : pSpec.dir ⟨k, hkn⟩ = .P_to_V :=
      h.dir_pred_eq_P_to_V i.2 hi hkn
    rw [hsucc, walkPos_succ_proverMessage (pSpec := pSpec) δ ⟨k, hkn⟩ hdir]
    exact absorbStepPos_squeezeCursor _ (h.proverMessageSize_ne_zero _)

/-! ## 2. `roundEndBlock` is strictly increasing -/

omit [SpongeUnit U] in
/-- **A verifier message round makes at least one permutation call.**  Its squeeze starts at cursor
`R`
(§1) and its verifier message is non-empty, so the very first unit forces a permutation. -/
lemma roundEndBlock_lt_roundSqueezeEndBlock (h : NondegenerateRounds pSpec)
    (i : pSpec.ChallengeIdx) :
    roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i
      < roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) i := by
  have hR : 0 < (SpongeSize.R U) := (SpongeSize.R_pos U)
  have hcS := walkPos_squeezeCursor_eq_rate (U := U) (δ := δ) h i
  have hk : verifierMessageSize i ≠ 0 := h.verifierMessageSize_ne_zero i
  rw [roundSqueezeEndBlock, roundEndBlock,
    walkPos_succ_verifierMessage (pSpec := pSpec) δ i.1 i.2, squeezeStepPos_fst_of_ne _ hk, hcS]
  refine Nat.lt_add_of_pos_right (Nat.div_pos ?_ hR)
  have := Nat.one_le_iff_ne_zero.mpr hk
  omega

omit [SpongeUnit U] in
/-- The block index reached after round `i`'s squeeze is at most the block index at which any
later verifier message round ends. -/
lemma roundSqueezeEndBlock_le_roundEndBlock {i i' : pSpec.ChallengeIdx}
    (hlt : (i.1 : ℕ) < (i'.1 : ℕ)) :
    roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) i
      ≤ roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i' := by
  refine walkPos_fst_mono (pSpec := pSpec) δ ?_
  simpa using hlt

omit [SpongeUnit U] in
/-- **Strict monotonicity of the round-end block.**  This is the fact that makes the exact-fit
test unambiguous: distinct verifier message rounds fire at distinct chain lengths. -/
theorem roundEndBlock_strictMono (h : NondegenerateRounds pSpec) {i i' : pSpec.ChallengeIdx}
    (hlt : (i.1 : ℕ) < (i'.1 : ℕ)) :
    roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i < roundEndBlock (U := U) (pSpec := pSpec)
      (δ := δ) i' :=
  lt_of_lt_of_le (roundEndBlock_lt_roundSqueezeEndBlock (δ := δ) h i)
    (roundSqueezeEndBlock_le_roundEndBlock (δ := δ) hlt)

/-! ## 3. The `hno` side condition -/

omit [SpongeUnit U] in
/-- **`hno`, reduced to an order fact.**  `BackTrack` reports round `i'` exactly at chain length
`roundEndBlock i' + 1`, so "no round fires at chain length `j + 1`" is literally "`j` is not a
round-end block". -/
theorem exactFitBlocks_ne_succ_iff (j : ℕ) :
    (∀ i' ∈ verifierMessageIdxList (pSpec := pSpec),
        exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) i' ≠ j + 1)
      ↔ ∀ i' ∈ verifierMessageIdxList (pSpec := pSpec),
          roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i' ≠ j := by
  constructor <;> intro hh i' hi'
  · exact fun hcon => hh i' hi' (by rw [exactFitBlocks, hcon])
  · exact fun hcon => hh i' hi' (Nat.succ_injective hcon)

omit [SpongeUnit U] in
/-- **The criterion the walk supplies at every non-firing query.**  A query position `j` that
lies strictly past round `i`'s end and strictly before every later round's end is not a
round-end block, so no round fires there.

The honest walk meets this at every permutation call other than a verifier message round's first:
the calls of round `i`'s squeeze after the first sit in `(roundEndBlock i, roundSqueezeEndBlock i)`,
and the calls of the following prover absorbs sit in
`[roundSqueezeEndBlock i, roundEndBlock i')` for the next verifier message round `i'`. -/
theorem roundEndBlock_ne_of_gt_of_lt (h : NondegenerateRounds pSpec) {j : ℕ}
    {i : pSpec.ChallengeIdx} (hlo : roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i < j)
    (hhi : ∀ i' : pSpec.ChallengeIdx, (i.1 : ℕ) < (i'.1 : ℕ) →
      j < roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i') :
    ∀ i' : pSpec.ChallengeIdx, roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i' ≠ j := by
  intro i'
  rcases lt_trichotomy ((i'.1 : ℕ)) ((i.1 : ℕ)) with hc | hc | hc
  · exact Nat.ne_of_lt (lt_trans (roundEndBlock_strictMono (δ := δ) h hc) hlo)
  · exact Nat.ne_of_lt (by rw [show i' = i from Subtype.ext (Fin.ext hc)]; exact hlo)
  · exact Nat.ne_of_gt (hhi i' hc)

omit [SpongeUnit U] in
/-- **`hno` at a non-firing query**, in exactly the form
`HonestChain.memoRun_perm_absorb_of_honestChain` takes it (`rem.length` is the chain length
before the query, i.e. the block index `j`). -/
theorem hno_of_gt_of_lt (h : NondegenerateRounds pSpec) {j : ℕ} {i : pSpec.ChallengeIdx}
    (hlo : roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i < j)
    (hhi : ∀ i' : pSpec.ChallengeIdx, (i.1 : ℕ) < (i'.1 : ℕ) →
      j < roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i') :
    ∀ i' ∈ verifierMessageIdxList (pSpec := pSpec),
      exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) i' ≠ j + 1 :=
  (exactFitBlocks_ne_succ_iff (pSpec := pSpec) (δ := δ) j).mpr
    fun i' _ => roundEndBlock_ne_of_gt_of_lt (δ := δ) h hlo hhi i'

/-! ## 4. The round-`i` prover-message window, exactly

Under `NondegenerateRounds` the prover message the parse assembles for verifier message round `i` is
absorbed by the round *immediately* before `i`, so the walk carries the cursor from
`(blockOffset i, roundProverMessageCursor i)` to `(roundEndBlock i, roundEndCursor i)` by absorbing
exactly `proverMessageSize j` units and nothing else.  That pins the window's extent, which is the
arithmetic core of `RoundExactFit.assemble` / `RoundPassesThrough.assemble`. -/

omit [SpongeUnit U] in
/-- **The window's extent.**  From the prover message's start cursor to the round's end cursor is
exactly `proverMessageSize j` units.  (Both `hlast` and `hji` hold under `NondegenerateRounds`: the
round before a verifier message is a prover message, and it is therefore the last prover message
before it.) -/
theorem roundProverMessage_window_units (i : pSpec.ChallengeIdx) {j : pSpec.MessageIdx}
    (hlast : lastProverMessageBefore? (pSpec := pSpec) i = some j)
    (hji : (j.1 : ℕ) + 1 = (i.1 : ℕ)) (hne : proverMessageSize j ≠ 0) :
    (roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i - blockOffset (U := U) (pSpec := pSpec)
      (δ := δ) i)
          * (SpongeSize.R U) + roundEndCursor (U := U) (pSpec := pSpec) (δ := δ) i
        = roundProverMessageCursor (U := U) (pSpec := pSpec) (δ := δ) i + proverMessageSize j
      ∧ blockOffset (U := U) (pSpec := pSpec) (δ := δ) i
          ≤ roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i := by
  have hR : 0 < (SpongeSize.R U) := (SpongeSize.R_pos U)
  have hstart : roundProverMessageWindowStart (U := U) (pSpec := pSpec) (δ := δ) i
      = ((walkPos (U := U) (pSpec := pSpec) δ j.1.castSucc).1,
        (walkPos (U := U) (pSpec := pSpec) δ j.1.castSucc).2.1) := by
    rw [roundProverMessageWindowStart, hlast]
  have hsucc : i.1.castSucc = j.1.succ := by
    apply Fin.ext; simpa using hji.symm
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hend : walkPos (U := U) (pSpec := pSpec) δ i.1.castSucc
      = (((walkPos (U := U) (pSpec := pSpec) δ j.1.castSucc).1
            + ((walkPos (U := U) (pSpec := pSpec) δ j.1.castSucc).2.1 + k') / (SpongeSize.R U),
          ((walkPos (U := U) (pSpec := pSpec) δ j.1.castSucc).2.1 + k') % (SpongeSize.R U) + 1,
          (SpongeSize.R U))) := by
    rw [hsucc, walkPos_succ_proverMessage (pSpec := pSpec) δ j.1 j.2, hk', absorbStepPos_succ]
  refine ⟨?_, ?_⟩
  · rw [roundEndBlock, roundEndCursor, blockOffset, roundProverMessageCursor, hstart, hend, hk']
    simp only [Nat.add_sub_cancel_left]
    have hdm : ((walkPos (U := U) (pSpec := pSpec) δ j.1.castSucc).2.1 + k') / (SpongeSize.R U)
          * (SpongeSize.R U)
        + ((walkPos (U := U) (pSpec := pSpec) δ j.1.castSucc).2.1 + k') % (SpongeSize.R U)
      = (walkPos (U := U) (pSpec := pSpec) δ j.1.castSucc).2.1 + k' := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    rw [← Nat.add_assoc, hdm, Nat.add_assoc]
  · rw [roundEndBlock, blockOffset, hstart, hend]
    exact Nat.le_add_right _ _

omit [SpongeUnit U] in
/-- The round's end cursor never exceeds the rate. -/
theorem roundEndCursor_le (i : pSpec.ChallengeIdx) :
    roundEndCursor (U := U) (pSpec := pSpec) (δ := δ) i ≤ (SpongeSize.R U) :=
  walkPos_absorbCursor_le (pSpec := pSpec) δ _

/-! ## 5. The `assemble` obligation, discharged

`RoundExactFit.assemble` and `RoundPassesThrough.assemble` are LENGTH conditions: the round-`i`
message window must hold at least `ℓ_P(i)` units.  §4 pins the window's extent, so this is now
pure arithmetic — and it needs only `exactFitBlocks i ≤ inputs.length`, which both structures
supply (`exactFit` as an equality, `guard` as the inequality). -/

section Assemble

omit [SpongeUnit U] in
/-- **`assemble`, for both round structures.**  As soon as the chain is long enough to reach
round `i`'s end block, the round-`i` message window holds its full `ℓ_P(i)` units: the window
runs from cursor `roundProverMessageCursor i` in block `blockOffset i` to cursor `roundEndCursor i`
in block `roundEndBlock i`, and one whole further block is available because
`exactFitBlocks i = roundEndBlock i + 1`. -/
theorem assemble_of_exactFitBlocks_le (i : pSpec.ChallengeIdx) {j : pSpec.MessageIdx}
    (hlast : lastProverMessageBefore? (pSpec := pSpec) i = some j)
    (hji : (j.1 : ℕ) + 1 = (i.1 : ℕ)) (hne : proverMessageSize j ≠ 0)
    (inputs : List (CanonicalSpongeState U))
    (hlen : exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) i ≤ inputs.length) :
    proverMessageSize j ≤ (chainProverMessageWindowUnits (U := U) inputs
      (blockOffset (U := U) (pSpec := pSpec) (δ := δ) i)
      (roundProverMessageCursor (U := U) (pSpec := pSpec) (δ := δ) i) (proverMessageSize
        j)).length := by
  obtain ⟨hwin, hble⟩ := roundProverMessage_window_units (U := U) (δ := δ) i hlast hji hne
  have hcur := roundEndCursor_le (U := U) (pSpec := pSpec) (δ := δ) i
  rw [chainProverMessageWindowUnits_length]
  refine le_min le_rfl ?_
  have hstep : (roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i
        - blockOffset (U := U) (pSpec := pSpec) (δ := δ) i) + 1
      ≤ inputs.length - blockOffset (U := U) (pSpec := pSpec) (δ := δ) i := by
    rw [exactFitBlocks] at hlen
    omega
  have hmul : ((roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i
        - blockOffset (U := U) (pSpec := pSpec) (δ := δ) i) + 1) * (SpongeSize.R U)
      ≤ (inputs.length - blockOffset (U := U) (pSpec := pSpec) (δ := δ) i) * (SpongeSize.R U) :=
    Nat.mul_le_mul_right _ hstep
  rw [Nat.succ_mul] at hmul
  omega

end Assemble

/-! ## 6. Which chain lengths an absorb epoch passes through

Three facts the stack-level round induction needs, all reducing to `walkPos_fst_mono`: the walk
absorbs the salt before round `0`, so every round ends at or after the salt's last block; and a
prover message's absorb moves the walk through a range of block indices that no verifier message
round's exact-fit count meets. -/

section Salt

omit [SpongeUnit U] in
/-- **Step 3's length side condition.**  `BacktrackSequence.constructCandidateSalt` slices the
first `δ` rate units off a chain of `m_k + 1 = roundEndBlock i + 1` states, and needs
`δ ≤ (m_k + 1) · r`.  The salt was absorbed before round `0`, so the walk had already reached
block `⌊(δ − 1)/r⌋` by then, and every round ends at or after that. -/
lemma salt_le_roundEndBlock_succ_mul (i : pSpec.ChallengeIdx) :
    δ ≤ (roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i + 1) * (SpongeSize.R U) := by
  have hR : 0 < (SpongeSize.R U) := (SpongeSize.R_pos U)
  rcases Nat.eq_zero_or_pos δ with hδ | hδ
  · rw [hδ]; exact Nat.zero_le _
  have h0 : (walkPos (U := U) (pSpec := pSpec) δ 0).1 = (δ - 1) / (SpongeSize.R U) := by
    rw [walkPos_zero, absorbStepPos, ite_eq_right hδ.ne']
    simp
  have hmono : (walkPos (U := U) (pSpec := pSpec) δ 0).1
      ≤ roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i := by
    rw [roundEndBlock]
    exact walkPos_fst_mono (pSpec := pSpec) δ (Nat.zero_le _)
  rw [h0] at hmono
  have hdm :
      (δ - 1) / (SpongeSize.R U) * (SpongeSize.R U) + (δ - 1) % (SpongeSize.R U) = δ - 1 := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hmod : (δ - 1) % (SpongeSize.R U) < (SpongeSize.R U) := Nat.mod_lt _ hR
  have hle : (δ - 1) / (SpongeSize.R U) * (SpongeSize.R U)
      ≤ roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i * (SpongeSize.R U) :=
    Nat.mul_le_mul_right _ hmono
  have hexp : (roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i + 1) * (SpongeSize.R U)
      = roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i * (SpongeSize.R U) +
        (SpongeSize.R U) := by
    ring
  omega

omit [SpongeUnit U] in
/-- **`hno` for the salt absorb.**  No verifier message round fires at any chain length the salt
absorb
passes through: `exactFitBlocks i' = roundEndBlock i' + 1` is at least one more than the block the
walk has reached by round `0`, which is where the salt absorb stops. -/
theorem hno_salt {k : ℕ} (hk : k ≤ (walkPos (U := U) (pSpec := pSpec) δ 0).1) :
    ∀ i' ∈ verifierMessageIdxList (pSpec := pSpec),
      exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) i' ≠ k := by
  intro i' _
  have hmono : (walkPos (U := U) (pSpec := pSpec) δ 0).1
      ≤ roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i' := by
    rw [roundEndBlock]
    exact walkPos_fst_mono (pSpec := pSpec) δ (Nat.zero_le _)
  rw [exactFitBlocks]
  omega

omit [SpongeUnit U] in
/-- **`hno` strictly inside a verifier message round's squeeze.**  Round `i` fires at chain length
`roundEndBlock i + 1`; every later query of its own squeeze is at a strictly greater length, and
no round's exact-fit count lies between `roundEndBlock i` and `roundSqueezeEndBlock i` — an
earlier round is already past, and a later round has not reached the squeeze's end.

This is the dispatch hypothesis of `hyb3StackStep_perm_cachePop_of_honestChain`
at every squeeze query after the round's first. -/
theorem hno_squeeze (h : NondegenerateRounds pSpec) {i : pSpec.ChallengeIdx} {j : ℕ}
    (hlo : roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i < j)
    (hhi : j < roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) i) :
    ∀ i' ∈ verifierMessageIdxList (pSpec := pSpec),
      exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) i' ≠ j + 1 :=
  hno_of_gt_of_lt (δ := δ) h hlo fun _ hlt =>
    lt_of_lt_of_le hhi (roundSqueezeEndBlock_le_roundEndBlock (δ := δ) hlt)

end Salt

end DuplexSpongeFS.Backtrack
