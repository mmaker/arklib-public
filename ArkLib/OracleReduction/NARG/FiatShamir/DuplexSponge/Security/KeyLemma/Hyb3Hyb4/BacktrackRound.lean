/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.BacktrackBridge
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.ScheduleBase
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.AbsorbWindow

/-!
# Round fit for the honest walk [CO25, Claim 5.24]

The walk's `ChainLinked` witness, query position and completed-verifier-message block
shape imply BackTrack's `RoundExactFit` at the firing round and `RoundPassesThrough`
at each earlier round. The prover- and verifier-message index-list lemmas relate the flat protocol
schedule to the parser's order; `proverMessageIdxListBefore_eq` exposes the private list's
explicit `filterMap` representation for subsequent reasoning.

The remainder condition requires `0 < roundEndBlock i`, matching the bounds branch in
`BacktrackSequence.extractCandidate`. At block zero, natural subtraction would otherwise
compare an input with the output of the same permutation call. The separate
`zeroRemainder` condition handles this boundary using `ChainLinked.zeroRemainder_head`.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.Backtrack

/-! ## 1. The index lists are strictly increasing -/

section IndexLists

variable {n : ℕ} {pSpec : ProtocolSpec n}

/-- The option-valued selector `Backtrack.proverMessageIdxList` is the `filterMap` of, over
`List.finRange n`: round `a` contributes its message index exactly when it is a prover round. -/
private def msgOpt (pSpec : ProtocolSpec n) (a : Fin n) : Option pSpec.MessageIdx :=
  if h : pSpec.dir a = .P_to_V then some (⟨a, h⟩ : pSpec.MessageIdx) else none

/-- The option-valued selector `Backtrack.verifierMessageIdxList` is the `filterMap` of, over
`List.finRange n`. -/
private def vmsgOpt (pSpec : ProtocolSpec n) (a : Fin n) : Option pSpec.ChallengeIdx :=
  if h : pSpec.dir a = .V_to_P then some (⟨a, h⟩ : pSpec.ChallengeIdx) else none

/-- `msgOpt pSpec a` pins the index: the only message index it can produce is the one sitting at
flat round `a`. -/
private lemma val_eq_of_msgOpt_eq {a : Fin n} {x : pSpec.MessageIdx}
    (hx : msgOpt pSpec a = some x) : (x.1 : Fin n) = a := by
  rw [msgOpt] at hx
  split at hx
  · exact (congrArg Subtype.val (Option.some_inj.mp hx)).symm
  · exact absurd hx (by simp)

/-- `vmsgOpt pSpec a` pins the index: the only verifier message index it can produce is the one
sitting at flat round `a`. -/
private lemma val_eq_of_vmsgOpt_eq {a : Fin n} {x : pSpec.ChallengeIdx}
    (hx : vmsgOpt pSpec a = some x) : (x.1 : Fin n) = a := by
  rw [vmsgOpt] at hx
  split at hx
  · exact (congrArg Subtype.val (Option.some_inj.mp hx)).symm
  · exact absurd hx (by simp)

/-- **`proverMessageIdxListBefore`, unfolded.**  `Backtrack.proverMessageIdxList` is `private`, so
it cannot be named from another module; `rfl` unfolds it anyway, since privacy hides only the name.
-/
private lemma proverMessageIdxListBefore_eq (i : pSpec.ChallengeIdx) :
    proverMessageIdxListBefore (pSpec := pSpec) i
      = ((List.finRange n).filterMap (msgOpt pSpec)).filter
          (fun j => decide (j.1 < i.1)) := rfl

/-- Every message index appears in the message-index list. -/
private lemma mem_msgOpt_filterMap (j : pSpec.MessageIdx) :
    j ∈ (List.finRange n).filterMap (msgOpt pSpec) := by
  refine List.mem_filterMap.mpr ⟨j.1, List.mem_finRange _, ?_⟩
  rw [msgOpt, dite_eq_left j.2]

/-- The message-index list is strictly increasing in the flat round index, because
`List.finRange n` is and `filterMap` preserves the order. -/
private lemma pairwise_msgOpt_filterMap :
    List.Pairwise (fun a b : pSpec.MessageIdx => (a.1 : ℕ) < (b.1 : ℕ))
      ((List.finRange n).filterMap (msgOpt pSpec)) := by
  rw [List.pairwise_filterMap]
  refine (List.pairwise_lt_finRange n).imp ?_
  intro a b hab x hx y hy
  rw [show (x.1 : Fin n) = a from val_eq_of_msgOpt_eq hx,
    show (y.1 : Fin n) = b from val_eq_of_msgOpt_eq hy]
  exact hab

/-- Membership in `proverMessageIdxListBefore i` is exactly "strictly before round `i`". -/
lemma mem_proverMessageIdxListBefore {i : pSpec.ChallengeIdx} {j : pSpec.MessageIdx} :
    j ∈ proverMessageIdxListBefore (pSpec := pSpec) i ↔ (j.1 : ℕ) < (i.1 : ℕ) := by
  rw [proverMessageIdxListBefore_eq]
  simp only [List.mem_filter, decide_eq_true_eq, Fin.lt_def]
  exact ⟨fun h => h.2, fun h => ⟨mem_msgOpt_filterMap j, h⟩⟩

/-- `proverMessageIdxListBefore i` is strictly increasing in the flat round index. -/
lemma pairwise_proverMessageIdxListBefore (i : pSpec.ChallengeIdx) :
    List.Pairwise (fun a b : pSpec.MessageIdx => (a.1 : ℕ) < (b.1 : ℕ))
      (proverMessageIdxListBefore (pSpec := pSpec) i) := by
  rw [proverMessageIdxListBefore_eq]
  exact List.Pairwise.filter _ pairwise_msgOpt_filterMap

/-- The last element of a strictly increasing list is its maximum. -/
private lemma le_of_getLast?_of_pairwise {α : Type*} {r : α → α → Prop} {l : List α} {a x : α}
    (hp : List.Pairwise r l) (hlast : l.getLast? = some a) (hx : x ∈ l) : x = a ∨ r x a := by
  have hp' : l.Pairwise (fun x y => x = y ∨ r x y) := hp.imp Or.inr
  have hs := hp'.rel_getLast_of_rel_getLast_getLast hx (Or.inl rfl)
  have ha : l.getLast (List.ne_nil_of_mem hx) = a :=
    Option.some.inj ((List.getLast?_eq_some_getLast _).symm.trans hlast)
  rwa [ha] at hs

/-- **The last prover message before a verifier message round is the round immediately before
it.**

Under `NondegenerateRounds` the round preceding a verifier message is a prover message, so it
belongs to
`proverMessageIdxListBefore i`; the list is strictly increasing, so its `getLast?` is its maximum,
and the maximum is therefore that immediately preceding round.

(There is no separate `i.1 = 0` branch: a `some` answer already exhibits a prover message strictly
before round `i`, which forces `0 < i.1`.) -/
lemma lastProverMessageBefore?_val_succ [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec]
    (hnd : NondegenerateRounds pSpec) {i : pSpec.ChallengeIdx}
    {j : pSpec.MessageIdx} (hlast : lastProverMessageBefore? (pSpec := pSpec) i = some j) :
    (j.1 : ℕ) + 1 = (i.1 : ℕ) := by
  rw [lastProverMessageBefore?] at hlast
  have hjmem : j ∈ proverMessageIdxListBefore (pSpec := pSpec) i := List.mem_of_getLast? hlast
  have hjlt : (j.1 : ℕ) < (i.1 : ℕ) := mem_proverMessageIdxListBefore.mp hjmem
  have hin : (i.1 : ℕ) < n := i.1.isLt
  set k : ℕ := (i.1 : ℕ) - 1 with hkdef
  have hk : (i.1 : ℕ) = k + 1 := by omega
  have hkn : k < n := by omega
  have hdirk : pSpec.dir ⟨k, hkn⟩ = .P_to_V := hnd.dir_pred_eq_P_to_V i.2 hk hkn
  have hmmem : (⟨⟨k, hkn⟩, hdirk⟩ : pSpec.MessageIdx)
      ∈ proverMessageIdxListBefore (pSpec := pSpec) i :=
    mem_proverMessageIdxListBefore.mpr (show k < (i.1 : ℕ) by omega)
  rcases le_of_getLast?_of_pairwise (pairwise_proverMessageIdxListBefore i)
      hlast hmmem with heq | hlt
  · have hkj : k = (j.1 : ℕ) := congrArg (fun t : pSpec.MessageIdx => (t.1 : ℕ)) heq
    omega
  · have hlt' : k < (j.1 : ℕ) := hlt
    omega

/-- `verifierMessageIdxList`, with its selector named. -/
private lemma verifierMessageIdxList_eq :
    verifierMessageIdxList (pSpec := pSpec) = (List.finRange n).filterMap (vmsgOpt pSpec) := rfl

/-- Membership in `verifierMessageIdxList` holds for every verifier message index. -/
lemma mem_verifierMessageIdxList (i : pSpec.ChallengeIdx) :
    i ∈ verifierMessageIdxList (pSpec := pSpec) := by
  rw [verifierMessageIdxList_eq]
  refine List.mem_filterMap.mpr ⟨i.1, List.mem_finRange _, ?_⟩
  rw [vmsgOpt, dite_eq_left i.2]

/-- `verifierMessageIdxList` is strictly increasing in the flat round index. -/
lemma pairwise_verifierMessageIdxList :
    List.Pairwise (fun a b : pSpec.ChallengeIdx => (a.1 : ℕ) < (b.1 : ℕ))
      (verifierMessageIdxList (pSpec := pSpec)) := by
  rw [verifierMessageIdxList_eq, List.pairwise_filterMap]
  refine (List.pairwise_lt_finRange n).imp ?_
  intro a b hab x hx y hy
  rw [show (x.1 : Fin n) = a from val_eq_of_vmsgOpt_eq hx,
    show (y.1 : Fin n) = b from val_eq_of_vmsgOpt_eq hy]
  exact hab

/-- **The `verifierMessageIdxList` split the parse loop consumes.**  Every verifier message round
occurs in
`verifierMessageIdxList`, and — the list being strictly increasing — everything before it there is a
strictly earlier round.  This is `hsplit` + the domain of `hpre` of
`Backtrack.backTrack_eq_some_of_honestScanPrefix'`. -/
lemma verifierMessageIdxList_split (i : pSpec.ChallengeIdx) :
    ∃ pre post, verifierMessageIdxList (pSpec := pSpec) = pre ++ i :: post
      ∧ ∀ x ∈ pre, (x.1 : ℕ) < (i.1 : ℕ) := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (mem_verifierMessageIdxList i)
  refine ⟨pre, post, hsplit, fun x hx => ?_⟩
  have hp := pairwise_verifierMessageIdxList (pSpec := pSpec)
  rw [hsplit] at hp
  exact (List.pairwise_append.mp hp).2.2 x hx i (List.mem_cons_self ..)

end IndexLists

end DuplexSpongeFS.Backtrack

namespace DuplexSpongeFS.KeyLemma

/-! ## 2. The two round structures, assembled from the honest chain

`BacktrackBridge` has already recast every rate-segment obligation of
`Backtrack.RoundExactFit` / `Backtrack.RoundPassesThrough` as a statement about the walk-side
chain; `Hyb3Hyb4/Schedule.lean` has already discharged the `assemble` arithmetic; §1 supplies the
one missing input of the latter, namely that the last message before round `i` really is round
`i - 1`.  What is left is to pick, field by field, which of those to hand over. -/

section RoundFit

variable {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec]
  {δ : Nat}

omit [DecidableEq U] in
/-- **`Backtrack.RoundExactFit` at the round the parse stops at.**

The hypotheses are exactly what the honest walk hands over at the moment round `i`'s prover
message has been absorbed and the sponge is about to be queried:

* `hlink` — the reconstructed chain, anchored at the state `DuplexSponge.start` produced;
* `hstate` — the layout invariant, i.e. the state about to be queried is the chain's running
  output with the still-open block `pend` written into its rate from position `0`;
* `hlen` / `hpend` — the chain's length and the still-open block's length are the `Backtrack`
  walk position `(roundEndBlock i, roundEndCursor i)`.

`exactFit` then holds by counting (`ch.length + 1` input states), `assemble` is
`Backtrack.assemble_of_exactFitBlocks_le` fed by `Backtrack.lastProverMessageBefore?_val_succ`, and
the two remainder fields are the chain bridge's end-of-chain forms — `ChainLinked.remainder_at_end`
and `zeroRemainder_at_end`, the latter firing exactly when the chain is still empty. -/
theorem roundExactFit_of_chain (hnd : NondegenerateRounds pSpec)
    (cap : Vector U (SpongeSize.C U))
    {ch : List (ChainLink U)} {prev state : CanonicalSpongeState U} {pend : List U}
    {i : pSpec.ChallengeIdx}
    (hlink : ChainLinked (rateOnlyStartSponge (U := U) cap).state ch prev)
    (hstate : state = writeUnits prev 0 pend)
    (hlen : ch.length = Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i)
    (hpend : pend.length = Backtrack.roundEndCursor (U := U) (pSpec := pSpec) (δ := δ) i) :
    Backtrack.RoundExactFit (δ := δ) (chainInputs ch ++ [state]) (chainOutputs ch) i := by
  have hRC : (SpongeSize.R U) + (SpongeSize.C U) = (SpongeSize.N U) := by simp
  have hlenI : (chainInputs ch ++ [state]).length
      = Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i + 1 := by
    rw [List.length_append, chainInputs_length, List.length_singleton, hlen]
  have hfit : Backtrack.exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) i
      = (chainInputs ch ++ [state]).length := by
    rw [hlenI, Backtrack.exactFitBlocks]
  refine ⟨?_, ?_, ?_, hfit⟩
  · intro msgIdx hmsg
    exact Backtrack.assemble_of_exactFitBlocks_le i hmsg
      (Backtrack.lastProverMessageBefore?_val_succ hnd hmsg)
      (hnd.proverMessageSize_ne_zero msgIdx) _
      (le_of_eq hfit)
  · refine Or.inr ?_
    rw [← hlen]
    rcases eq_or_ne ch [] with hch | hch
    · exact remainder_at_end_of_chain_nil hch state _ _
    · exact hlink.remainder_at_end state pend hstate _ (le_of_eq hpend)
        (Backtrack.roundEndCursor_le (pSpec := pSpec) (δ := δ) i) hch
  · refine Or.inr fun h₁ => ?_
    have hch : ch = [] := List.length_eq_zero_iff.mp (by rw [hlen, h₁.1])
    subst hch
    cases hlink
    exact zeroRemainder_at_end rfl state cap hRC pend hstate _ (le_of_eq hpend)
      (Backtrack.roundEndCursor_le (pSpec := pSpec) (δ := δ) i) h₁.2

omit [DecidableEq U] in
/-- **`Backtrack.RoundPassesThrough` at a verifier message round strictly before the firing round.**

`hshape` is the `RateOnlyVerifierMessageBlockShape` the round induction leaves behind when round `x`
completes: the block at chain index `roundEndBlock x` holds exactly `roundEndCursor x` units, and
every block strictly inside round `x`'s squeeze is empty.  Together with `hlen` (the chain has
reached round `i`'s end block) and `hlt` (round `x` is earlier), the guard, the non-fit and the
squeeze-window bound are pure `Hyb3Hyb4/Schedule.lean` arithmetic, `remainder` is
`ChainLinked.remainder_of_block_len`, and `squeezeAgrees` is
`ChainLinked.squeezeAgrees_of_blocks_nil`.

The chain is anchored at the state `DuplexSponge.start` built, as in `roundExactFit_of_chain`:
the `zeroRemainder` field reaches the chain's first *input* state, which is that anchor with block
`0` written into it.

`remainder` and `zeroRemainder` split on `roundEndBlock x` exactly as
`BacktrackSequence.extractCandidate` does: the former is guarded by its own
`0 < roundEndBlock x` hypothesis (the guard restored by the F7 repair) and is
`ChainLinked.remainder_of_block_len`; the latter fires only at `roundEndBlock x = 0` and is
`ChainLinked.zeroRemainder_head`. -/
theorem roundPassesThrough_of_chain (hnd : NondegenerateRounds pSpec)
    (cap : Vector U (SpongeSize.C U))
    {ch : List (ChainLink U)} {prev state : CanonicalSpongeState U}
    {i x : pSpec.ChallengeIdx}
    (hlink : ChainLinked (rateOnlyStartSponge (U := U) cap).state ch prev)
    (hshape : RateOnlyVerifierMessageBlockShape (pSpec := pSpec) (U := U) δ (chainBlockList ch) x)
    (hlen : ch.length = Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i)
    (hlt : (x.1 : ℕ) < (i.1 : ℕ)) :
    Backtrack.RoundPassesThrough (δ := δ) (chainInputs ch ++ [state]) (chainOutputs ch) x := by
  have hRC : (SpongeSize.R U) + (SpongeSize.C U) = (SpongeSize.N U) := by simp
  have hlenI : (chainInputs ch ++ [state]).length
      = Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i + 1 := by
    rw [List.length_append, chainInputs_length, List.length_singleton, hlen]
  have hxi : Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) x
      < Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i :=
    Backtrack.roundEndBlock_strictMono (δ := δ) hnd hlt
  have hsqz : Backtrack.roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) x
      ≤ Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i :=
    Backtrack.roundSqueezeEndBlock_le_roundEndBlock (δ := δ) hlt
  have hcall : Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) x
      < Backtrack.roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) x :=
    Backtrack.roundEndBlock_lt_roundSqueezeEndBlock (δ := δ) hnd x
  have hinner : Backtrack.roundSqueezeInnerCalls (U := U) (pSpec := pSpec) (δ := δ) x
      = Backtrack.roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) x
        - Backtrack.roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) x - 1 := rfl
  have hguard : Backtrack.exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) x
      ≤ (chainInputs ch ++ [state]).length := by
    rw [hlenI, Backtrack.exactFitBlocks]; omega
  refine ⟨hguard, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro msgIdx hmsg
    exact Backtrack.assemble_of_exactFitBlocks_le x hmsg
      (Backtrack.lastProverMessageBefore?_val_succ hnd hmsg)
      (hnd.proverMessageSize_ne_zero msgIdx) _ hguard
  · obtain ⟨⟨b₀, hb₀, hb₀len⟩, -⟩ := hshape
    have hblk : ∀ blk, (chainBlockList ch)[Backtrack.roundEndBlock (U := U) (pSpec := pSpec)
      (δ := δ) x]?
        = some blk → blk.length ≤ Backtrack.roundEndCursor (U := U) (pSpec := pSpec)
          (δ := δ) x := by
      intro blk hblk
      exact le_of_eq ((Option.some_inj.mp (hb₀.symm.trans hblk)) ▸ hb₀len)
    exact Or.inr fun h₀ => hlink.remainder_of_block_len state _ _ (by omega) h₀ hblk
      (Backtrack.roundEndCursor_le (pSpec := pSpec) (δ := δ) x)
  · obtain ⟨⟨b₀, hb₀, hb₀len⟩, -⟩ := hshape
    refine Or.inr fun h₁ => ?_
    have hne : ch ≠ [] := by
      intro hch
      rw [hch, List.length_nil] at hlen
      omega
    refine hlink.zeroRemainder_head cap hRC rfl hne state _ ?_
      (Backtrack.roundEndCursor_le (pSpec := pSpec) (δ := δ) x) h₁.2
    intro blk hblk
    rw [h₁.1] at hb₀
    exact le_of_eq ((Option.some_inj.mp (hb₀.symm.trans hblk)) ▸ hb₀len)
  · rw [hlenI, Backtrack.exactFitBlocks]; omega
  · rw [hlenI]; omega
  · exact hlink.squeezeAgrees_of_blocks_nil state _ _ (by omega) hshape.2

end RoundFit

/-! ## 3. What the parse reads back: the honest salt and the honest messages

`Budget` §5-§6 leave the honest walk's `AbsorbWindow`s behind — one per absorbed
prover message, plus the salt's — and `chainProverMessageWindowUnits_of_absorbWindow`
turns any of them into the units `Backtrack` slices out of the reconstructed chain.  The two
lemmas below are the last step: they replace the walk's own coordinates
`(walkPos δ j.castSucc)` by `Backtrack`'s Step 4(a).i pointers `(blockOffset y,
roundProverMessageCursor y)`, which are *by definition* the same pair whenever
`lastProverMessageBefore? y = some j`. -/

section Readback

variable {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U]
  {δ : Nat}

/-- Step 4(a).i's block pointer is the walk position at the start of the round's message. -/
lemma blockOffset_eq_schedAt {y : pSpec.ChallengeIdx} {j : pSpec.MessageIdx}
    (hj : Backtrack.lastProverMessageBefore? (pSpec := pSpec) y = some j) :
    Backtrack.blockOffset (U := U) (pSpec := pSpec) (δ := δ) y
      = (rateOnlySchedAt (pSpec := pSpec) (U := U) δ j.1.castSucc).1 := by
  rw [rateOnlySchedAt_eq_walkPos (U := U)]
  simp only [Backtrack.blockOffset, Backtrack.roundProverMessageWindowStart, hj]

/-- …and its cursor is that walk position's absorb cursor. -/
lemma roundProverMessageCursor_eq_schedAt {y : pSpec.ChallengeIdx} {j : pSpec.MessageIdx}
    (hj : Backtrack.lastProverMessageBefore? (pSpec := pSpec) y = some j) :
    Backtrack.roundProverMessageCursor (U := U) (pSpec := pSpec) (δ := δ) y
      = (rateOnlySchedAt (pSpec := pSpec) (U := U) δ j.1.castSucc).2.1 := by
  rw [rateOnlySchedAt_eq_walkPos (U := U)]
  simp only [Backtrack.roundProverMessageCursor, Backtrack.roundProverMessageWindowStart, hj]

/-- **Step 4(a).iii.A reads back the honest prover message.**  The window `extractCandidate` slices
out of the chain for verifier message round `y` is exactly the serialized prover message the honest
sponge absorbed at round `j = lastProverMessageBefore? y`. -/
theorem chainProverMessageWindowUnits_of_walk {base prev state : CanonicalSpongeState U}
    {ch : List (ChainLink U)} {pend : List U}
    (hlink : ChainLinked base ch prev) (hstate : state = writeUnits prev 0 pend)
    (hpend : pend.length ≤ (SpongeSize.R U))
    {y : pSpec.ChallengeIdx} {j : pSpec.MessageIdx} (messages : pSpec.Messages)
    (hj : Backtrack.lastProverMessageBefore? (pSpec := pSpec) y = some j)
    (hw : AbsorbWindow ch pend (rateOnlySchedAt (pSpec := pSpec) (U := U) δ j.1.castSucc).1
      (rateOnlySchedAt (pSpec := pSpec) (U := U) δ j.1.castSucc).2.1
      ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize (messages j)).toList) :
    Backtrack.chainProverMessageWindowUnits (chainInputs ch ++ [state])
        (Backtrack.blockOffset (U := U) (pSpec := pSpec) (δ := δ) y)
        (Backtrack.roundProverMessageCursor (U := U) (pSpec := pSpec) (δ := δ) y)
          (proverMessageSize j)
      = ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize
          (messages j)).toList := by
  have hlenc : (((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize
      (messages j)).toList).length = proverMessageSize j := by simp
  have h := chainProverMessageWindowUnits_of_absorbWindow hlink hstate hpend hw
  rw [hlenc] at h
  rw [blockOffset_eq_schedAt (U := U) hj, roundProverMessageCursor_eq_schedAt (U := U) hj]
  exact h

/-- **Step 3 reads back the honest salt.**  `constructCandidateSalt` slices the chain's first `δ`
rate units; on the honest walk those are the salt, which the `b = 0`, `c = 0` window records. -/
theorem chainRateUnits_take_of_walk {base prev state : CanonicalSpongeState U}
    {ch : List (ChainLink U)} {pend : List U}
    (hlink : ChainLinked base ch prev) (hstate : state = writeUnits prev 0 pend)
    (hpend : pend.length ≤ (SpongeSize.R U))
    {salt : List U} (hlen : salt.length = δ) (hw : AbsorbWindow ch pend 0 0 salt) :
    (Backtrack.chainRateUnits (chainInputs ch ++ [state])).take δ = salt := by
  have h := chainProverMessageWindowUnits_of_absorbWindow hlink hstate hpend hw
  rwa [Backtrack.chainProverMessageWindowUnits, Backtrack.chainUnitsFrom, List.drop_zero,
    List.drop_zero, hlen] at h

end Readback

/-! ## 4. `BackTrack` fires at the firing round, with the honest tuple

Everything the honest walk leaves behind at the moment round `i`'s verifier message squeeze is about
to make its first permutation query — the reconstructed chain, its length and still-open block, the
completed rounds' `RateOnlyVerifierMessageBlockShape`s and the absorbed windows — is exactly what
`Backtrack.backTrack_eq_some_of_honestScanPrefix'` consumes.  This section performs that
substitution once, so the stack-level round induction sees a single hypothesis. -/

section Fires

open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U]
  {δ : Nat}
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

omit [SpongeUnit U] [SpongeSize U] codec [DecidableEq StmtIn] [DecidableEq U] in
/-- A verifier message round at or before `i` sits in the parse loop's prefix `pre ++ [i]`: the list
is strictly increasing, so everything after `i` in it is a strictly later round. -/
lemma mem_pre_append_of_le {i x : pSpec.ChallengeIdx}
    {pre post : List pSpec.ChallengeIdx}
    (hsplit : Backtrack.verifierMessageIdxList (pSpec := pSpec) = pre ++ i :: post)
    (hx : (x.1 : ℕ) ≤ (i.1 : ℕ)) : x ∈ pre ++ [i] := by
  have hmem : x ∈ Backtrack.verifierMessageIdxList (pSpec := pSpec) :=
      Backtrack.mem_verifierMessageIdxList x
  rw [hsplit] at hmem
  rcases List.mem_append.mp hmem with h | h
  · exact List.mem_append_left _ h
  · rcases List.mem_cons.mp h with rfl | h'
    · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · have hp := Backtrack.pairwise_verifierMessageIdxList (pSpec := pSpec)
      rw [hsplit] at hp
      have := (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 x h'
      omega

end Fires

end DuplexSpongeFS.KeyLemma
