/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Layout
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Schedule

/-!
# From the recorded walk chain to BackTrack [CO25, Claim 5.24]

The walk records `(input, output, block)` links most recent first. BackTrack reads the
same chain oldest first through `HonestScanPrefix.inputStates` and `outputStates`.
`chainRem`, `chainOutputs`, and the indexed readback equations connect these forms.

`ChainLinked` says that each input is the previous output overwritten by its block,
and that the running output is the last recorded output. Its indexed consequences
supply BackTrack's `RoundPassesThrough` and `RoundExactFit` obligations: squeeze
agreement for empty blocks and rate remainders both within and at the end of a chain.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

/-! ## 1. The two chains are the same chain -/

section Bridge

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- The `(input state, output state)` pairs of a recorded chain, in the chain's own
most-recent-first order — exactly the list `Backtrack.HonestScanPrefix` walks. -/
def chainRem (ch : List (ChainLink U)) : List (CanonicalSpongeState U × CanonicalSpongeState U) :=
  ch.map fun t => (t.1, t.2.1)

@[simp] lemma chainRem_nil : chainRem ([] : List (ChainLink U)) = [] := rfl

@[simp] lemma chainRem_cons (t : ChainLink U) (ch : List (ChainLink U)) :
    chainRem (t :: ch) = (t.1, t.2.1) :: chainRem ch := rfl

@[simp] lemma chainRem_length (ch : List (ChainLink U)) : (chainRem ch).length = ch.length := by
  simp [chainRem]

/-- The chain's output states, **oldest first** — the list `Backtrack`'s `seq.outputState` is. -/
def chainOutputs (ch : List (ChainLink U)) : List (CanonicalSpongeState U) :=
  ch.reverse.map fun t => t.2.1

@[simp] lemma chainOutputs_nil : chainOutputs ([] : List (ChainLink U)) = [] := rfl

@[simp] lemma chainOutputs_cons (t : ChainLink U) (ch : List (ChainLink U)) :
    chainOutputs (t :: ch) = chainOutputs ch ++ [t.2.1] := by
  simp [chainOutputs]

@[simp] lemma chainOutputs_length (ch : List (ChainLink U)) :
    (chainOutputs (U := U) ch).length = ch.length := by
  simp [chainOutputs]

@[simp] lemma chainBlockList_nil : chainBlockList ([] : List (ChainLink U)) = [] := rfl

@[simp] lemma chainBlockList_cons (t : ChainLink U) (ch : List (ChainLink U)) :
    chainBlockList (t :: ch) = chainBlockList ch ++ [t.2.2] := by
  simp [chainBlockList]

@[simp] lemma chainBlockList_length (ch : List (ChainLink U)) :
    (chainBlockList (U := U) ch).length = ch.length := by
  simp [chainBlockList]

/-- **The walk-side input states are the `BackTrack`-side input states.**  `BackTrack`'s scan
appends the state it was launched at, which on the honest walk is the state about to be queried —
the one the still-open block has been written into. -/
theorem inputStates_chainRem (ch : List (ChainLink U)) (state : CanonicalSpongeState U) :
    Backtrack.HonestScanPrefix.inputStates (chainRem ch) state = chainInputs ch ++ [state] := by
  simp [Backtrack.HonestScanPrefix.inputStates, chainInputs, chainRem, List.map_reverse]

/-- **The walk-side output states are the `BackTrack`-side output states.** -/
theorem outputStates_chainRem (ch : List (ChainLink U)) :
    Backtrack.HonestScanPrefix.outputStates (chainRem ch) = chainOutputs ch := by
  simp [Backtrack.HonestScanPrefix.outputStates, chainOutputs, chainRem, List.map_reverse]

/-! ## 2. Indexed access, oldest first -/

/-! ## 3. The linkage, in index form -/

/-- **The running output is the chain's last output state.** -/
theorem ChainLinked.out_eq_last {base : CanonicalSpongeState U} {ch : List (ChainLink U)}
    {out : CanonicalSpongeState U} (h : ChainLinked base ch out) (hne : ch ≠ []) :
    (chainOutputs ch)[ch.length - 1]? = some out := by
  cases ch with
  | nil => exact absurd rfl hne
  | cons t ts =>
      obtain ⟨-, -, -, hout⟩ := h.head
      have hlen : (chainOutputs (U := U) ts).length = ts.length := chainOutputs_length ts
      rw [chainOutputs_cons, List.length_cons, Nat.add_sub_cancel,
        List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self, hout]
      rfl

/-- **The linkage, oldest first.**  Input state `k + 1` is output state `k` with block `k + 1`
written into its rate from position `0`.  This is the whole content `Backtrack`'s Step 4(a)
obligations read off the chain. -/
theorem ChainLinked.input_succ {base : CanonicalSpongeState U} {ch : List (ChainLink U)}
    {out : CanonicalSpongeState U} (h : ChainLinked base ch out) :
    ∀ k : ℕ, k + 1 < ch.length →
      ∃ sOut blk, (chainOutputs ch)[k]? = some sOut ∧
        (chainBlockList ch)[k + 1]? = some blk ∧
        (chainInputs ch)[k + 1]? = some (writeUnits sOut 0 blk) := by
  induction h with
  | nil => intro k hk; simp at hk
  | @cons ts prev hlink blk o ih =>
      intro k hk
      simp only [List.length_cons] at hk
      rw [chainInputs_cons, chainOutputs_cons, chainBlockList_cons]
      rcases Nat.lt_or_ge (k + 1) ts.length with hlt | hge
      · obtain ⟨sOut, b, h1, h2, h3⟩ := ih k (by omega)
        exact ⟨sOut, b,
          by rw [List.getElem?_append_left (by rw [chainOutputs_length]; omega)]; exact h1,
          by rw [List.getElem?_append_left (by rw [chainBlockList_length]; omega)]; exact h2,
          by rw [List.getElem?_append_left (by rw [chainInputs_length]; omega)]; exact h3⟩
      · have hkey : k + 1 = ts.length := by omega
        have hts : ts ≠ [] := fun hc => by rw [hc, List.length_nil] at hkey; omega
        refine ⟨prev, blk, ?_, ?_, ?_⟩
        · rw [List.getElem?_append_left (by rw [chainOutputs_length]; omega)]
          have hlast := hlink.out_eq_last hts
          rwa [show ts.length - 1 = k from by omega] at hlast
        · rw [List.getElem?_append_right (by rw [chainBlockList_length]; omega),
            chainBlockList_length, show k + 1 - ts.length = 0 from by omega]
          rfl
        · rw [List.getElem?_append_right (by rw [chainInputs_length]; omega),
            chainInputs_length, show k + 1 - ts.length = 0 from by omega]
          rfl

/-- **The linkage at the chain's oldest link.**  Input state `0` is `base` with block `0` written
into its rate; on the honest walk `base` is the state `DuplexSponge.start` produced. -/
theorem ChainLinked.input_zero {base : CanonicalSpongeState U} {ch : List (ChainLink U)}
    {out : CanonicalSpongeState U} (h : ChainLinked base ch out) :
    ch ≠ [] → ∃ blk, (chainBlockList ch)[0]? = some blk ∧
      (chainInputs ch)[0]? = some (writeUnits base 0 blk) := by
  induction h with
  | nil => intro hne; exact absurd rfl hne
  | @cons ts prev hlink blk o ih =>
      intro _
      rcases eq_or_ne ts [] with rfl | hts
      · cases hlink
        exact ⟨blk, rfl, rfl⟩
      · have hpos : 0 < ts.length := List.length_pos_iff.mpr hts
        obtain ⟨b, h1, h2⟩ := ih hts
        rw [chainInputs_cons, chainBlockList_cons]
        exact ⟨b,
          by rw [List.getElem?_append_left (by rw [chainBlockList_length]; exact hpos)]; exact h1,
          by rw [List.getElem?_append_left (by rw [chainInputs_length]; exact hpos)]; exact h2⟩

/-! ## 4. The `Backtrack` payoff corollaries

The `remainder` / `zeroRemainder` / `squeezeAgrees` fields of `Backtrack.RoundPassesThrough` and
`Backtrack.RoundExactFit` are indexed statements about `HonestScanPrefix.inputStates` and
`HonestScanPrefix.outputStates`, i.e. — after §1 — about `chainInputs ch ++ [state]` and
`chainOutputs ch`.  §3 discharges each of them.

Two regimes have to be distinguished, because the honest walk uses both:

* an index `b` *strictly inside* the chain (`b < ch.length`), where §3's linkage applies verbatim;
* the index `b = ch.length` at the chain's **end**, where `inputs[b]` is the state about to be
  queried and `outputs[b - 1]` is the last recorded answer.  This is the one an exact-fit round
  actually hits, since `BackTrack` is launched exactly when the round's message has been absorbed
  but not yet permuted. -/

/-- **`RoundPassesThrough.squeezeAgrees`, from empty blocks.**  A squeeze writes nothing
(`chainWalkPerm_squeeze`), so each of its inner links carries the empty block; then that link's
input state *is* the previous link's output state, and in particular the two rate segments
agree. -/
theorem ChainLinked.squeezeAgrees_of_blocks_nil {base : CanonicalSpongeState U}
    {ch : List (ChainLink U)} {out : CanonicalSpongeState U} (h : ChainLinked base ch out)
    (state : CanonicalSpongeState U) (b inner : ℕ) (hlen : b + inner < ch.length)
    (hnil : ∀ k < inner, (chainBlockList ch)[b + 1 + k]? = some []) :
    ∀ k < inner, ∃ sOut sIn,
      (chainOutputs ch)[b + k]? = some sOut ∧
      (chainInputs ch ++ [state])[b + 1 + k]? = some sIn ∧
      CanonicalSpongeState.rateSegment (U := U) sOut
        = CanonicalSpongeState.rateSegment (U := U) sIn := by
  intro k hk
  obtain ⟨sOut, blk, h1, h2, h3⟩ := h.input_succ (b + k) (by omega)
  have hidx : b + 1 + k = b + k + 1 := by omega
  have hblk : blk = [] := by
    have hn := hnil k hk
    rw [hidx, h2] at hn
    exact Option.some_inj.mp hn
  refine ⟨sOut, sOut, h1, ?_, rfl⟩
  rw [hidx, List.getElem?_append_left (by rw [chainInputs_length]; omega), h3, hblk,
    writeUnits_nil]

/-- **`RoundPassesThrough.remainder` / `RoundExactFit.remainder`, from a short block**, at an
index strictly inside the chain.  Beyond the end of the block written into it, input state `b`
agrees with output state `b - 1` — the write is local
(`StackBridge.writeUnits_rateSegment_drop`) and §3 says the input state *is* that write. -/
theorem ChainLinked.remainder_of_block_len {base : CanonicalSpongeState U}
    {ch : List (ChainLink U)} {out : CanonicalSpongeState U} (h : ChainLinked base ch out)
    (state : CanonicalSpongeState U) (b m : ℕ) (hb : b < ch.length) (hb0 : 0 < b)
    (hblk : ∀ blk, (chainBlockList ch)[b]? = some blk → blk.length ≤ m) (hm : m ≤
      (SpongeSize.R U)) :
    ∀ (h₁ : b < (chainInputs ch ++ [state]).length) (h₂ : b - 1 < (chainOutputs ch).length),
      (CanonicalSpongeState.rateSegment (U := U)
          ((chainInputs ch ++ [state])[b]'h₁)).toList.drop m
        = (CanonicalSpongeState.rateSegment (U := U)
            ((chainOutputs ch)[b - 1]'h₂)).toList.drop m := by
  intro h₁ h₂
  obtain ⟨sOut, blk, k1, k2, k3⟩ := h.input_succ (b - 1) (by omega)
  rw [show b - 1 + 1 = b from by omega] at k2 k3
  have hinlen : b < (chainInputs (U := U) ch).length := by rw [chainInputs_length]; exact hb
  have hin : (chainInputs ch ++ [state])[b]'h₁ = writeUnits sOut 0 blk := by
    rw [List.getElem_append_left hinlen]
    exact Option.some_inj.mp ((List.getElem?_eq_getElem hinlen).symm.trans k3)
  have hout : (chainOutputs ch)[b - 1]'h₂ = sOut :=
    Option.some_inj.mp ((List.getElem?_eq_getElem h₂).symm.trans k1)
  rw [hin, hout, rateOnly_writeUnits_rateSegment_drop sOut blk m (hblk blk k2) hm]

/-- **`remainder` at the chain's end** — the form the round induction calls at the firing round.
There `b = ch.length`: `inputs[b]` is the state about to be queried, `outputs[b - 1]` is the last
recorded answer, and the still-open block `pend` is what has been written into the former. -/
theorem ChainLinked.remainder_at_end {base : CanonicalSpongeState U} {ch : List (ChainLink U)}
    {out : CanonicalSpongeState U} (h : ChainLinked base ch out)
    (state : CanonicalSpongeState U) (pend : List U) (hstate : state = writeUnits out 0 pend)
    (m : ℕ) (hpend : pend.length ≤ m) (hm : m ≤ (SpongeSize.R U)) (hne : ch ≠ []) :
    ∀ (h₁ : ch.length < (chainInputs ch ++ [state]).length)
      (h₂ : ch.length - 1 < (chainOutputs ch).length),
      (CanonicalSpongeState.rateSegment (U := U)
          ((chainInputs ch ++ [state])[ch.length]'h₁)).toList.drop m
        = (CanonicalSpongeState.rateSegment (U := U)
            ((chainOutputs ch)[ch.length - 1]'h₂)).toList.drop m := by
  intro h₁ h₂
  have hlen : (chainInputs (U := U) ch).length = ch.length := chainInputs_length ch
  have hin : (chainInputs ch ++ [state])[ch.length]'h₁ = state := by
    rw [List.getElem_append_right (le_of_eq hlen)]
    simp [hlen]
  have hout : (chainOutputs ch)[ch.length - 1]'h₂ = out :=
    Option.some_inj.mp ((List.getElem?_eq_getElem h₂).symm.trans (h.out_eq_last hne))
  rw [hin, hout, hstate, rateOnly_writeUnits_rateSegment_drop out pend m hpend hm]

/-- `remainder` is vacuous on an **empty** chain: there is no previous output state to compare
against, so the `h₂` hypothesis of the field is already false. -/
theorem remainder_at_end_of_chain_nil {ch : List (ChainLink U)} (hch : ch = [])
    (state : CanonicalSpongeState U) (b m : ℕ) :
    ∀ (h₁ : b < (chainInputs ch ++ [state]).length) (h₂ : b - 1 < (chainOutputs ch).length),
      (CanonicalSpongeState.rateSegment (U := U)
          ((chainInputs ch ++ [state])[b]'h₁)).toList.drop m
        = (CanonicalSpongeState.rateSegment (U := U)
            ((chainOutputs ch)[b - 1]'h₂)).toList.drop m := by
  subst hch
  intro _ h₂
  rw [chainOutputs_nil, List.length_nil] at h₂
  omega

/-- **`zeroRemainder` at the chain's first block**, for a chain that already has a link.  Block
`0`'s input state is the walk's `base` — on the honest walk the state `DuplexSponge.start` built,
whose rate is `0^R` — with block `0` written into it, so the untouched tail is literally
`0^(R − m)` (`StackBridge.zeroRemainder_of_writeUnits_start`). -/
theorem ChainLinked.zeroRemainder_head {base : CanonicalSpongeState U} {ch : List (ChainLink U)}
    {out : CanonicalSpongeState U} (h : ChainLinked base ch out) (a : Vector U (SpongeSize.C U))
    (hRC : (SpongeSize.R U) + (SpongeSize.C U) = (SpongeSize.N U))
    (hbase : base = (Vector.replicate (SpongeSize.R U) (0 : U) ++ a).cast hRC) (hne : ch ≠ [])
    (state : CanonicalSpongeState U) (m : ℕ)
    (hblk : ∀ blk, (chainBlockList ch)[0]? = some blk → blk.length ≤ m) (hm : m ≤
      (SpongeSize.R U)) :
    ∀ (h₁ : 0 < (chainInputs ch ++ [state]).length),
      (CanonicalSpongeState.rateSegment (U := U)
          ((chainInputs ch ++ [state])[0]'h₁)).toList.drop m
        = List.replicate ((SpongeSize.R U) - m) (0 : U) := by
  intro h₁
  obtain ⟨blk, k1, k2⟩ := h.input_zero hne
  have hpos : 0 < (chainInputs (U := U) ch).length := by
    rw [chainInputs_length]; exact List.length_pos_iff.mpr hne
  have hin : (chainInputs ch ++ [state])[0]'h₁ = writeUnits base 0 blk := by
    rw [List.getElem_append_left hpos]
    exact Option.some_inj.mp ((List.getElem?_eq_getElem hpos).symm.trans k2)
  rw [hin, hbase]
  exact rateOnly_zeroRemainder_of_writeUnits_start a hRC blk m (hblk blk k1) hm

/-- **`zeroRemainder` at the chain's end when the chain is still empty** — the `b = 0` companion
of `ChainLinked.remainder_at_end`.  Then `inputs = [state]` and `state` is the start state with
the still-open block `pend` written into it. -/
theorem zeroRemainder_at_end {ch : List (ChainLink U)} (hch : ch = [])
    (state : CanonicalSpongeState U) (a : Vector U (SpongeSize.C U))
    (hRC : (SpongeSize.R U) + (SpongeSize.C U) = (SpongeSize.N U)) (pend : List U)
    (hstate : state = writeUnits ((Vector.replicate (SpongeSize.R U) (0 : U) ++ a).cast hRC) 0 pend)
    (m : ℕ) (hpend : pend.length ≤ m) (hm : m ≤ (SpongeSize.R U)) :
    ∀ (h₁ : 0 < (chainInputs ch ++ [state]).length),
      (CanonicalSpongeState.rateSegment (U := U)
          ((chainInputs ch ++ [state])[0]'h₁)).toList.drop m
        = List.replicate ((SpongeSize.R U) - m) (0 : U) := by
  subst hch
  intro h₁
  have hin : (chainInputs ([] : List (ChainLink U)) ++ [state])[0]'h₁ = state := by simp
  rw [hin, hstate]
  exact rateOnly_zeroRemainder_of_writeUnits_start a hRC pend m hpend hm

end Bridge

end DuplexSpongeFS.KeyLemma
