/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Layout

/-!
# Reading an absorb epoch, including its partial block [CO25, Claim 5.24]

An epoch's full recorded blocks do not necessarily contain all its absorbed units.
Its trailing partial block is either still in the live state at the end of the walk,
or recorded as the input block of the next permutation query. The end and middle
readback lemmas handle these two cases using `ChainLinked` and the layout invariant.

Both recover `chainBlocks new ++ tail` within the requested window. The bound `hk`
ensures that the window does not read beyond the epoch's written units into the old
rate contents. `takeDrop_append_congr` expresses this bounded-prefix fact; it does not
assert equality of the lists beyond the window.
-/

@[expose] public section

namespace DuplexSpongeFS.KeyLemma

/-! ## 1. Windows only see the agreed prefix -/

/-- **Prefix agreement suffices for a bounded window.**  If `a` and `b` agree on their first `m`
units, then `l₁ ++ a` and `l₁ ++ b` have the same window `(· .drop cA).take len`, provided the
window ends no later than unit `|l₁| + m`.  This is what lets a readback lemma quote the pending
units of an absorb epoch without knowing anything about the rate units that follow them. -/
private lemma takeDrop_append_congr {α : Type} (l₁ a b : List α) (m cA len : ℕ)
    (hab : a.take m = b.take m) (h : cA + len ≤ l₁.length + m) :
    ((l₁ ++ a).drop cA).take len = ((l₁ ++ b).drop cA).take len := by
  have hle : cA + len - l₁.length ≤ m := by omega
  have key : (l₁ ++ a).take (cA + len) = (l₁ ++ b).take (cA + len) := by
    rw [List.take_append, List.take_append]
    congr 1
    rw [show a.take (cA + len - l₁.length) = (a.take m).take (cA + len - l₁.length) from by
        rw [List.take_take, Nat.min_eq_left hle], hab, List.take_take, Nat.min_eq_left hle]
  have hdrop := congrArg (List.drop cA) key
  rwa [List.drop_take, List.drop_take, Nat.add_sub_cancel_left] at hdrop

/-! ## 2. The two epoch readback theorems -/

section Window

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- **The prover-message window of an absorb epoch that is still open at the end of the walk.**  The
epoch `new` closed the full blocks `chainBlocks new`; the units `pend` it absorbed afterwards did
not close a block and still sit in the live permutation state `state = writeUnits out 0 pend`, which
`Backtrack` reads as the trailing chain input.  The window at chain block `ch₀.length`, cursor
`cA`, therefore reads back `chainBlocks new ++ pend` — as far as `hk` lets it look. -/
theorem chainProverMessageWindowUnits_epoch_end
    {base out : CanonicalSpongeState U} {new ch₀ : List (ChainLink U)}
    (h : ChainLinked base (new ++ ch₀) out)
    (hfull : ∀ u ∈ new, u.2.2.length = (SpongeSize.R U))
    (state : CanonicalSpongeState U) (pend : List U)
    (hstate : state = writeUnits out 0 pend) (hpend : pend.length ≤ (SpongeSize.R U))
    (cA len : ℕ) (hk : cA + len ≤ (chainBlocks new).length + pend.length) :
    Backtrack.chainProverMessageWindowUnits (chainInputs (new ++ ch₀) ++ [state]) ch₀.length cA len
      = (((chainBlocks new) ++ pend).drop cA).take len := by
  have hnew : Backtrack.chainRateUnits (chainInputs new) = chainBlocks new :=
    chainRateUnits_chainInputs_of_blocks fun u hu =>
      ⟨h.exists_writeUnits u (List.mem_append_left _ hu), hfull u hu⟩
  have hdrop : (chainInputs (new ++ ch₀) ++ [state]).drop ch₀.length
      = chainInputs new ++ [state] := by
    rw [chainInputs_append, List.append_assoc, List.drop_left' (by simp)]
  have hpref : (CanonicalSpongeState.rateSegment (U := U) state).toList.take pend.length
      = pend.take pend.length := by
    have hslice := writeUnits_rateSegment_slice out 0 pend (by omega)
    rw [List.drop_zero] at hslice
    rw [hstate, hslice, List.take_of_length_le (le_refl _)]
  rw [Backtrack.chainProverMessageWindowUnits, Backtrack.chainUnitsFrom,
    hdrop, chainRateUnits_append,
    chainRateUnits_singleton, hnew]
  exact takeDrop_append_congr _ _ _ pend.length cA len hpref hk

/-- **The prover-message window of an absorb epoch whose partial block a later link recorded.**
Here the epoch `new` is followed in the chain by the link `t` — on the honest walk, the first
permutation call of the next verifier message round's squeeze — and the units still pending when the
epoch ended are
exactly `t`'s recorded block `t.2.2`.  `ChainLinked` gives `t.1 = writeUnits v 0 t.2.2`, so `t.1`'s
rate segment begins with them, and the window at chain block `ch₀.length`, cursor `cA`, reads back
`chainBlocks new ++ t.2.2` — as far as `hk` lets it look.  The links `later` recorded after `t`,
and the trailing live state, sit entirely beyond the window. -/
theorem chainProverMessageWindowUnits_epoch_mid
    {base out : CanonicalSpongeState U} {later new ch₀ : List (ChainLink U)} {t : ChainLink U}
    (h : ChainLinked base (later ++ t :: (new ++ ch₀)) out)
    (hfull : ∀ u ∈ new, u.2.2.length = (SpongeSize.R U))
    (hlen : t.2.2.length ≤ (SpongeSize.R U))
    (state : CanonicalSpongeState U) (cA len : ℕ)
    (hk : cA + len ≤ (chainBlocks new).length + t.2.2.length) :
    Backtrack.chainProverMessageWindowUnits
        (chainInputs (later ++ t :: (new ++ ch₀)) ++ [state]) ch₀.length cA len
      = (((chainBlocks new) ++ t.2.2).drop cA).take len := by
  have hnew : Backtrack.chainRateUnits (chainInputs new) = chainBlocks new :=
    chainRateUnits_chainInputs_of_blocks fun u hu =>
      ⟨h.exists_writeUnits u
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hu))),
        hfull u hu⟩
  obtain ⟨v, hv⟩ := h.exists_writeUnits t (List.mem_append_right _ (List.mem_cons_self ..))
  have hdrop : (chainInputs (later ++ t :: (new ++ ch₀)) ++ [state]).drop ch₀.length
      = chainInputs new ++ ([t.1] ++ (chainInputs later ++ [state])) := by
    rw [chainInputs_append, chainInputs_cons, chainInputs_append]
    simp only [List.append_assoc]
    rw [List.drop_left' (by simp)]
  have hpref : ∀ rest : List U,
      ((CanonicalSpongeState.rateSegment (U := U) t.1).toList ++ rest).take t.2.2.length
        = t.2.2.take t.2.2.length := by
    intro rest
    have hslice := writeUnits_rateSegment_slice v 0 t.2.2 (by omega)
    rw [List.drop_zero] at hslice
    rw [List.take_append, hv, hslice,
      show t.2.2.length - ((CanonicalSpongeState.rateSegment (U := U)
        (writeUnits v 0 t.2.2)).toList).length = 0 from by simp; omega,
      List.take_zero, List.append_nil, List.take_of_length_le (le_refl _)]
  rw [Backtrack.chainProverMessageWindowUnits, Backtrack.chainUnitsFrom, hdrop]
  simp only [chainRateUnits_append, chainRateUnits_singleton]
  rw [hnew]
  exact takeDrop_append_congr _ _ _ t.2.2.length cA len (hpref _) hk

end Window

end DuplexSpongeFS.KeyLemma
