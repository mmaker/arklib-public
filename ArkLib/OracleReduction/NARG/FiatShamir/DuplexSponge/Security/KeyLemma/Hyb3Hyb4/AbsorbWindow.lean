/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Window
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.ScheduleArith

/-!
# Absorbed-message windows along the honest walk [CO25, Claim 5.24]

`AbsorbWindow ch pend b c content` preserves an absorb epoch until BackTrack reads it.
The chain splits into the earlier `b` links, the epoch's full blocks `new`, and a partial
block `tail`, with `chainBlocks new ++ tail = pre ++ content ++ rest` and `pre.length = c`.

The partial block is either still open (`ch = new ++ ch₀`, `tail = pend`) or recorded by
a later query (`ch = later ++ t :: (new ++ ch₀)`, `tail = t.2.2`). This disjunction lets
the invariant survive later absorbs and squeezes: the first closing query records the
open block; subsequent links extend only `later`. A step without a query extends `pend`.

A completed absorb establishes its own window. Preservation under a walk step and the
readback theorem then supply `Backtrack.chainProverMessageWindowUnits` in the form required by
`assembleEncodedProverMessage`, including the epoch's trailing partial block.
-/

@[expose] public section

namespace DuplexSpongeFS.KeyLemma

/-! ## 1. The invariant -/

/-- **A window sitting at its own cursor reads back its content.**  The window of length
`|content|` at cursor `|pre|` of `pre ++ content ++ rest` is `content`; this is the last step of
every readback below, once the chain-side lemmas have identified the underlying unit list. -/
private lemma takeDrop_middle {α : Type} (pre content rest : List α) :
    ((pre ++ content ++ rest).drop pre.length).take content.length = content := by
  rw [List.append_assoc, List.drop_left' rfl]
  exact List.take_left' rfl

section AbsorbWindow

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- **The absorbed-window invariant.**  At chain block `b`, absorb cursor `c`, the honest walk
wrote `content` (and possibly more afterwards, `rest`), with the chain currently `ch` and the
still-open rate block currently `pend`.

The witnesses cut `ch` into the `b` links `ch₀` that predate the epoch and the links `new` the
epoch closed — all of them **full** rate blocks — and place `content` at cursor `c = |pre|` of the
units `chainBlocks new ++ tail` the epoch wrote.  The two regimes of the final disjunct say where
the epoch's trailing partial block `tail` lives: either the epoch is still the most recent thing
that happened and `tail` is the open block `pend`, or a later permutation call recorded it as its
own block `t.2.2`. -/
def AbsorbWindow (ch : List (ChainLink U)) (pend : List U) (b c : ℕ) (content : List U) : Prop :=
  ∃ (new ch₀ : List (ChainLink U)) (pre tail rest : List U),
    ch₀.length = b
    ∧ (∀ u ∈ new, u.2.2.length = (SpongeSize.R U))
    ∧ pre.length = c
    ∧ tail.length ≤ (SpongeSize.R U)
    ∧ chainBlocks new ++ tail = pre ++ content ++ rest
    ∧ ((ch = new ++ ch₀ ∧ tail = pend)
       ∨ (∃ (later : List (ChainLink U)) (t : ChainLink U),
            ch = later ++ t :: (new ++ ch₀) ∧ tail = t.2.2))

/-! ## 2. A finished absorb establishes its own window -/

/-- **A finished absorb establishes its own window.**  `chainWalk_absorb` hands over exactly these
three facts: the chain grew by `newer` (all of whose blocks are FULL), and the units written are
the old pending block followed by the absorbed string.  The window opens at the chain block the
absorb started from (`ch.length`) and at the cursor the old pending block left
(`pend.length`), and it is in the open regime — nothing has been queried since. -/
theorem absorbWindow_of_absorb {ch newer : List (ChainLink U)} {pend pend' ls : List U}
    (hfull : ∀ u ∈ newer, u.2.2.length = (SpongeSize.R U))
    (hcontent : chainBlocks newer ++ pend' = pend ++ ls)
    (hpend' : pend'.length ≤ (SpongeSize.R U)) :
    AbsorbWindow (newer ++ ch) pend' ch.length pend.length ls :=
  ⟨newer, ch, pend, pend', [], rfl, hfull, rfl, hpend',
    by rw [hcontent, List.append_nil], Or.inl ⟨rfl, rfl⟩⟩

/-! ## 3. The window survives one more walk step -/

/-- **The window survives one more walk step.**  Both `chainWalk_absorb` and `chainWalk_squeeze`
extend the chain by a (possibly empty) segment `newer`, replace the still-open block, and report
the content identity `hcont`.  `hge` is the extra — true, and cheap for the caller — fact that the
first block the step closes at least contains the block that was pending when the step began: an
absorb fills that block up to `R`, a squeeze records it verbatim.

Two things happen.  If the step closed no block (`newer = []`) the content identity forces
`pend' = pend ++ ls`, and the regime the window was in is preserved verbatim — in the open regime
the extra units are pushed into `rest`.  If the step closed at least one block, its **last** link
`t` (the oldest one it closed, since the chain is newest-first) takes over as the carrier of the
epoch's partial block: `hge` says `t.2.2` extends `pend`, so a window that was open becomes closed
at `t`, and a window that was already closed merely sees its `later` segment grow. -/
theorem AbsorbWindow.step {ch newer : List (ChainLink U)} {pend pend' ls : List U}
    {b c : ℕ} {content : List U}
    (h : AbsorbWindow ch pend b c content)
    (hcont : chainBlocks (newer ++ ch) ++ pend' = chainBlocks ch ++ pend ++ ls)
    (hpend' : pend'.length ≤ (SpongeSize.R U))
    (hnew : ∀ u ∈ newer, u.2.2.length ≤ (SpongeSize.R U))
    (hge : ∀ hne : newer ≠ [], pend.length ≤ (newer.getLast hne).2.2.length) :
    AbsorbWindow (newer ++ ch) pend' b c content := by
  obtain ⟨new, ch₀, pre, tail, rest, hb, hfull, hpre, htail, hcontent, hdisj⟩ := h
  rcases eq_or_ne newer [] with rfl | hne
  · -- The step closed no block: the still-open block simply grew by `ls`.
    rw [List.nil_append] at hcont ⊢
    have hp : pend' = pend ++ ls := by
      have h1 : chainBlocks ch ++ pend' = chainBlocks ch ++ (pend ++ ls) := by
        rw [hcont, List.append_assoc]
      exact List.append_cancel_left h1
    rcases hdisj with ⟨hch, htp⟩ | ⟨later, t, hch, htp⟩
    · rw [htp] at hcontent
      refine ⟨new, ch₀, pre, pend', rest ++ ls, hb, hfull, hpre, hpend', ?_, Or.inl ⟨hch, rfl⟩⟩
      rw [hp, ← List.append_assoc, hcontent, List.append_assoc]
    · exact ⟨new, ch₀, pre, tail, rest, hb, hfull, hpre, htail, hcontent,
        Or.inr ⟨later, t, hch, htp⟩⟩
  · -- The step closed at least one block; `t` is the oldest link it closed.
    obtain ⟨later₁, t, hsplit, htR, htge⟩ :
        ∃ (later₁ : List (ChainLink U)) (t : ChainLink U),
          newer = later₁ ++ [t] ∧ t.2.2.length ≤ (SpongeSize.R U) ∧ pend.length ≤ t.2.2.length :=
      ⟨newer.dropLast, newer.getLast hne, (List.dropLast_append_getLast hne).symm,
        hnew _ (List.getLast_mem hne), hge hne⟩
    subst hsplit
    have hnc : later₁ ++ [t] ++ ch = later₁ ++ t :: ch := by
      rw [List.append_assoc, List.singleton_append]
    have hblk : chainBlocks (later₁ ++ [t]) = t.2.2 ++ chainBlocks later₁ := by
      rw [chainBlocks_append, chainBlocks_cons, chainBlocks_nil, List.nil_append]
    have hkey : chainBlocks (later₁ ++ [t]) ++ pend' = pend ++ ls := by
      have h1 : chainBlocks ch ++ (chainBlocks (later₁ ++ [t]) ++ pend')
          = chainBlocks ch ++ (pend ++ ls) := by
        rw [← List.append_assoc, ← chainBlocks_append, hcont, List.append_assoc]
      exact List.append_cancel_left h1
    have heq : t.2.2 ++ (chainBlocks later₁ ++ pend') = pend ++ ls := by
      rw [← List.append_assoc, ← hblk]
      exact hkey
    obtain ⟨extra, hextra⟩ := List.prefix_of_prefix_length_le
      (List.prefix_append pend ls) ⟨_, heq⟩ htge
    rcases hdisj with ⟨hch, htp⟩ | ⟨later, t₀, hch, htp⟩
    · rw [htp] at hcontent
      refine ⟨new, ch₀, pre, t.2.2, rest ++ extra, hb, hfull, hpre, htR, ?_,
        Or.inr ⟨later₁, t, ?_, rfl⟩⟩
      · rw [← hextra, ← List.append_assoc, hcontent, List.append_assoc]
      · rw [hnc, hch]
    · refine ⟨new, ch₀, pre, tail, rest, hb, hfull, hpre, htail, hcontent,
        Or.inr ⟨later₁ ++ t :: later, t₀, ?_, htp⟩⟩
      rw [hnc, hch, List.append_assoc, List.cons_append]

/-! ## 4. The payoff: the invariant is `Backtrack`'s message window -/

/-- **The window invariant reads back as `Backtrack`'s Step 4(a).iii.A message window.**  This is
the form `BacktrackSequence.assembleEncodedProverMessage` consumes: the units the parse slices out
of the reconstructed chain at block `b`, cursor `c`, of length `|content|`, are `content`.

The two regimes of `AbsorbWindow` are discharged by the two readback lemmas of
`Hyb3Hyb4/Window.lean` —
`chainProverMessageWindowUnits_epoch_end` for the open regime, where the trailing live state `state`
carries the partial block, and `chainProverMessageWindowUnits_epoch_mid` for the closed regime,
where a later chain link carries it.  Their length side condition is exactly what the invariant's
content identity gives by taking lengths. -/
theorem chainProverMessageWindowUnits_of_absorbWindow
    {base out : CanonicalSpongeState U} {ch : List (ChainLink U)} {pend : List U}
    (hlink : ChainLinked base ch out) {state : CanonicalSpongeState U}
    (hstate : state = writeUnits out 0 pend) (hpend : pend.length ≤ (SpongeSize.R U))
    {b c : ℕ} {content : List U} (h : AbsorbWindow ch pend b c content) :
    Backtrack.chainProverMessageWindowUnits (chainInputs ch ++ [state]) b c content.length
      = content := by
  obtain ⟨new, ch₀, pre, tail, rest, hb, hfull, hpre, htail, hcontent, hdisj⟩ := h
  subst hb
  subst hpre
  have hk : pre.length + content.length ≤ (chainBlocks new).length + tail.length := by
    have hlen := congrArg List.length hcontent
    simp only [List.length_append] at hlen
    omega
  rcases hdisj with ⟨hch, htp⟩ | ⟨later, t, hch, htp⟩
  · subst hch
    subst htp
    rw [chainProverMessageWindowUnits_epoch_end hlink hfull state tail hstate hpend _ _ hk,
      hcontent]
    exact takeDrop_middle pre content rest
  · subst hch
    subst htp
    rw [chainProverMessageWindowUnits_epoch_mid hlink hfull htail state _ _ hk, hcontent]
    exact takeDrop_middle pre content rest

end AbsorbWindow


section SourceAbsorb

open OracleComp OracleSpec ProtocolSpec
variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn U : Type}
  [SpongeUnit U] [SpongeSize U]

/-- Every successful nonempty source absorb establishes its own message window and
preserves earlier windows, with exact final cursors and a rate-bounded recorded chain.
The statement is independent of the handler, inherited cache and private state. -/
theorem SpongeExecution.absorb_round_layout
    (sponge : CanonicalDuplexSponge U) (ls : List U) (hls : ls ≠ [])
    (base prev : CanonicalSpongeState U) (pend : List U) (ch : List (ChainLink U))
    (hinv : LayoutInv sponge prev pend) (hlink : ChainLinked base ch prev)
    (hsize : ∀ t ∈ ch, t.2.2.length ≤ (SpongeSize.R U))
    {trace finalTrace : QueryLog (duplexSpongeOracle StmtIn U)}
    {answer : CanonicalDuplexSponge U}
    (run : SpongeExecution (permWide (oSpec := oSpec) (StmtIn := StmtIn)
      (DuplexSponge.absorb sponge ls)) trace answer finalTrace)
    (hrecorded : ∀ t ∈ ch, (⟨dsPermQuery t.1, t.2.1⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ trace) :
    ∃ prev' pend' ch', LayoutInv answer prev' pend' ∧ ChainLinked base ch' prev' ∧
      ch'.length = ch.length + duplexOpQueryCount (SpongeSize.R U) sponge.absorbPos ls.length ∧
      pend'.length = duplexOpFinalPos (SpongeSize.R U) sponge.absorbPos ls.length ∧
      (answer.squeezePos : ℕ) = (SpongeSize.R U) ∧ (∃ new, ch' = new ++ ch) ∧
      (∀ t ∈ ch', t.2.2.length ≤ (SpongeSize.R U)) ∧
      (∀ t ∈ ch', (⟨dsPermQuery t.1, t.2.1⟩ :
        Sigma (duplexSpongeOracle StmtIn U)) ∈ finalTrace) ∧
      (∀ {b c : ℕ} {content : List U}, AbsorbWindow ch pend b c content →
        AbsorbWindow ch' pend' b c content) ∧
      AbsorbWindow ch' pend' ch.length pend.length ls := by
  obtain ⟨prev', ch', ⟨⟨⟨pend', hlayout, hcontent, hpendnil⟩, new, hnew, hfull,
      hcount⟩, hlinked⟩, htrace⟩ :=
    ((chainWalk_absorb_counted (oSpec := oSpec) (StmtIn := StmtIn)
      sponge ls prev pend ch hinv).chainLinked base hlink).realize
      (by simpa only [narrowWide_liftM_perm] using run) hrecorded
  have hcontent' : chainBlocks new ++ pend' = pend ++ ls := by
    rw [hnew, chainBlocks_append, List.append_assoc, List.append_assoc] at hcontent
    exact List.append_cancel_left hcontent
  have hpendne : pend' ≠ [] := by
    intro h
    have hzero := congrArg List.length (hpendnil h)
    simp only [List.length_append, List.length_nil] at hzero
    exact hls (List.eq_nil_of_length_eq_zero (by omega))
  have hfinal : pend'.length = duplexOpFinalPos (SpongeSize.R U) sponge.absorbPos ls.length := by
    have harith := duplexOpFinalPos_add_mul_queryCount (SpongeSize.R U) (SpongeSize.R_pos U)
      ls.length pend.length hinv.pend_length_le
    have hl := congrArg List.length hcontent'
    rw [List.length_append, List.length_append,
      rateOnly_chainBlocks_length_of_full hfull, hcount, hinv.absorbPos] at hl
    rw [hinv.absorbPos]
    omega
  refine ⟨prev', pend', ch', hlayout, hlinked, ?_, hfinal,
    hlayout.squeezeArmed.resolve_right hpendne, ⟨new, hnew⟩, ?_, htrace, ?_, ?_⟩
  · rw [hnew, List.length_append, hcount, Nat.add_comm]
  · intro t ht
    rw [hnew] at ht
    exact (List.mem_append.mp ht).elim (fun ht => (hfull t ht).le) (hsize t)
  · intro b c content hw
    rw [hnew]
    refine hw.step (ls := ls) (by simpa only [hnew] using hcontent)
      hlayout.pend_length_le (fun t ht => (hfull t ht).le) ?_
    intro hne
    rw [hfull _ (List.getLast_mem hne)]
    exact hinv.pend_length_le
  · rw [hnew]
    exact absorbWindow_of_absorb hfull hcontent' hlayout.pend_length_le

end SourceAbsorb

end DuplexSpongeFS.KeyLemma
