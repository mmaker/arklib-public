/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Nondegeneracy
import Init.Data.Vector.Basic
import Init.Data.Array.DecidableEq

/-!
# Audit: the inherited-state verifier fires one verifier message round twice

The removed statement `isQueryBoundP_hybridGameTailO_hyb1` asserted that for
**every** verifier `V`, **every** `HybProverOutcome x` and
**every** verifier message index `i`, the `Hyb₁` tail run from `x` issues at most one query in the
`i`-th verifier message slot.  That is obligation (V) of CO25 Claim 5.22.  This module exhibits an
explicit run on which the honest verifier, resumed from a *reachable* prover post-state, fires
round `ch₁`'s `g` oracle **twice with different keys**, so no such unconditional bound holds.

## Geometry and schedule

`U = Fin 3`, `N = 3`, `R = 1` (hence `C = 2`), salt length `δ = 1`; six rounds
`[P, V, P, V, P, V]` with one-unit prover and verifier messages, and the identity-like `Codec`
`encode m = #v[m]`.  Then `exactFitBlocks ch₁ = 2`, `exactFitBlocks ch₂ = 3`
(`exactFit_values`), and the schedule is nondegenerate (`spec6_nondegenerate`), so the
hypotheses the frozen statement is used under are all met.

## The run

States are written `#v[rate, cap₀, cap₁]`.  Entries `0–2` are the prover's three queries, which
share the simulator's capacity tables with the verifier tail; entries `3–7` are the honest
verifier's own queries on one answer path.

| index | query      | answer | note                                                   |
|-------|------------|--------|--------------------------------------------------------|
| `0`   | `h(x')`    | `c'`   | the prover plants a hash anchor at `x' = 1`             |
| `1`   | `p(b₁)`    | `o₁'`  | `b₁ = [salt' ‖ c']`; chain length 1, no fire            |
| `2`   | `p⁻¹(t)`   | `s'`   | `cap t = cap o₁'`; the pair `(s', t)` is inverse-first  |
| `3`   | `h(x)`     | `c₀`   | verifier's hash query at the honest `x = 0`             |
| `4`   | `p(s₁)`    | `out₁` | chain `[s₁]`, no fire                                   |
| `5`   | `p(s₂)`    | `out₂` | chain `[s₁, s₂]` = exact fit ⇒ **fire `ch₁` at `x`**     |
| `6`   | `p(s')`    | `t`    | chain `[s₁, s₂, s']` ⇒ fire `ch₂` at `x` (a fresh round)|
| `7`   | `p(s₄)`    | …      | `cap s₄ = cap t = cap o₁'` ⇒ **fire `ch₁` at `x'`**      |

The reroot at entry `7` is caused by the forward-first filter of FIX-BT: `backTrackFwd` scans
`buildForwardPermutationIndex`, in which `(s', t)` is absent because that normalized pair's
first raw occurrence is the *inverse* query at index `2`, while `(b₁, o₁')` is present
(`forwardFirst_facts`).  The unique visible predecessor at `cap s₄` is therefore `b₁`, the scan
anchors at the planted `h(x') = c'`, and the chain `[b₁, s₄]` has exactly `exactFitBlocks ch₁`
blocks.  The codec-image gate of Item 4(e) is open for this codec (`codec_gate_open`), so
`d2sHandleBacktrackSome` issues the `g` query unconditionally, before any table lookup —
`verifier_step5` and `verifier_step7` are two `ch₁` fires with the distinct statement keys
`x ≠ x'` (`keys_differ`).  The *unrestricted* `Backtrack.backTrack` instead sees both pairs at
that capacity and returns `.err` (`unrestricted_forks`).

## Which arm of `E` fires, and where

`BadEventDS.E` is **not** silent on this run, but it fires too late to save the statement:
`E_tr6` shows `E` already holds on the six-entry prefix `tr6` (entries `0–5`), via the `E_p`
arm at index `5` and **arm 3** of `BadEventDS.isDuplicatedPriorCapacity` — the *answer*
capacity of the forward query `p(s₂) = out₂` duplicates the capacity of the earlier `p⁻¹`
*answer* `s'` at index `2 < 5`.  Up to `tr5` no capacity is charged at all
(`tr5_caps_distinct`).  So the second fire at entry `7` happens on a trace where `E` has
already occurred: an `E`-conditioned per-round bound remains available, but the unconditional
`∀ x` form pinned at `VerifierQueryBound.lean:875` does not hold.

## Scope

Nothing here is used by any proof.  The pre-merge fresh-state theorems of Claim 5.21 — which
run the verifier from the default `D2SQueryState` rather than from a prover post-state — are
untouched by this run: entries `0–2` are exactly the inherited prover phase that the
fresh-state statements exclude.
-/


namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.Audit.InhVqbReroot

open OracleComp OracleSpec ProtocolSpec
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.DSTraceStorage.ListBacked
open DuplexSpongeFS.Backtrack DuplexSpongeFS.ProverTransform

/-- Ternary sponge units. -/
local instance ivrUnit : SpongeUnit (Fin 3) where
  zero := 0

/-- Width `3`, rate `1`, hence capacity `2`. -/
local instance ivrSize : SpongeSize (Fin 3) where
  N := 3
  R := 1

/-- Six rounds `[P, V, P, V, P, V]`; every prover and verifier message is a single unit. -/
def spec6 : ProtocolSpec 6 where
  dir := ![.P_to_V, .V_to_P, .P_to_V, .V_to_P, .P_to_V, .V_to_P]
  «Type» := fun _ => Fin 3

/-- Identity-like codec: `encode m = #v[m]` (onto the one-unit vectors), `decode v = v[0]`. -/
local instance ivrCodec : Codec spec6 (Fin 3) where
  proverMessageSize := fun _ => 1
  verifierMessageSize := fun _ => 1
  encode := fun _ m => #v[m]
  encode_injective := fun _ a b h => by
    exact congrArg (fun v : Vector (Fin 3) 1 => v[0]) h
  decode := fun _ v => v[0]
  decode_surjective := fun _ c => ⟨#v[c], rfl⟩

local instance ivrMsgFintype : ∀ i, Fintype (spec6.Message i) :=
  fun _ => inferInstanceAs (Fintype (Fin 3))

local instance ivrMsgDecEq : ∀ i, DecidableEq (spec6.Message i) :=
  fun _ => inferInstanceAs (DecidableEq (Fin 3))

def ch₁ : spec6.ChallengeIdx := ⟨1, rfl⟩
def ch₂ : spec6.ChallengeIdx := ⟨3, rfl⟩
def ch₃ : spec6.ChallengeIdx := ⟨5, rfl⟩
def msg₀ : spec6.MessageIdx := ⟨0, rfl⟩

/-- The exact-fit chain lengths of the three verifier message rounds: `2`, `3`, `4`. -/
theorem exactFit_values :
    exactFitBlocks (U := Fin 3) (pSpec := spec6) (δ := 1) ch₁ = 2 ∧
    exactFitBlocks (U := Fin 3) (pSpec := spec6) (δ := 1) ch₂ = 3 ∧
    exactFitBlocks (U := Fin 3) (pSpec := spec6) (δ := 1) ch₃ = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The schedule is nondegenerate, so `hRounds` is available on this bundle. -/
theorem spec6_nondegenerate : NondegenerateRounds spec6 where
  hasProverMessage := ⟨⟨0, rfl⟩⟩
  hasVerifierMessage := ⟨⟨5, rfl⟩⟩
  proverMessagePos := fun _ => Nat.one_pos
  verifierMessagePos := fun _ => Nat.one_pos
  noAdjacentVerifierMessages := by decide
  noAdjacentProverMessages := by decide

-- States are `#v[rate, cap₀, cap₁]`.

/-- Prover's first permutation input, `[salt' ‖ c']`. -/
def b₁ : CanonicalSpongeState (Fin 3) := #v[1, 0, 1]

/-- Its answer, a fresh sample. -/
def o₁' : CanonicalSpongeState (Fin 3) := #v[0, 1, 1]

/-- The adversarially chosen `p⁻¹` input, with `cap t = cap o₁'` but `t ≠ o₁'`. -/
def t : CanonicalSpongeState (Fin 3) := #v[1, 1, 1]

/-- The answer sampled for `p⁻¹(t)`; the normalized pair `(s', t)` is inverse-first forever. -/
def s' : CanonicalSpongeState (Fin 3) := #v[0, 2, 0]

/-- Verifier's first permutation input, `[salt ‖ c₀]`. -/
def s₁ : CanonicalSpongeState (Fin 3) := #v[1, 1, 0]

/-- Its answer. -/
def out₁ : CanonicalSpongeState (Fin 3) := #v[0, 0, 2]

/-- Verifier's second permutation input, `[m₁ ‖ cap out₁]`. -/
def s₂ : CanonicalSpongeState (Fin 3) := #v[2, 0, 2]

/-- Its answer, synthesized from the round-`ch₁` `g` answer; `cap out₂ = cap s'`. -/
def out₂ : CanonicalSpongeState (Fin 3) := #v[1, 2, 0]

/-- Verifier's fourth permutation input, `[m₃ ‖ cap t]` — the rerooted one. -/
def s₄ : CanonicalSpongeState (Fin 3) := #v[2, 1, 1]

/-- Capacity answered to the prover's hash query at the planted statement. -/
def c' : Vector (Fin 3) (SpongeSize.C (U := Fin 3)) := #v[0, 1]

/-- Capacity answered to the verifier's hash query at the honest statement. -/
def c₀ : Vector (Fin 3) (SpongeSize.C (U := Fin 3)) := #v[1, 0]

/-- The honest statement the verifier runs on. -/
def x : Fin 2 := 0

/-- The statement the prover planted a hash anchor at. -/
def x' : Fin 2 := 1

def tr1 : DuplexSpongeTrace (Fin 2) (Fin 3) := [⟨dsHashQuery x', c'⟩]

def tr3 : DuplexSpongeTrace (Fin 2) (Fin 3) :=
  tr1 ++ [⟨dsPermQuery b₁, o₁'⟩, ⟨dsPermInvQuery t, s'⟩]

def tr4 : DuplexSpongeTrace (Fin 2) (Fin 3) := tr3 ++ [⟨dsHashQuery x, c₀⟩]

def tr5 : DuplexSpongeTrace (Fin 2) (Fin 3) := tr4 ++ [⟨dsPermQuery s₁, out₁⟩]

def tr6 : DuplexSpongeTrace (Fin 2) (Fin 3) := tr5 ++ [⟨dsPermQuery s₂, out₂⟩]

def tr7 : DuplexSpongeTrace (Fin 2) (Fin 3) := tr6 ++ [⟨dsPermQuery s', t⟩]

/-- The honest sponge shape of the verifier's inputs (at `R = 1` the rate is the absorbed unit
and the capacity is the previous answer's capacity), plus the two planted coincidences
`cap t = cap o₁'` and `cap s₄ = cap t`. -/
theorem shape :
    s₁.capacitySegment = c₀ ∧ s₂.capacitySegment = out₁.capacitySegment ∧
    s'.capacitySegment = out₂.capacitySegment ∧ s₄.capacitySegment = t.capacitySegment ∧
    b₁.capacitySegment = c' ∧ t.capacitySegment = o₁'.capacitySegment ∧
    t ≠ o₁' ∧ s₄ ≠ t ∧ s₄ ≠ o₁' ∧ x ≠ x' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- All answer capacities of `tr5` are pairwise distinct, and each permutation *input*
capacity equals the answer capacity it was built from — the finite check behind "`E` does not
fire before entry `5`". -/
theorem tr5_caps_distinct :
    [c', o₁'.capacitySegment, s'.capacitySegment, c₀, out₁.capacitySegment].Nodup ∧
    b₁.capacitySegment = c' ∧ t.capacitySegment = o₁'.capacitySegment ∧
    s₁.capacitySegment = c₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The scan the simulator actually runs (`Backtrack.backTrackFwd`, FIX-BT). -/
abbrev BT (tr : DuplexSpongeTrace (Fin 2) (Fin 3))
    (s : CanonicalSpongeState (Fin 3)) :=
  backTrackFwd (δ := 1) (pSpec := spec6) tr (DefaultTraceDelta.ofQueryLog tr)
    (TraceNabla.ofQueryLog_isSubset tr) s (tr.length + 1)

abbrev Out :=
  ExperimentOutput (BacktrackOutput (δ := 1) (StmtIn := Fin 2) (pSpec := spec6) (U := Fin 3))

/-- The decidable projection of a scan result: the fired round, its statement key, its salt,
and the single encoded message preceding it. -/
def summary (r : Out) :
    Option (spec6.ChallengeIdx × Fin 2 × Vector (Fin 3) 1 × Option (Vector (Fin 3) 1)) :=
  match r with
  | .some out =>
      some (out.roundIdx, out.stmt, out.salt,
        if h : (0 : Fin 6) < out.roundIdx.1
          then some (out.encodedProverMessages ⟨msg₀, h⟩) else none)
  | _ => none

/-- `0` = `.err`, `1` = `.noResult`, `2` = `.some _`. -/
def tag (r : Out) : Nat :=
  match r with
  | .err => 0
  | .noResult => 1
  | .some _ => 2

/-- The Item-4(e) codec-image gate is *always* open for this codec: `encode` is onto the
one-unit vectors, so every recovered encoded message lies in `Im(φ)`.  Hence every `.some`
result of the scan is followed by the unconditional `g` query of
`ProverTransform.d2sHandleBacktrackSome`. -/
theorem codec_gate_open
    (out : BacktrackOutput (δ := 1) (StmtIn := Fin 2) (pSpec := spec6) (U := Fin 3)) :
    d2sInCodecImagePredicate (StmtIn := Fin 2) (pSpec := spec6) (U := Fin 3) out = true := by
  unfold d2sInCodecImagePredicate backtrackOutputProverMessagesInImage
  rw [List.all_eq_true]
  rintro ⟨j, hj⟩ -
  simp only [proverMessageInSerializeImage, decide_eq_true_eq]
  have hlt : j.1 < out.roundIdx.1 := of_decide_eq_true (List.mem_filter.mp hj).2
  have h01 : (0 : ℕ) < proverMessageSize (pSpec := spec6) j := Nat.one_pos
  refine ⟨(out.encodedProverMessages ⟨j, hlt⟩)[0]'h01, ?_⟩
  ext k hk
  have hk1 : k < 1 := hk
  have hk0 : k = 0 := by omega
  subst hk0
  rfl

/-! ## The prover phase (entries `0–2`) -/

/-- Entry `1`: the scan at `p(b₁)` walks the chain `[b₁]`, whose length `1` is no exact fit, so
it returns `.noResult` and the handler takes the fresh-sample branch — no `g` query, and the
rate-only cache stays empty. -/
theorem prover_p_b₁ : tag (BT tr1 b₁) = 1 := by decide

/-- Both prover samples really are fresh: `b₁` is not an input of a recorded forward pair, and
`t` is not an output of one, so the `p` and `p⁻¹` handlers both sample. -/
theorem prover_tables :
    TraceTableOps.inlu (DefaultTraceDelta.ofQueryLog tr1).p b₁ = none ∧
    TraceTableOps.outlu
      (DefaultTraceDelta.ofQueryLog (tr1 ++ [⟨dsPermQuery b₁, o₁'⟩])).p t = none := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## The verifier phase (entries `3–7`), on one answer path -/

/-- Entry `3`: the verifier's hash query misses the prover's table, so its capacity `c₀` is a
fresh sample. -/
theorem verifier_hash_miss :
    TraceTableOps.inlu (DefaultTraceDelta.ofQueryLog tr3).h x = none := by
  decide

/-- Entry `4`: `p(s₁)` pops nothing from the (empty) rate-only tail, its chain `[s₁]` is too
short to fire, and the table misses — so `out₁` is a fresh sample. -/
theorem verifier_step4 :
    popRateOnlyTailByInput (U := Fin 3) [] s₁ = none ∧
    tag (BT tr4 s₁) = 1 ∧
    TraceTableOps.inlu (DefaultTraceDelta.ofQueryLog tr4).p s₁ = none := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-- **First `ch₁` fire.**  Entry `5`: the chain `[s₁, s₂]` has `exactFitBlocks ch₁ = 2` blocks,
so the scan returns round `ch₁` at the honest key `(x, salt [1], m₁ [2])`; the codec gate is
open, so `g_{ch₁}` is queried there.  The table then misses, and `out₂` is synthesized. -/
theorem verifier_step5 :
    summary (BT tr5 s₂) = some (ch₁, x, #v[1], some #v[2]) ∧
    TraceTableOps.inlu (DefaultTraceDelta.ofQueryLog tr5).p s₂ = none := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Entry `6`: the third verifier input is `s₃ = [m₂ ‖ cap out₂] = s'`, since `m₂ = 0` and
`cap out₂ = cap s'`.  The chain `[s₁, s₂, s']` fits round `ch₂`, an honest fire at a *different*
verifier message index, and the table hit `inlu s' = some t` supplies the answer `t` without
synthesis, leaving the rate-only cache untouched. -/
theorem verifier_step6 :
    summary (BT tr6 s') = some (ch₂, x, #v[1], some #v[2]) ∧
    TraceTableOps.inlu (DefaultTraceDelta.ofQueryLog tr6).p s' = some t := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **Second `ch₁` fire — the reroot.**  Entry `7`: `s₄ = [m₃ ‖ cap t]` and `cap t = cap o₁'`,
so the forward-first index offers `(b₁, o₁')` as the unique predecessor; the scan walks
`[b₁, s₄]`, anchors at the planted `h(x') = c'`, and the length `2` is again
`exactFitBlocks ch₁`.  Round `ch₁` therefore fires a second time, at the key `(x', [1], [2])`,
and the codec gate is again open. -/
theorem verifier_step7 :
    popRateOnlyTailByInput (U := Fin 3) [] s₄ = none ∧
    summary (BT tr7 s₄) = some (ch₁, x', #v[1], some #v[2]) ∧
    TraceTableOps.inlu (DefaultTraceDelta.ofQueryLog tr7).p s₄ = none := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-- The two `ch₁` fires carry different statement keys, hence are two distinct `g` queries in
the same verifier message slot. -/
theorem keys_differ : x ≠ x' := by decide

/-- The invisibility that drives the reroot: `(s', t)` is not forward-first on `tr7` even
though the verifier's own forward entry `⟨p, s', t⟩` occurs in it, while `(b₁, o₁')` and
`(s₂, out₂)` are. -/
theorem forwardFirst_facts :
    ¬ PermutationForwardFirst tr7 s' t ∧ PermutationForwardFirst tr7 b₁ o₁' ∧
    PermutationForwardFirst tr7 s₂ out₂ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← isPermutationForwardFirst_eq_true_iff]; decide
  · rw [← isPermutationForwardFirst_eq_true_iff]; decide
  · rw [← isPermutationForwardFirst_eq_true_iff]; decide

/-- Contrast: the *unrestricted* scan sees both pairs at `cap s₄` and forks (`.err`), which
Item 4(b) would turn into an abort.  FIX-BT's forward-first filter is exactly what converts
that abort into the silent second fire above. -/
theorem unrestricted_forks :
    tag (backTrack (δ := 1) (pSpec := spec6) tr7 (DefaultTraceDelta.ofQueryLog tr7)
      (TraceNabla.ofQueryLog_isSubset tr7) s₄ (tr7.length + 1)) = 0 := by
  decide

/-! ## `E` fires at entry `5`, i.e. already on `tr6` -/

private lemma getBaseTrace_tr6 : getBaseTrace tr6 = tr6 := by
  simp +decide [getBaseTrace, getBaseTraceAux, isRedundantEntryOfPrefix, tr6, tr5, tr4, tr3, tr1,
    x, x', c', c₀, b₁, o₁', t, s', s₁, out₁, s₂, out₂]

/-- **`E` is already live one step before the reroot.**  On `tr6` the `E_p` arm fires at index
`5`: the answer capacity of `p(s₂) = out₂` is duplicated by the capacity of the earlier `p⁻¹`
*answer* `s'` at index `2` — that is arm 3 of `BadEventDS.isDuplicatedPriorCapacity`, not one
of the `j' ≤ j` input arms.  So the second `ch₁` fire at entry `7` occurs on an `E`-trace: a
per-round bound conditioned on `¬ E` is still available, while the unconditional `∀ x` form of
`isQueryBoundP_hybridGameTailO_hyb1` is refuted. -/
theorem E_tr6 : BadEventDS.E tr6 := by
  rw [BadEventDS.E_iff_EOnBase, getBaseTrace_tr6]
  refine Or.inl (Or.inr (Or.inl ?_))
  refine ⟨⟨5, by decide⟩, s'.capacitySegment, ⟨s₂, out₂, rfl, by decide⟩, ?_⟩
  exact Or.inr (Or.inr (Or.inl ⟨⟨2, by decide⟩, by decide, t, s', rfl, rfl⟩))

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.Audit.InhVqbReroot
