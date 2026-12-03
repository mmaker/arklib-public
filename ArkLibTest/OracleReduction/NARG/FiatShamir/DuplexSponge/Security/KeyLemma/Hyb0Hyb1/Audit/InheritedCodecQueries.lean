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
# Audit: six verifier message-oracle fires where the paper's count gives four

CO25's proof of Claim 5.22 argues that the argument verifier makes one query to each verifier
message
oracle, and the Lean route to `hyb1_hyb2_indistinguishability`
(`Security/KeyLemma/Hyb1Hyb2Indistinguishability.lean:85`) inherits that
count through `hyb1_hyb2_indistinguishability_of_verifier_count`
(`Hyb1Hyb2Indistinguishability.lean:48`), whose
hypothesis `hcount` is exactly
the removed `isQueryBoundP_hybridGameTailO_hyb1`: *every* `HybProverOutcome x`
and *every* verifier message index `i` give at most one
`i`-slot query.  This module exhibits an inherited-state verifier walk on which the honest
schedule's four fires become **six**, with the extra two at fresh keys — so the counting route
cannot be closed as stated, in the total count as well as per round.

## Geometry and schedule

`U = Fin 2`, `N = 5`, `R = 2` (hence `C = 3`, `K = 8`), salt length `δ = 0`; eight rounds
`[P, V, P, V, P, V, P, V]` with two-unit prover messages, two-unit verifier messages `ch₁, ch₂, ch₃`
and a six-unit verifier message `ch₄`.  Every absorb position is then an exact fit —
`exactFitBlocks = 1, 2, 3, 4` (`exactFit_values`) — and `ch₄` is a three-block squeeze while
the others are single-block (`squeeze_blocks`).  The schedule is nondegenerate
(`nondegenerate`).

## The run

States are written `#v[r₀, r₁, c₀, c₁, c₂]`; `x = 0` is the prover's output statement and
`x'' = 1` the planted anchor.  The prover phase is tiny — `tₚ = 0`, `tₕ = 1`, `tₚᵢ = 1`:

| index | query      | answer | note                                                 |
|-------|------------|--------|------------------------------------------------------|
| `0`   | `h(x'')`   | `c''`  | the planted hash anchor                               |
| `1`   | `p⁻¹(t)`   | `s3`   | `cap t = c''`; `(s3, t)` is inverse-first forever     |

Verifier phase, after `h(x) = c`:

* `q1 p(s1)` → chain `[s1]` fires `ch₁` at `x` (`fire_q1`);
* `q2 p(s2)` → chain `[s1, s2]` fires `ch₂` at `x` (`fire_q2`);
* `q3 p(s3)` → chain `[s1, s2, s3]` fires `ch₃` at `x`, and only *afterwards* does the table
  hit `inlu s3 = some t` supply the answer — `ProverTransform.d2sHandleBacktrackSome` issues
  and logs the `g` query unconditionally, before consulting the table (`fire_q3`);
* `q4 p(s4)` with `s4 = [m₄ ‖ cap t] = [m₄ ‖ c'']` — **the reroot**: the pair `(s3, t)` is
  invisible to the forward-first index (`forwardFirst_facts`), so the scan anchors at `x''`
  with the one-block chain `[s4]` and fires `ch₁` **again**, at the fresh key `x''`
  (`fire_q4`);
* `q5 p(out₄)` fires `ch₂` at `x''` (`fire_q5`) and `q6 p(out₅)` fires `ch₃` at `x''`
  (`fire_q6`).

Six fires with six distinct keys — two per round `ch₁, ch₂, ch₃`, distinguished by
`x ≠ x''` (`keys_differ`).  The control `fire_q4_honest` shows the honest walk: without the
planted coincidence at `q3`, the fourth query fires `ch₄` at `x` and positions `5, 6` are the
two squeeze continuations of `ch₄`, which `d2sHandleForwardPermQuery` serves from the rate-only
tail before ever reaching `backTrackFwd` — four fires in total.

## On the block counts

`squeeze_blocks` is the side fact that `ch₄` alone is a multi-block squeeze; it is what makes
the honest positions `5` and `6` tail pops rather than scans.  It is proved here from
`Nat.ceil_eq_iff` on the `ℚ`-valued ceiling inside `ProtocolSpec.Lᵥᵢ` — no `native_decide`, and
no appeal to the block-count arithmetic modules.  The six-fire facts themselves do not depend
on it: `fire_q1`–`fire_q6` are statements about `backTrackFwd` alone.

## Scope

Nothing here is used by any proof.  The pre-merge fresh-state theorems of Claim 5.21 are
untouched: entries `0–1` are exactly the inherited prover phase those statements exclude, and
with an empty prover phase the same walk fires four times.
-/


namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.Audit.InheritedCodecQueries

open OracleComp OracleSpec ProtocolSpec
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.DSTraceStorage.ListBacked
open DuplexSpongeFS.Backtrack

/-- Binary sponge units. -/
local instance i522Unit : SpongeUnit (Fin 2) where
  zero := 0

/-- Width `5`, rate `2`, hence capacity `3` and `K = |U|^C = 8`. -/
local instance i522Size : SpongeSize (Fin 2) where
  N := 5
  R := 2

/-- Eight rounds; four two-unit prover messages, three two-unit verifier messages and one six-unit
verifier message. -/
def spec : ProtocolSpec 8 where
  dir := ![.P_to_V, .V_to_P, .P_to_V, .V_to_P, .P_to_V, .V_to_P, .P_to_V, .V_to_P]
  «Type» := ![Vector (Fin 2) 2, Vector (Fin 2) 2, Vector (Fin 2) 2, Vector (Fin 2) 2,
    Vector (Fin 2) 2, Vector (Fin 2) 2, Vector (Fin 2) 2, Vector (Fin 2) 6]

local instance i522MsgSize : HasProverMessageSize spec := ⟨fun _ => 2⟩

local instance i522VMsgSize : HasVerifierMessageSize spec := ⟨fun i => if i.1.1 = 7 then 6 else 2⟩

def ch₁ : spec.ChallengeIdx := ⟨1, rfl⟩
def ch₂ : spec.ChallengeIdx := ⟨3, rfl⟩
def ch₃ : spec.ChallengeIdx := ⟨5, rfl⟩
def ch₄ : spec.ChallengeIdx := ⟨7, rfl⟩
def msg₁ : spec.MessageIdx := ⟨0, rfl⟩
def msg₂ : spec.MessageIdx := ⟨2, rfl⟩
def msg₃ : spec.MessageIdx := ⟨4, rfl⟩
def msg₄ : spec.MessageIdx := ⟨6, rfl⟩

/-- Every absorb position is an exact fit: the chain lengths are `1, 2, 3, 4`. -/
theorem exactFit_values :
    exactFitBlocks (δ := 0) (pSpec := spec) (U := Fin 2) ch₁ = 1 ∧
    exactFitBlocks (δ := 0) (pSpec := spec) (U := Fin 2) ch₂ = 2 ∧
    exactFitBlocks (δ := 0) (pSpec := spec) (U := Fin 2) ch₃ = 3 ∧
    exactFitBlocks (δ := 0) (pSpec := spec) (U := Fin 2) ch₄ = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- `ch₄` is a three-block squeeze; `ch₁, ch₂, ch₃` are single-block.  Hence on the honest walk
the fifth and sixth forward queries are `ch₄` squeeze continuations, served from the rate-only
tail by `d2sHandleForwardPermQuery` before `backTrackFwd` is consulted at all. -/
theorem squeeze_blocks :
    spec.Lᵥᵢ (U := Fin 2) ch₁ = 1 ∧ spec.Lᵥᵢ (U := Fin 2) ch₂ = 1 ∧
      spec.Lᵥᵢ (U := Fin 2) ch₃ = 1 ∧ spec.Lᵥᵢ (U := Fin 2) ch₄ = 3 := by
  have h1 : ⌈((2 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have h3 : ⌈((6 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h1
  · exact h1
  · exact h1
  · exact h3

/-- The schedule is nondegenerate, so `hRounds` is available on this bundle. -/
theorem nondegenerate : NondegenerateRounds spec := by
  refine ⟨⟨msg₁⟩, ⟨ch₄, rfl⟩, fun _ => Nat.succ_pos 1, fun i => ?_, ?_, ?_⟩
  · have h : verifierMessageSize (pSpec := spec) i = if i.1.1 = 7 then 6 else 2 := rfl
    rw [h]; split <;> omega
  all_goals
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> simp_all [spec]

/-- The prover's output statement, which the honest verifier walk anchors at. -/
def x : Fin 2 := 0

/-- The statement the prover planted a hash anchor at. -/
def x'' : Fin 2 := 1

-- Capacities and states are `#v[r₀, r₁, c₀, c₁, c₂]`.

/-- Capacity answered to the verifier's hash query at `x`. -/
def c : Vector (Fin 2) (SpongeSize.C (U := Fin 2)) := #v[0, 0, 0]

/-- Capacity answered to the prover's planted hash query at `x''`. -/
def c'' : Vector (Fin 2) (SpongeSize.C (U := Fin 2)) := #v[1, 1, 1]

/-- The verifier's first permutation input, `[m₁ ‖ c]`. -/
def s1 : CanonicalSpongeState (Fin 2) := #v[0, 1, 0, 0, 0]

/-- Its answer. -/
def out₁ : CanonicalSpongeState (Fin 2) := #v[1, 0, 0, 0, 1]

/-- The second input, `[m₂ ‖ cap out₁]`. -/
def s2 : CanonicalSpongeState (Fin 2) := #v[1, 1, 0, 0, 1]

/-- Its answer. -/
def out₂ : CanonicalSpongeState (Fin 2) := #v[0, 0, 0, 1, 0]

/-- The third input, `[m₃ ‖ cap out₂]` — planted to equal the prover's `p⁻¹` answer. -/
def s3 : CanonicalSpongeState (Fin 2) := #v[0, 1, 0, 1, 0]

/-- The prover's `p⁻¹` input, with `cap t = c''`. -/
def t : CanonicalSpongeState (Fin 2) := #v[1, 0, 1, 1, 1]

/-- The fourth input, `[m₄ ‖ cap t]` — the rerooted one. -/
def s4 : CanonicalSpongeState (Fin 2) := #v[0, 0, 1, 1, 1]

/-- Its answer, the first squeeze continuation on the honest schedule. -/
def out₄ : CanonicalSpongeState (Fin 2) := #v[1, 0, 0, 1, 1]

/-- The next answer, the second squeeze continuation on the honest schedule. -/
def out₅ : CanonicalSpongeState (Fin 2) := #v[1, 1, 1, 0, 0]

/-- Control run: a fresh answer at the third query, in place of the planted match. -/
def out₃' : CanonicalSpongeState (Fin 2) := #v[0, 1, 1, 0, 1]

/-- Control run: the fourth input, `[m₄ ‖ cap out₃']`. -/
def s4' : CanonicalSpongeState (Fin 2) := #v[0, 0, 1, 0, 1]

/-- The honest sponge shape of every input, and the two planted coincidences. -/
theorem shape :
    s1.capacitySegment = c ∧ s2.capacitySegment = out₁.capacitySegment ∧
    s3.capacitySegment = out₂.capacitySegment ∧ t.capacitySegment = c'' ∧
    s4.capacitySegment = t.capacitySegment ∧ s4'.capacitySegment = out₃'.capacitySegment ∧
    s4 ≠ t ∧ out₄ ≠ s3 ∧ out₅ ≠ s3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The prover phase: one hash anchor and one inverse-first planted pair.  `tₚ = 0`. -/
def proverTrace : DuplexSpongeTrace (Fin 2) (Fin 2) :=
  [⟨dsHashQuery x'', c''⟩, ⟨dsPermInvQuery t, s3⟩]

def tr1 : DuplexSpongeTrace (Fin 2) (Fin 2) := proverTrace ++ [⟨dsHashQuery x, c⟩]
def tr2 : DuplexSpongeTrace (Fin 2) (Fin 2) := tr1 ++ [⟨dsPermQuery s1, out₁⟩]
def tr3 : DuplexSpongeTrace (Fin 2) (Fin 2) := tr2 ++ [⟨dsPermQuery s2, out₂⟩]
def tr4 : DuplexSpongeTrace (Fin 2) (Fin 2) := tr3 ++ [⟨dsPermQuery s3, t⟩]
def tr5 : DuplexSpongeTrace (Fin 2) (Fin 2) := tr4 ++ [⟨dsPermQuery s4, out₄⟩]
def tr6 : DuplexSpongeTrace (Fin 2) (Fin 2) := tr5 ++ [⟨dsPermQuery out₄, out₅⟩]

/-- Control run: the fourth trace with a fresh answer at the third query. -/
def tr4' : DuplexSpongeTrace (Fin 2) (Fin 2) := tr3 ++ [⟨dsPermQuery s3, out₃'⟩]

/-- The decidable projection of a scan result: statement, round position, salt, and the
encoded messages of rounds `0, 2, 4, 6` that precede the fired round. -/
def proj (r : ExperimentOutput (BacktrackOutput (δ := 0) (StmtIn := Fin 2)
    (pSpec := spec) (U := Fin 2))) :
    Option (Fin 2 × ℕ × List (Fin 2) × List (List (Fin 2))) :=
  match r with
  | .some out =>
      some (out.stmt, out.roundIdx.1.1, out.salt.toList,
        [msg₁, msg₂, msg₃, msg₄].filterMap fun j =>
          if h : (j.1.1 : ℕ) < out.roundIdx.1.castSucc.1 then
            some (out.encodedProverMessages ⟨j, h⟩).toList else none)
  | _ => none

/-- The scan the simulator actually runs, projected. -/
def run (tr : DuplexSpongeTrace (Fin 2) (Fin 2)) (s : CanonicalSpongeState (Fin 2)) :=
  proj (backTrackFwd (δ := 0) (pSpec := spec) tr (DefaultTraceDelta.ofQueryLog tr)
    (TraceNabla.ofQueryLog_isSubset tr) s (tr.length + 1))

/-- **Fire 1**: `q1` fires `ch₁` at the honest key `(x, [], m₁)`. -/
theorem fire_q1 : run tr1 s1 = some (x, 1, [], [[0, 1]]) := by decide

/-- **Fire 2**: `q2` fires `ch₂` at `(x, [], m₁, m₂)`. -/
theorem fire_q2 : run tr2 s2 = some (x, 3, [], [[0, 1], [1, 1]]) := by decide

/-- **Fire 3**: `q3` fires `ch₃` at `(x, [], m₁, m₂, m₃)`; the `g` query is issued and logged
by `d2sHandleBacktrackSome` and only *then* does the table hit `inlu s3 = some t` supply the
permutation answer, so the fire counts even though no fresh state is sampled. -/
theorem fire_q3 : run tr3 s3 = some (x, 5, [], [[0, 1], [1, 1], [0, 1]]) ∧
    TraceTableOps.inlu (DefaultTraceDelta.ofQueryLog tr3).p s3 = some t := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **Fire 4 — the reroot**: `(s3, t)` is invisible to the forward-first index, so the scan at
`s4 = [m₄ ‖ cap t]` anchors at `x''` with the one-block chain `[s4]` and fires `ch₁` a second
time, at the fresh key `(x'', [], m₄)`. -/
theorem fire_q4 : run tr4 s4 = some (x'', 1, [], [[0, 0]]) := by decide

/-- **Fire 5**: what the honest schedule spends on the *first squeeze continuation* of `ch₄`
becomes, on the rerooted chain `[s4, out₄]`, a second `ch₂` fire at `(x'', [], m₄, rate
out₄)`. -/
theorem fire_q5 : run tr5 out₄ = some (x'', 3, [], [[0, 0], [1, 0]]) := by decide

/-- **Fire 6**: likewise the second squeeze continuation becomes a second `ch₃` fire, on the
chain `[s4, out₄, out₅]`, at `(x'', [], m₄, rate out₄, rate out₅)`. -/
theorem fire_q6 : run tr6 out₅ = some (x'', 5, [], [[0, 0], [1, 0], [1, 1]]) := by decide

/-- Control — the honest walk.  With no planted match at `q3`, the fourth query fires `ch₄` at
`(x, [], m₁..m₄)`; since `ch₄`'s squeeze is three blocks (`squeeze_blocks`), positions `5` and
`6` are tail pops and never reach `backTrackFwd`.  Four fires, one per round. -/
theorem fire_q4_honest :
    run tr4' s4' = some (x, 7, [], [[0, 1], [1, 1], [0, 1], [0, 0]]) := by decide

/-- The invisibility that drives the reroot: the normalized pair `(s3, t)` is not forward-first
on `tr4`, even though the verifier's own forward entry `⟨p, s3, t⟩` is in it, while `(s2, out₂)`
and `(s4, out₄)` are. -/
theorem forwardFirst_facts :
    ¬ PermutationForwardFirst tr4 s3 t ∧ PermutationForwardFirst tr4 s2 out₂ ∧
    PermutationForwardFirst tr5 s4 out₄ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← isPermutationForwardFirst_eq_true_iff]; decide
  · rw [← isPermutationForwardFirst_eq_true_iff]; decide
  · rw [← isPermutationForwardFirst_eq_true_iff]; decide

/-- The six keys are pairwise distinct: rounds `ch₁, ch₂, ch₃` each fired twice, at the two
distinct statements `x ≠ x''`. -/
theorem keys_differ : x ≠ x'' := by decide

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.Audit.InheritedCodecQueries
