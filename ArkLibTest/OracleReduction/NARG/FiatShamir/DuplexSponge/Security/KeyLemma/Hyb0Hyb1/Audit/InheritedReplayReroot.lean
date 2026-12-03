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
# Audit: the `Hyb₃` verifier walk reroots onto a planted anchor

Before the global-bad bound migration, `hyb3_hyb4_indistinguishability_rate_only` stated the
*unconditional* bound `tvDist (hyb3 …) (hyb4 … d2sAlgo) ≤ hyb3Hyb4Bound U tₕ tₚ tₚᵢ L` —
CO25 Claim 5.24 — under only `IsProverQueryBound` and `NondegenerateRounds`.
The public theorems now prove the whole-execution bounds `quadraticHybridBound` and
`hyb3Hyb4GlobalBound`. This example's bad prover prefix is charged by that global event; this
module does not refute those bounds. It kernel-checks the mechanism that refutes the former
verifier-only bound: resumed from a reachable prover post-state, the
`Hyb₃` verifier's walk detaches from the honest statement and fires its round-`i₀` oracle at a
statement the prover planted, whereas `Hyb₄`'s standard Fiat–Shamir verifier
(`basicFSVerifierComp`) always queries at the honest `(stmtIn, encoded salt, messages)`.  Both
logs are part of the games' observable output, so every run reaching the reroot separates them.

## Geometry and schedule

`U = Fin 2`, `N = 5`, `R = 2` (hence `C = 3`, `K = 8`), salt length `δ = 2`; two rounds
`[P, V]` with one four-unit prover message and one one-unit verifier message.  Then
`exactFitBlocks i₀ = 3` (`exactFit_eq_three`), and the schedule is nondegenerate
(`nondegenerate`) — so the honest
walk makes exactly three forward permutation queries before the first squeeze fires `g_{i₀}`.

## The run

States are written `#v[r₀, r₁, c₀, c₁, c₂]`; `xP = 0` is the planted statement and `xH = 1` the
honest one the prover outputs.

Prover phase (`proverTrace`, entries `0–5`):

| index | query      | answer | note                                                     |
|-------|------------|--------|----------------------------------------------------------|
| `0`   | `h(xP)`    | `cP`   | the planted hash anchor                                   |
| `1`   | `p(b1)`    | `o1`   | `b1 = [salt' ‖ cP]`                                       |
| `2`   | `p(b2)`    | `o2`   | `b2 = [m' ‖ cap o1]`; write `c_B := cap o2`               |
| `3`   | `p⁻¹(t)`   | `s'`   | `cap t = c_B`, `t ≠ o2`; `(s', t)` is inverse-first       |
| `4`   | `h(xH)`    | `cH`   | the honest anchor                                         |
| `5`   | `p(s1)`    | `o`    | `cap o = cap s'` — this is where `E` fires                |

The prover then outputs `(xH, salt, m)` with `m₁m₂ := rate s'` and `m₃m₄ := [0, 0]`.

Verifier phase, inheriting that state: `h(xH)` is a table hit; `p(s1)` walks the chain `[s1]`,
too short to fire, and the table returns the prover's `o` (`step7_noResult`, `step7_hit`);
`p(s')` — the second input is `s2 = [m₁m₂ ‖ cap o] = s'` — walks `[s1, s']`, still too short,
and the table returns `t` (`step8_noResult`, `step8_hit`).

`step9_reroot` is the defect: the third input `s3 = [m₃m₄ ‖ cap t]` sits at capacity `c_B`,
where the forward-first index offers only `(b2, o2)` — the pair `(s', t)` is invisible because
that normalized pair's first raw occurrence is the prover's *inverse* query at index `3`, even
though the verifier's own forward entry `⟨p, s', t⟩` is in the trace (`forwardFirst_facts`).
The scan therefore walks `[b1, b2, s3]`, anchors at `h(xP) = cP`, and reaches exactly
`exactFitBlocks i₀ = 3` blocks, returning the **planted** tuple
`(xP, round 1, salt' = [1,1], m' = [1,0,0,0])`.  `step9_honest` is the control: replacing the
inverse-first coincidence by a fresh answer makes the very same walk fire the honest key
`(xH, …, salt = [0,0], …)`.

## `E` and the accounting

`proverTrace_E` shows the prover phase is already an `E`-event: `E_p` fires at index `5`, where
the answer capacity of `p(s1) = o` duplicates the capacity of the `p⁻¹` *answer* `s'` at index
`3` — arm 3 of `BadEventDS.isDuplicatedPriorCapacity`.  CO25's proof of Claim 5.24 charges such
runs to `E_V := E(tr_PV) ∧ ¬E(tr_P)`, which is *false* here precisely because `E(tr_P)` holds;
the frozen Lean statement is unconditional in `tvDist`, so it inherits that gap rather than
being protected by it.

## Scope

Nothing here is used by any proof.
-/


namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.Audit.InheritedReplayReroot

open OracleComp OracleSpec ProtocolSpec
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.DSTraceStorage.ListBacked
open DuplexSpongeFS.Backtrack

/-- Binary sponge units. -/
local instance i524Unit : SpongeUnit (Fin 2) where
  zero := 0

/-- Width `5`, rate `2`, hence capacity `3` and `K = |U|^C = 8`. -/
local instance i524Size : SpongeSize (Fin 2) where
  N := 5
  R := 2

/-- One four-unit prover message, then one one-unit verifier message. -/
def spec : ProtocolSpec 2 where
  dir := ![.P_to_V, .V_to_P]
  «Type» := ![Vector (Fin 2) 4, Fin 2]

local instance i524MsgSize : HasProverMessageSize spec := ⟨fun _ => 4⟩

local instance i524VMsgSize : HasVerifierMessageSize spec := ⟨fun _ => 1⟩

/-- The only verifier message round. -/
def i₀ : spec.ChallengeIdx := ⟨1, rfl⟩

/-- The only prover message. -/
def j₀ : spec.MessageIdx := ⟨0, rfl⟩

/-- The exact-fit chain length of the (only) verifier message round is `3`. -/
theorem exactFit_eq_three : exactFitBlocks (δ := 2) (pSpec := spec) (U := Fin 2) i₀ = 3 := by decide

/-- The schedule is nondegenerate, so the frozen claim's `hRounds` hypothesis is satisfied. -/
theorem nondegenerate : NondegenerateRounds spec := by
  refine ⟨⟨j₀⟩, ⟨i₀, rfl⟩, fun _ => Nat.succ_pos 3, fun _ => Nat.succ_pos 0, ?_, ?_⟩ <;>
  · intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> simp_all [spec]

/-- The statement the prover plants a hash anchor at. -/
def xP : Fin 2 := 0

/-- The honest statement, the one the prover outputs. -/
def xH : Fin 2 := 1

-- States are `#v[r₀, r₁, c₀, c₁, c₂]`.

/-- Capacity answered to the planted hash query. -/
def cP : Vector (Fin 2) (SpongeSize.C (U := Fin 2)) := #v[0, 0, 1]

/-- First planted permutation input, `[salt' ‖ cP]`. -/
def b1 : CanonicalSpongeState (Fin 2) := #v[1, 1, 0, 0, 1]

/-- Its answer. -/
def o1 : CanonicalSpongeState (Fin 2) := #v[0, 0, 0, 1, 0]

/-- Second planted permutation input, `[m' ‖ cap o1]`. -/
def b2 : CanonicalSpongeState (Fin 2) := #v[1, 0, 0, 1, 0]

/-- Its answer; `cap o2` is the branch capacity `c_B` the reroot happens at. -/
def o2 : CanonicalSpongeState (Fin 2) := #v[1, 1, 0, 1, 1]

/-- The adversarially chosen `p⁻¹` input, with `cap t = cap o2` but `t ≠ o2`. -/
def t : CanonicalSpongeState (Fin 2) := #v[0, 1, 0, 1, 1]

/-- The answer sampled for `p⁻¹(t)`; the normalized pair `(s', t)` is inverse-first forever. -/
def s' : CanonicalSpongeState (Fin 2) := #v[1, 0, 1, 0, 0]

/-- Capacity answered to the honest hash query. -/
def cH : Vector (Fin 2) (SpongeSize.C (U := Fin 2)) := #v[1, 0, 1]

/-- The verifier's first permutation input, `[salt ‖ cH]`. -/
def s1 : CanonicalSpongeState (Fin 2) := #v[0, 0, 1, 0, 1]

/-- Its answer, whose capacity collides with `cap s'` — the `E`-event. -/
def o : CanonicalSpongeState (Fin 2) := #v[0, 1, 1, 0, 0]

/-- The verifier's third permutation input, `[m₃m₄ ‖ cap t]` — the rerooted one. -/
def s3 : CanonicalSpongeState (Fin 2) := #v[0, 0, 0, 1, 1]

/-- The prover phase the verifier inherits. -/
def proverTrace : DuplexSpongeTrace (Fin 2) (Fin 2) :=
  [⟨dsHashQuery xP, cP⟩, ⟨dsPermQuery b1, o1⟩, ⟨dsPermQuery b2, o2⟩,
   ⟨dsPermInvQuery t, s'⟩, ⟨dsHashQuery xH, cH⟩, ⟨dsPermQuery s1, o⟩]

def trace1 : DuplexSpongeTrace (Fin 2) (Fin 2) :=
  proverTrace ++ [⟨dsHashQuery xH, cH⟩]

def trace2 : DuplexSpongeTrace (Fin 2) (Fin 2) := trace1 ++ [⟨dsPermQuery s1, o⟩]

def trace3 : DuplexSpongeTrace (Fin 2) (Fin 2) := trace2 ++ [⟨dsPermQuery s', t⟩]

/-- The capacity coincidences the run relies on: the planted `cap t = cap o2`, the `E`-event
`cap o = cap s'`, and the honest sponge shape of every input. -/
theorem capacity_facts :
    t ≠ o2 ∧ t.capacitySegment = o2.capacitySegment ∧
    o ≠ s' ∧ o.capacitySegment = s'.capacitySegment ∧
    s3.capacitySegment = t.capacitySegment ∧
    b2.capacitySegment = o1.capacitySegment ∧ b1.capacitySegment = cP ∧
    s1.capacitySegment = cH := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- Verifier step 7: the honest first forward query does not fire — its chain `[s1]` has one
block against the exact fit of three. -/
theorem step7_noResult :
    backTrackFwd (δ := 2) (pSpec := spec) trace1 (DefaultTraceDelta.ofQueryLog trace1)
      (TraceNabla.ofQueryLog_isSubset trace1) s1 (trace1.length + 1) = .noResult := by rfl

/-- Verifier step 7: the answer is the prover's cached `o`, a table hit. -/
theorem step7_hit :
    TraceTableOps.inlu (DefaultTraceDelta.ofQueryLog trace1).p s1 = some o := by decide

/-- Verifier step 8: the second forward query is at `s2 = [m₁m₂ ‖ cap o] = s'`; its chain
`[s1, s']` has two blocks, so still no fire. -/
theorem step8_noResult :
    backTrackFwd (δ := 2) (pSpec := spec) trace2 (DefaultTraceDelta.ofQueryLog trace2)
      (TraceNabla.ofQueryLog_isSubset trace2) s' (trace2.length + 1) = .noResult := by rfl

/-- Verifier step 8: the answer is `t`, recovered from the prover's inverse query. -/
theorem step8_hit :
    TraceTableOps.inlu (DefaultTraceDelta.ofQueryLog trace2).p s' = some t := by decide

/-- The decidable projection of a scan result: statement, round position, salt, and the
encoded prover message. -/
def proj (r : ExperimentOutput (BacktrackOutput (δ := 2) (StmtIn := Fin 2)
    (pSpec := spec) (U := Fin 2))) : Option (Fin 2 × ℕ × List (Fin 2) × List (Fin 2)) :=
  match r with
  | .some out =>
      some (out.stmt, out.roundIdx.1.1, out.salt.toList,
        (if h : (j₀.1.1 : ℕ) < out.roundIdx.1.castSucc.1 then
          (out.encodedProverMessages ⟨j₀, h⟩).toList else []))
  | _ => none

/-- **Verifier step 9: the reroot.**  The third forward query `s3 = [m₃m₄ ‖ cap t]` scans back
through the forward-first index: `(b2, o2)` is the unique visible predecessor at `c_B` (the
inverse-first `(s', t)` is invisible), then `(b1, o1)`, then the hash anchor `xP`.  The chain
has the exact-fit length `3`, so `BackTrack` returns the **planted** tuple and the round-`i₀`
oracle is queried there — while `Hyb₄`'s verifier queries at the honest statement. -/
theorem step9_reroot :
    proj (backTrackFwd (δ := 2) (pSpec := spec) trace3 (DefaultTraceDelta.ofQueryLog trace3)
      (TraceNabla.ofQueryLog_isSubset trace3) s3 (trace3.length + 1))
      = some (xP, 1, [1, 1], [1, 0, 0, 0]) := by decide

/-- The invisibility that drives the reroot: `(s', t)` is not forward-first on `trace3` even
though the verifier's own forward entry `⟨p, s', t⟩` is in it, while `(b2, o2)` is. -/
theorem forwardFirst_facts :
    ¬ PermutationForwardFirst trace3 s' t ∧ PermutationForwardFirst trace3 b2 o2 := by
  refine ⟨?_, ?_⟩
  · rw [← isPermutationForwardFirst_eq_true_iff]; decide
  · rw [← isPermutationForwardFirst_eq_true_iff]; decide

/-! ### Control: without the planted inverse-first pair the same walk fires the honest key -/

/-- A fresh answer for the verifier's second forward query, in place of the table hit `t`. -/
def u : CanonicalSpongeState (Fin 2) := #v[1, 1, 1, 1, 0]

/-- The third input on the control run, `[m₃m₄ ‖ cap u]`. -/
def s3' : CanonicalSpongeState (Fin 2) := #v[0, 0, 1, 1, 0]

def trace3' : DuplexSpongeTrace (Fin 2) (Fin 2) := trace2 ++ [⟨dsPermQuery s', u⟩]

/-- The control: with the coincidence removed, the same third query fires at the **honest**
statement `xH` and the honest salt, exactly as `Hyb₄` does. -/
theorem step9_honest :
    proj (backTrackFwd (δ := 2) (pSpec := spec) trace3' (DefaultTraceDelta.ofQueryLog trace3')
      (TraceNabla.ofQueryLog_isSubset trace3') s3' (trace3'.length + 1))
      = some (xH, 1, [0, 0], [1, 0, 0, 0]) := by decide

/-! ### The prover phase is already an `E`-event -/

/-- `E_p` at index `5` (`p(s1) = o`), whose answer capacity is duplicated by the `p⁻¹` answer
`s'` at index `3` — arm 3 of `BadEventDS.isDuplicatedPriorCapacity`. -/
theorem proverTrace_EOnBase : BadEventDS.EOnBase proverTrace := by
  refine Or.inl (Or.inr (Or.inl ⟨⟨5, by decide⟩, o.capacitySegment, ⟨s1, o, rfl, rfl⟩,
    Or.inr (Or.inr (Or.inl ⟨⟨3, by decide⟩, by decide, t, s', rfl, by decide⟩))⟩))

private lemma getBaseTrace_proverTrace : getBaseTrace proverTrace = proverTrace := by
  simp +decide [getBaseTrace, getBaseTraceAux, isRedundantEntryOfPrefix, proverTrace, xP, xH, cP,
    b1, o1, b2, o2, t, s', cH, s1, o]

/-- **The prover-phase trace is an `E`-event.**  CO25's proof of Claim 5.24 argues the
`Hyb₃`/`Hyb₄` agreement on `¬E_V` with `E_V = E(tr_PV) ∧ ¬E(tr_P)`; here `E(tr_P)` holds, so
`¬E_V` holds while the reroot above still happens.  The frozen Lean statement bounds `tvDist`
unconditionally and therefore inherits that gap. -/
theorem proverTrace_E : BadEventDS.E proverTrace := by
  rw [BadEventDS.E_iff_EOnBase, getBaseTrace_proverTrace]
  exact proverTrace_EOnBase

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.Audit.InheritedReplayReroot
