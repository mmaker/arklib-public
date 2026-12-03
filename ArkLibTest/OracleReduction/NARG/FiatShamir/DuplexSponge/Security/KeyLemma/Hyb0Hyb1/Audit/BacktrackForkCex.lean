/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents
import Init.Data.Vector.Basic
import Init.Data.Array.DecidableEq

/-!
# Audit: `BackTrack` forks on a decoy chain that CO25's family never contains

This module exhibits a concrete two-entry `(h, p, p⁻¹)`-trace on which the executable
`Backtrack.backTrack` returns `err` although the paper's bad event `E` (CO25 Def. 5.7) does not
fire.  It is the finite obstruction behind Claim 5.21: `D2SQuery`'s Item 4(b) turns `err` into an
abort, so on this trace `Hyb₁` returns `none` with probability one while `Hyb₀` never does — and
`E` cannot be blamed for the difference.

## The trace

At width `N = 3` and rate `R = 1` (capacity `C = 2`) over `U = Fin 2`:

| index | query                | answer | normalized pair | capacities             |
|-------|----------------------|--------|-----------------|------------------------|
| `0`   | `p(a₀)`              | `cur`  | `(a₀, cur)`     | in `[0,0]`, out `[0,1]`|
| `1`   | `p⁻¹(t)`             | `s'`   | `(s', t)`       | in `[0,1]`, out `[1,0]`|

`t ≠ cur` but `t.capacitySegment = cur.capacitySegment`, so at the *third* prover query `p(cur)`
the Step 2(b) lookup `predecessorCandidates tr_∇ cur.capacitySegment` returns **two** distinct
pairs — `(a₀, cur)` recorded by the forward query and `(s', t)` recorded by the inverse query —
and the single-chain linear scan classifies a fork (`backTrack_forkTrace_eq_err`).

## Why the paper's `BackTrack` does not fork here

CO25 Def. 5.3(b) requires every backtracking sequence to be **hash-anchored**: the capacity of
its first input state must be the answer of an `h`-query in the trace.  The decoy chain rooted at
`s'` has no such anchor (this trace has no `h`-entry at all), so it is not a member of
`S_BT(tr, cur)` and never reaches the `Outs` post-filter of Step 4.  Only the genuine chain
`a₀ → cur` is a member, and the paper's procedure returns its (here: failing) round parse, not
`err`.

## Why `E` cannot absorb it

`BadEventDS.isDuplicatedPriorCapacity` charges, for a query at index `j`, the *answer* capacity
against earlier answer capacities (`j' < j`, arms 1–3) and against **input** capacities of
permutation entries at `j' ≤ j` (arms 4–5).  The capacity that makes the fork possible is
`t.capacitySegment`, i.e. the *input* of the `p⁻¹` query, whose duplication with an earlier
*answer* capacity is deliberately not charged — the adversary chooses it.  Choosing the three
capacities `a₀.cap = [0,0]`, `cur.cap = s'`'s neighbour `[0,1]` and `s'.cap = [1,0]` pairwise
distinct kills every arm, and `not_E_forkTrace` proves `¬ E`.

Strengthening `E` to charge inverse-query inputs is not available:
`BadEventDS.max_probEvent_real_sigma_le_capacityCollisionBound` bounds
`Pr[E]` by a term that counts only sampled answers, and an input-charging event is not bounded
by it (an adversary may repeat inputs at will).

The theorem below is stated about the **unrestricted** `Backtrack.backTrack`, which FIX-BT keeps
intact; the simulator instead calls `Backtrack.backTrackFwd`, whose behaviour on this very trace
is recorded in `backTrackFwd_forkTrace_eq_noResult`.
-/


namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.Audit.BacktrackForkCounterexample

open OracleComp OracleSpec ProtocolSpec
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.DSTraceStorage.ListBacked DuplexSpongeFS.Backtrack

/-- Binary sponge units. -/
local instance : SpongeUnit (Fin 2) where
  zero := 0

/-- Width `3`, rate `1`, hence capacity `2` — the smallest geometry admitting three pairwise
distinct capacity segments, which is what silences `E`. -/
local instance auditSize : SpongeSize (Fin 2) where
  N := 3
  R := 1

/-- The zero-round protocol: `BackTrack`'s Step 4 round parse is never reached on this trace,
so the protocol shape is irrelevant to the counterexample. -/
def auditSpec : ProtocolSpec 0 where
  dir := ![]
  «Type» := fun i => i.elim0

local instance : HasProverMessageSize auditSpec := ⟨fun i => i.1.elim0⟩
local instance : HasVerifierMessageSize auditSpec := ⟨fun i => i.1.elim0⟩

/-- Chain start: capacity `[0,0]`. -/
def a₀ : CanonicalSpongeState (Fin 2) := #v[0, 0, 0]

/-- The state the third query asks about: capacity `[0,1]`. -/
def cur : CanonicalSpongeState (Fin 2) := #v[0, 0, 1]

/-- Adversarially chosen `p⁻¹` input: `t ≠ cur`, yet `t.capacitySegment = cur.capacitySegment`. -/
def t : CanonicalSpongeState (Fin 2) := #v[1, 0, 1]

/-- The answer the simulator samples for `p⁻¹(t)`: capacity `[1,0]`. -/
def s' : CanonicalSpongeState (Fin 2) := #v[0, 1, 0]

/-- The two-entry trace: one forward query, then one inverse query whose *input* collides with
`cur` in the capacity segment only. -/
def forkTrace : DuplexSpongeTrace Unit (Fin 2) :=
  [⟨dsPermQuery a₀, cur⟩, ⟨dsPermInvQuery t, s'⟩]

/-- The fork really is a capacity collision between two *distinct* recorded pairs. -/
theorem forkTrace_capacities :
    t ≠ cur ∧ t.capacitySegment = cur.capacitySegment ∧
      a₀.capacitySegment ≠ cur.capacitySegment ∧
      s'.capacitySegment ≠ cur.capacitySegment ∧
      a₀.capacitySegment ≠ s'.capacitySegment := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **The defect.**  On `forkTrace`, `BackTrack` at `cur` classifies a scan-time fork and returns
`err`; `D2SQuery` Item 4(b) turns this into an abort. -/
theorem backTrack_forkTrace_eq_err :
    backTrack (δ := 1) (pSpec := auditSpec)
      forkTrace (DefaultTraceDelta.ofQueryLog forkTrace)
      (TraceNabla.ofQueryLog_isSubset forkTrace) cur (forkTrace.length + 1) = .err := by rfl

/-- **The repair (FIX-BT).**  `Backtrack.backTrackFwd` — the scan `D2SQuery` and StdTrace
actually run — drops `(s', t)` from the Step 2(b) candidate set, because that pair's first raw
occurrence is the inverse query at index `1`.  The scan then walks the single genuine chain
`a₀ → cur`, finds no hash anchor for `a₀.capacitySegment`, and returns `.noResult`: no abort. -/
theorem backTrackFwd_forkTrace_eq_noResult :
    backTrackFwd (δ := 1) (pSpec := auditSpec)
      forkTrace (DefaultTraceDelta.ofQueryLog forkTrace)
      (TraceNabla.ofQueryLog_isSubset forkTrace) cur (forkTrace.length + 1) = .noResult := by rfl

/-- The pair recorded by the inverse query is exactly what the forward-first filter removes. -/
theorem forkTrace_forwardFirst :
    PermutationForwardFirst forkTrace a₀ cur ∧ ¬ PermutationForwardFirst forkTrace s' t := by
  refine ⟨?_, ?_⟩
  · rw [← isPermutationForwardFirst_eq_true_iff]; decide
  · rw [← isPermutationForwardFirst_eq_true_iff]; decide

/-- The paper's base trace of `forkTrace` is `forkTrace` itself: neither entry is redundant in
the sense of CO25 Def. 5.5, so `E` and `EOnBase` agree here. -/
private lemma getBaseTrace_forkTrace : getBaseTrace forkTrace = forkTrace := by
  simp [getBaseTrace, getBaseTraceAux, isRedundantEntryOfPrefix, forkTrace, a₀, cur, t, s']

/-- The two entries of `forkTrace`, indexed. -/
private lemma forkTrace_entry_cases (j : Fin forkTrace.length) :
    ((j : ℕ) = 0 ∧ forkTrace[j] = ⟨dsPermQuery a₀, cur⟩) ∨
    ((j : ℕ) = 1 ∧ forkTrace[j] = ⟨dsPermInvQuery t, s'⟩) := by
  obtain ⟨jv, hjv⟩ := j
  have hjv' : jv < 2 := hjv
  interval_cases jv
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Every capacity `isDuplicatedPriorCapacity` can charge on `forkTrace` is an **answer**
capacity: `a₀`'s (as the input of the forward query at index `0`, arm 4) or `cur`'s, which is also
`t`'s (arms 2 and 5, only from index `1`).  `s'`'s capacity is never charged, and neither is
`t`'s in its role as the *input* of the inverse query. -/
private lemma isDup_imp {j : Fin forkTrace.length}
    {cap : Vector (Fin 2) (SpongeSize.C (U := Fin 2))}
    (hd : BadEventDS.isDuplicatedPriorCapacity forkTrace j cap) :
    cap = a₀.capacitySegment ∨ ((j : ℕ) = 1 ∧ cap = cur.capacitySegment) := by
  have hjlt : (j : ℕ) < 2 := j.isLt
  rcases hd with ⟨j', hlt, st, hj'⟩ | ⟨j', hlt, s1, s2, hj', hc⟩ | ⟨j', hlt, s1, s2, hj', hc⟩
    | ⟨j', hle, s1, s2, hj', hc⟩ | ⟨j', hle, s1, s2, hj', hc⟩
  · rcases forkTrace_entry_cases j' with ⟨-, he⟩ | ⟨-, he⟩ <;>
      · have h := he.symm.trans hj'
        simp at h
  · have hlt' : (j' : ℕ) < (j : ℕ) := hlt
    rcases forkTrace_entry_cases j' with ⟨hj0, he⟩ | ⟨hj1, he⟩
    · have h := he.symm.trans hj'
      simp only [Sigma.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, add_apply_inr, add_apply_inl,
        heq_eq_eq] at h
      obtain ⟨-, rfl⟩ := h
      exact Or.inr ⟨by omega, hc.symm⟩
    · have h := he.symm.trans hj'
      simp at h
  · have hlt' : (j' : ℕ) < (j : ℕ) := hlt
    rcases forkTrace_entry_cases j' with ⟨hj0, he⟩ | ⟨hj1, he⟩
    · have h := he.symm.trans hj'
      simp at h
    · omega
  · rcases forkTrace_entry_cases j' with ⟨hj0, he⟩ | ⟨hj1, he⟩
    · have h := he.symm.trans hj'
      simp only [Sigma.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, add_apply_inr, add_apply_inl,
        heq_eq_eq] at h
      obtain ⟨rfl, -⟩ := h
      exact Or.inl hc.symm
    · have h := he.symm.trans hj'
      simp at h
  · have hle' : (j' : ℕ) ≤ (j : ℕ) := hle
    rcases forkTrace_entry_cases j' with ⟨hj0, he⟩ | ⟨hj1, he⟩
    · have h := he.symm.trans hj'
      simp at h
    · have h := he.symm.trans hj'
      simp only [Sigma.mk.injEq, Sum.inr.injEq, add_apply_inr, heq_eq_eq] at h
      obtain ⟨rfl, -⟩ := h
      refine Or.inr ⟨by omega, ?_⟩
      rw [← hc]
      decide

/-- **`E` is silent on the fork trace.**  Every capacity the event could charge is an *answer*
capacity, and the three answer capacities of `forkTrace` are pairwise distinct; the capacity that
creates the fork is `t.capacitySegment`, the adversary-chosen *input* of the `p⁻¹` query. -/
private lemma not_EOnBase_forkTrace : ¬ BadEventDS.EOnBase forkTrace := by
  rintro ((⟨j, cap, ⟨st, hj⟩, -⟩ | ⟨j, cap, ⟨sIn, sOut, hj, hcap⟩, hd⟩ |
      ⟨j, cap, ⟨sOut, sIn, hj, hcap⟩, hd⟩) | ⟨j, sIn, sOut, hfun⟩)
  · rcases forkTrace_entry_cases j with ⟨-, he⟩ | ⟨-, he⟩ <;>
      · have h := he.symm.trans hj
        simp at h
  · rcases forkTrace_entry_cases j with ⟨hj0, he⟩ | ⟨hj1, he⟩
    · have h := he.symm.trans hj
      simp only [Sigma.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, add_apply_inr, add_apply_inl,
        heq_eq_eq] at h
      obtain ⟨-, rfl⟩ := h
      subst hcap
      rcases isDup_imp hd with h | ⟨h1, -⟩
      · exact absurd h (by decide)
      · omega
    · have h := he.symm.trans hj
      simp at h
  · rcases forkTrace_entry_cases j with ⟨hj0, he⟩ | ⟨hj1, he⟩
    · have h := he.symm.trans hj
      simp at h
    · have h := he.symm.trans hj
      simp only [Sigma.mk.injEq, Sum.inr.injEq, add_apply_inr, heq_eq_eq] at h
      obtain ⟨-, rfl⟩ := h
      subst hcap
      rcases isDup_imp hd with h | ⟨-, h⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · rcases hfun with ⟨hj, j', hlt, -⟩ | ⟨hj, j', hlt, hsub⟩
    · rcases forkTrace_entry_cases j with ⟨hj0, he⟩ | ⟨hj1, he⟩
      · have hlt' : (j' : ℕ) < (j : ℕ) := hlt
        omega
      · have h := he.symm.trans hj
        simp at h
    · rcases forkTrace_entry_cases j with ⟨hj0, he⟩ | ⟨hj1, he⟩
      · have h := he.symm.trans hj
        simp at h
      · have h := he.symm.trans hj
        simp only [Sigma.mk.injEq, Sum.inr.injEq, add_apply_inr, heq_eq_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hlt' : (j' : ℕ) < (j : ℕ) := hlt
        rcases forkTrace_entry_cases j' with ⟨hj'0, he'⟩ | ⟨hj'1, he'⟩
        · rcases hsub with ⟨s1, hj'', -⟩ | ⟨s2, hj'', -⟩
          · have h' := he'.symm.trans hj''
            simp at h'
          · have h' := he'.symm.trans hj''
            simp only [Sigma.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, add_apply_inr, add_apply_inl,
              heq_eq_eq] at h'
            obtain ⟨-, h'⟩ := h'
            exact absurd h' (by decide)
        · omega

/-- **`E` does not fire on the fork trace.** -/
theorem not_E_forkTrace : ¬ BadEventDS.E forkTrace := by
  rw [BadEventDS.E_iff_EOnBase, getBaseTrace_forkTrace]
  exact not_EOnBase_forkTrace

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.Audit.BacktrackForkCounterexample
