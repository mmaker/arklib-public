/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.ProverTransform
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.TraceTransform

/-!
# Definition and analysis of bad events

This file contains the definition and analysis of bad events for the analysis of duplex sponge
Fiat-Shamir, following Section 5.6 in the paper.

## Predicate organization

The bad-event surface mirrors the paper definitions directly:

- **Trace-only events (Def 5.7):** `E_h` / `E_p` / `E_pinv` / `capacitySegmentDup` (paper
  `E_h ∨ E_p ∨ E_{p⁻¹}`) / `E_func` / `E`.
- **Collision family (Def 5.9):** `collisionFwdFwd` / `collisionBwdBwd` / `collisionFwdBwd` /
  `collisionBwdFwd` / `collisionPerm`, with paper aliases `E_col_p` / `E_col_pinv` /
  `E_col_p_pinv` / `E_col_pinv_p` / `E_prp`.
- **BackTrack-family events (Defs 5.11, 5.13, 5.15):** `E_inv`, `E_fork` (with subcases
  `E_fork_h`, `E_fork_p`, `E_fork_h_p`), and `E_time` (with subcases `E_time_h`, `E_time_p`).
  These take `(S_BT : Backtrack.S_BT trace state)` as an explicit parameter and quantify over
  the family `S_BT.seqFamily` and the index-list family `Backtrack.J_BT S_BT` [CO25, Defs 5.3 &
  5.4].

Lemmas `not_E_inv_of_not_E` / `not_E_time_of_not_E` are the paper-faithful
"if `E(tr) = 0` then
the BackTrack-family event vanishes" statements.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS

/-! ## Definition 5.5 and Definition 5.6 - Redundant entries in a trace -/
section BaseTrace

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U]

/-- **[CO25, Definition 5.5]** Redundancy test for a new entry against a prefix of the trace -/
def isRedundantEntryOfPrefix
    (pref : QueryLog (duplexSpongeOracle StmtIn U))
    (entry : Sigma (duplexSpongeOracle StmtIn U)) : Prop :=
  match entry with
  | ⟨.inl stmt, capSeg⟩ =>
      ⟨.inl stmt, capSeg⟩ ∈ pref
  | ⟨.inr (.inl stateIn), stateOut⟩ =>
      ⟨.inr (.inl stateIn), stateOut⟩ ∈ pref
      ∨ ⟨.inr (.inr stateOut), stateIn⟩ ∈ pref
  | ⟨.inr (.inr stateOut), stateIn⟩ =>
      ⟨.inr (.inr stateOut), stateIn⟩ ∈ pref
      ∨ ⟨.inr (.inl stateIn), stateOut⟩ ∈ pref

/-- **[CO25, Definition 5.6]** Base trace `tr̄` side condition.
`hasNoRedundantEntries log` holds iff no entry of `log` is redundant in the sense of
Definition 5.5. The base trace `tr̄ = getBaseTrace log` satisfies this predicate;
the predicate alone does not characterize that sub-log. -/
def hasNoRedundantEntries (log : QueryLog (duplexSpongeOracle StmtIn U)) : Prop :=
  ∀ i : ℕ, ∀ hi : i < log.length,
    ¬ isRedundantEntryOfPrefix (log.take i) log[i]

omit [SpongeUnit U] in
private lemma noRedundantEntryDS_nil : hasNoRedundantEntries (StmtIn := StmtIn) (U := U) [] := by
  intro i hi _
  exact (Nat.not_lt_zero i) hi

omit [SpongeUnit U] in
private lemma noRedundantEntryDS_append_singleton
    (acc : QueryLog (duplexSpongeOracle StmtIn U))
    (entry : Sigma (duplexSpongeOracle StmtIn U))
    (hAcc : hasNoRedundantEntries acc)
    (hEntry : ¬ isRedundantEntryOfPrefix acc entry) :
    hasNoRedundantEntries (acc ++ [entry]) := by
  intro i hi
  have hi' : i < acc.length + 1 := by
    rw [List.length_append, List.length_singleton] at hi
    exact hi
  by_cases hlt : i < acc.length
  · have hOld :
      ¬ isRedundantEntryOfPrefix (acc.take i) acc[i] := hAcc i hlt
    simp only [List.take_append_of_le_length (Nat.le_of_lt hlt), List.getElem_append_left hlt]
    exact hOld
  · have hEq : i = acc.length := Nat.eq_of_lt_succ_of_not_lt hi' hlt
    subst hEq
    revert hEntry
    simp [isRedundantEntryOfPrefix]

noncomputable def getBaseTraceAux
    (remaining : QueryLog (duplexSpongeOracle StmtIn U))
    (acc : QueryLog (duplexSpongeOracle StmtIn U)) :
    QueryLog (duplexSpongeOracle StmtIn U) := by
  classical
  exact match remaining with
  | [] => acc
  | entry :: rest =>
      if hRed : isRedundantEntryOfPrefix acc entry then
        getBaseTraceAux rest acc
      else
        getBaseTraceAux rest (acc ++ [entry])

omit [SpongeUnit U] in
private lemma getBaseTraceAux_noRedundant
    (remaining : QueryLog (duplexSpongeOracle StmtIn U))
    (acc : QueryLog (duplexSpongeOracle StmtIn U))
    (hAcc : hasNoRedundantEntries acc) :
    hasNoRedundantEntries (getBaseTraceAux remaining acc) := by
  classical
  induction remaining generalizing acc with
  | nil => exact hAcc
  | cons entry rest ih =>
      by_cases hRed : isRedundantEntryOfPrefix acc entry
      · simp only [getBaseTraceAux, hRed, ↓reduceDIte]
        exact ih acc hAcc
      · let hAcc' := noRedundantEntryDS_append_singleton acc entry hAcc hRed
        simp only [getBaseTraceAux, hRed, ↓reduceDIte]
        exact ih (acc ++ [entry]) hAcc'

/-- **[CO25, Definition 5.6]** Compute the base trace `tr̄` of a duplex-sponge query-answer trace by
removing all redundant entries (in the sense of Definition 5.5). -/
noncomputable def getBaseTrace
    (log : QueryLog (duplexSpongeOracle StmtIn U)) :
    QueryLog (duplexSpongeOracle StmtIn U) :=
  getBaseTraceAux log []

omit [SpongeUnit U] in
lemma getBaseTrace_noRedundant
    (log : QueryLog (duplexSpongeOracle StmtIn U)) :
    hasNoRedundantEntries (getBaseTrace log) :=
  getBaseTraceAux_noRedundant log [] (noRedundantEntryDS_nil (StmtIn := StmtIn) (U := U))

/-! ### Structural lemmas about `getBaseTrace` (membership / order bridge)

These connect the *external* `trace` (where backtrack sequences live) to its base trace `tr̄`
(`getBaseTrace`, where the bad events `capacitySegmentDup`/`E_func` are evaluated).  They are
used by the toolbox lemmas (B1)/(B2) and Lemmas 5.12/5.14/5.16. -/

omit [SpongeUnit U] in
/-- Redundancy is monotone in the prefix: enlarging the prefix can only make an entry *more*
redundant. -/
private lemma isRedundantEntryOfPrefix_mono
    {acc acc' : QueryLog (duplexSpongeOracle StmtIn U)}
    {entry : Sigma (duplexSpongeOracle StmtIn U)}
    (hsub : acc ⊆ acc')
    (h : isRedundantEntryOfPrefix acc entry) : isRedundantEntryOfPrefix acc' entry := by
  obtain ⟨q, r⟩ := entry
  match q with
  | .inl stmt =>
      exact hsub h
  | .inr (.inl stateIn) =>
      rcases h with h | h
      · exact Or.inl (hsub h)
      · exact Or.inr (hsub h)
  | .inr (.inr stateOut) =>
      rcases h with h | h
      · exact Or.inl (hsub h)
      · exact Or.inr (hsub h)

omit [SpongeUnit U] in
/-- The accumulator is a prefix of `getBaseTraceAux` (entries are only ever appended). -/
lemma getBaseTraceAux_prefix
    (remaining acc : QueryLog (duplexSpongeOracle StmtIn U)) :
    acc <+: getBaseTraceAux remaining acc := by
  classical
  induction remaining generalizing acc with
  | nil => simp [getBaseTraceAux]
  | cons entry rest ih =>
      by_cases hRed : isRedundantEntryOfPrefix acc entry
      · simp only [getBaseTraceAux, hRed, ↓reduceDIte]
        exact ih acc
      · simp only [getBaseTraceAux, hRed, ↓reduceDIte]
        exact (List.prefix_append acc [entry]).trans (ih (acc ++ [entry]))

omit [SpongeUnit U] in
/-- Entries already in the accumulator survive `getBaseTraceAux`. -/
lemma mem_getBaseTraceAux_of_mem_acc
    (remaining acc : QueryLog (duplexSpongeOracle StmtIn U))
    {e : Sigma (duplexSpongeOracle StmtIn U)}
    (he : e ∈ acc) : e ∈ getBaseTraceAux remaining acc :=
  (getBaseTraceAux_prefix remaining acc).sublist.subset he

omit [SpongeUnit U] in
/-- `getBaseTraceAux` is a fold: processing `l₁ ++ l₂` is processing `l₂` after `l₁`. -/
lemma getBaseTraceAux_append
    (l₁ l₂ acc : QueryLog (duplexSpongeOracle StmtIn U)) :
    getBaseTraceAux (l₁ ++ l₂) acc = getBaseTraceAux l₂ (getBaseTraceAux l₁ acc) := by
  classical
  induction l₁ generalizing acc with
  | nil => simp [getBaseTraceAux]
  | cons entry rest ih =>
      by_cases hRed : isRedundantEntryOfPrefix acc entry
      · simp only [List.cons_append, getBaseTraceAux, hRed, ↓reduceDIte]
        exact ih acc
      · simp only [List.cons_append, getBaseTraceAux, hRed, ↓reduceDIte]
        exact ih (acc ++ [entry])

omit [SpongeUnit U] in
/-- A nonredundant terminal occurrence is retained as the terminal base-trace entry.  This is the
trace bridge used by the stopped rate-only runner: after it materializes one new cache-tail
mapping, the first-bad calculation can point to that exact final base entry. -/
lemma getBaseTrace_append_singleton_of_not_redundant
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (entry : Sigma (duplexSpongeOracle StmtIn U))
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace trace) entry) :
    getBaseTrace (trace ++ [entry]) = getBaseTrace trace ++ [entry] := by
  classical
  have hnr' : ¬ isRedundantEntryOfPrefix (getBaseTraceAux trace []) entry := by
    simpa only [getBaseTrace] using hnr
  unfold getBaseTrace
  rw [getBaseTraceAux_append]
  simp only [getBaseTraceAux, hnr', ↓reduceDIte]

omit [SpongeUnit U] in
/-- Repeating an entry which is already present in the base trace leaves the base trace
unchanged.  This is the stopped-monitor form of the ordinary table-hit fact: the raw log records
the occurrence, while all Def. 5.7 bad-event predicates continue to see the same base trace. -/
lemma getBaseTrace_append_singleton_of_mem
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (entry : Sigma (duplexSpongeOracle StmtIn U))
    (hmem : entry ∈ getBaseTrace trace) :
    getBaseTrace (trace ++ [entry]) = getBaseTrace trace := by
  classical
  have hred : isRedundantEntryOfPrefix (getBaseTrace trace) entry := by
    obtain ⟨query, answer⟩ := entry
    cases query with
    | inl stmt => exact hmem
    | inr q =>
        cases q with
        | inl stateIn => exact Or.inl hmem
        | inr stateOut => exact Or.inl hmem
  have hred' : isRedundantEntryOfPrefix (getBaseTraceAux trace []) entry := by
    simpa only [getBaseTrace] using hred
  unfold getBaseTrace
  rw [getBaseTraceAux_append]
  simp only [getBaseTraceAux, hred', ↓reduceDIte]

omit [SpongeUnit U] in
/-- Appending an entry already redundant with respect to the base trace leaves that base trace
unchanged.  Unlike `..._of_mem`, this also covers the forward/inverse pair representing the
same permutation mapping. -/
lemma getBaseTrace_append_singleton_of_redundant
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (entry : Sigma (duplexSpongeOracle StmtIn U))
    (hred : isRedundantEntryOfPrefix (getBaseTrace trace) entry) :
    getBaseTrace (trace ++ [entry]) = getBaseTrace trace := by
  classical
  have hred' : isRedundantEntryOfPrefix (getBaseTraceAux trace []) entry := by
    simpa only [getBaseTrace] using hred
  unfold getBaseTrace
  rw [getBaseTraceAux_append]
  simp only [getBaseTraceAux, hred', ↓reduceDIte]

omit [SpongeUnit U] in
/-- One raw oracle occurrence can contribute at most one new base-trace occurrence.  This is the
length invariant needed to iterate the stopped rate-only first-bad calculation: table hits leave
the base trace unchanged, while a nonredundant query appends exactly one entry. -/
lemma getBaseTrace_length_append_singleton_le
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (entry : Sigma (duplexSpongeOracle StmtIn U)) :
    (getBaseTrace (trace ++ [entry])).length ≤ (getBaseTrace trace).length + 1 := by
  classical
  by_cases hred : isRedundantEntryOfPrefix (getBaseTrace trace) entry
  · rw [getBaseTrace_append_singleton_of_redundant trace entry hred]
    omega
  · rw [getBaseTrace_append_singleton_of_not_redundant trace entry hred]
    simp

omit [SpongeUnit U] in
/-- `getBaseTraceAux remaining acc` is a sublist of `acc ++ remaining`. -/
lemma getBaseTraceAux_sublist
    (remaining acc : QueryLog (duplexSpongeOracle StmtIn U)) :
    (getBaseTraceAux remaining acc).Sublist (acc ++ remaining) := by
  classical
  induction remaining generalizing acc with
  | nil => simp [getBaseTraceAux]
  | cons entry rest ih =>
      by_cases hRed : isRedundantEntryOfPrefix acc entry
      · simp only [getBaseTraceAux, hRed, ↓reduceDIte]
        have h1 : (getBaseTraceAux rest acc).Sublist (acc ++ rest) := ih acc
        refine h1.trans ?_
        exact List.Sublist.append_left (List.sublist_cons_self entry rest) acc
      · simp only [getBaseTraceAux, hRed, ↓reduceDIte]
        have h1 : (getBaseTraceAux rest (acc ++ [entry])).Sublist ((acc ++ [entry]) ++ rest) :=
          ih (acc ++ [entry])
        simpa using h1

omit [SpongeUnit U] in
/-- `getBaseTrace` is a sublist of the original trace. -/
lemma getBaseTrace_sublist
    (log : QueryLog (duplexSpongeOracle StmtIn U)) :
    (getBaseTrace log).Sublist log := by
  have := getBaseTraceAux_sublist log ([] : QueryLog (duplexSpongeOracle StmtIn U))
  simpa [getBaseTrace] using this

omit [SpongeUnit U] in
/-- The base prefix before a retained raw entry is exactly the base trace of the raw prefix.
It provides the prefix identity needed by the first-bad causality arguments, and the
order-preserving "first occurrence ↦ base index"
map used for Lemma 5.16. -/
lemma basePrefix_of_getElem?_not_redundant
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    {k : ℕ} {e : Sigma (duplexSpongeOracle StmtIn U)}
    (hget : (trace)[k]? = some e)
    (hnr : ¬ isRedundantEntryOfPrefix (trace.take k) e) :
    ∃ hb : (getBaseTrace (trace.take k)).length < (getBaseTrace trace).length,
      (getBaseTrace trace).take (getBaseTrace (trace.take k)).length =
          getBaseTrace (trace.take k) ∧
        (getBaseTrace trace)[(getBaseTrace (trace.take k)).length]'hb = e := by
  classical
  rw [List.getElem?_eq_some_iff] at hget
  obtain ⟨hk, hek⟩ := hget
  have key : getBaseTraceAux (trace.drop k) (getBaseTrace (trace.take k)) =
      getBaseTrace trace := by
    rw [getBaseTrace, getBaseTrace, ← getBaseTraceAux_append, List.take_append_drop]
  have hsub : getBaseTrace (trace.take k) ⊆ trace.take k :=
    (getBaseTrace_sublist (trace.take k)).subset
  have hnr' : ¬ isRedundantEntryOfPrefix (getBaseTrace (trace.take k)) e :=
    fun hc => hnr (isRedundantEntryOfPrefix_mono hsub hc)
  have hdrop : trace.drop k = e :: trace.drop (k + 1) := by
    rw [← hek]
    exact List.drop_eq_getElem_cons hk
  have hstep : getBaseTrace trace =
      getBaseTraceAux (trace.drop (k + 1)) (getBaseTrace (trace.take k) ++ [e]) := by
    rw [← key, hdrop]
    simp only [getBaseTraceAux, hnr', ↓reduceDIte]
  have hpre : (getBaseTrace (trace.take k) ++ [e]) <+: getBaseTrace trace := by
    rw [hstep]
    exact getBaseTraceAux_prefix _ _
  obtain ⟨tail, htail⟩ := hpre
  refine ⟨?_, ?_, ?_⟩ <;> simp [← htail, List.append_assoc]

omit [SpongeUnit U] in
/-- A raw occurrence that is fresh relative to its literal prefix survives into the base trace. -/
lemma mem_getBaseTrace_of_getElem?_not_redundant
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    {k : ℕ} {e : Sigma (duplexSpongeOracle StmtIn U)}
    (hget : (trace)[k]? = some e)
    (hnr : ¬ isRedundantEntryOfPrefix (trace.take k) e) :
    e ∈ getBaseTrace trace := by
  obtain ⟨hb, _, hbase⟩ := basePrefix_of_getElem?_not_redundant trace hget hnr
  exact hbase ▸ List.getElem_mem hb

/-- If a permutation pair has not appeared in the prefix, either orientation of its next
occurrence is nonredundant. This tests only the normalized pair, never the query direction. -/
lemma not_isRedundantEntryOfPrefix_of_normalizedPermutationPair_fresh
    {pre : QueryLog (duplexSpongeOracle StmtIn U)}
    {entry : Sigma (duplexSpongeOracle StmtIn U)}
    {pair : CanonicalSpongeState U × CanonicalSpongeState U}
    (he : DSTraceStorage.normalizedPermutationPair? entry = some pair)
    (hfresh : pair ∉ DSTraceStorage.normalizedPermutationPairs pre) :
    ¬ isRedundantEntryOfPrefix pre entry := by
  rcases entry with ⟨q, ans⟩
  rcases q with stmt | a | b
  · simp [DSTraceStorage.normalizedPermutationPair?] at he
  all_goals
    rintro (hmem | hmem)
    all_goals
      exact hfresh (List.mem_filterMap.mpr ⟨_, hmem, by
        simpa [DSTraceStorage.normalizedPermutationPair?] using he⟩)

omit [SpongeUnit U] in
/-- `getBaseTrace` of a shorter prefix is a prefix of `getBaseTrace` of a longer prefix. -/
private lemma getBaseTrace_take_prefix
    (trace : QueryLog (duplexSpongeOracle StmtIn U)) {a b : ℕ} (hab : a ≤ b) :
    getBaseTrace (trace.take a) <+: getBaseTrace (trace.take b) := by
  classical
  have hsplit : trace.take b = trace.take a ++ (trace.take b).drop a := by
    conv_lhs => rw [← List.take_append_drop a (trace.take b)]
    rw [List.take_take, Nat.min_eq_left hab]
  calc getBaseTrace (trace.take a)
      <+: getBaseTraceAux ((trace.take b).drop a) (getBaseTrace (trace.take a)) :=
        getBaseTraceAux_prefix _ _
    _ = getBaseTrace (trace.take b) := by
        unfold getBaseTrace
        rw [← getBaseTraceAux_append, ← hsplit]

omit [SpongeUnit U] in
/-- Length of `getBaseTrace` is monotone in the prefix length. -/
lemma getBaseTrace_take_length_mono
    (trace : QueryLog (duplexSpongeOracle StmtIn U)) {a b : ℕ} (hab : a ≤ b) :
    (getBaseTrace (trace.take a)).length ≤ (getBaseTrace (trace.take b)).length :=
  (getBaseTrace_take_prefix trace hab).length_le

end BaseTrace

/-! ## Bad-event-related predicates and lemmas (Definition 5.7 -> Lemma 5.16) -/
namespace BadEventDS
open DuplexSpongeFS.DSTraceStorage

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U]

variable (trace : QueryLog (duplexSpongeOracle StmtIn U)) (state : CanonicalSpongeState U)

/-! ## Definition 5.7 — trace-only bad events (`E_h`, `E_p`, `E_{p⁻¹}`, `E_func`, `E`) -/

section TraceOnlyBadEvents

/-! The main bad event `E` (Def 5.7) is the disjunction of two conditions: a capacity-segment
duplication on the base trace (`capacitySegmentDup`, the paper's `E_h ∨ E_p ∨ E_{p⁻¹}`), or `p`
behaving non-functionally (`E_func`). -/

/- NOTE: the paper write `∃ j > 0`, which can be confusing since we don't know whether the intended
indexing is from 0 or from 1. We assume they mean from 1, and since indexing here is from 0, we just
write `∃ j`. -/

/-- Supporting definition for **[CO25, Definition 5.7]**. A unified check for whether a capacity
segment `capSeg` has appeared previously as an output capacity (strictly before `j`) or as an input
capacity (up to and including `j`). This exactly captures the redundancy conditions in `E_h`, `E_p`,
and `E_{p⁻¹}`. -/
def isDuplicatedPriorCapacity (baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (j : Fin baseTrace.length) (capSeg : Vector U (SpongeSize.C U)) : Prop :=
  (∃ j' < j, ∃ stmt', baseTrace[j'] = ⟨.inl stmt', capSeg⟩) ∨
  (∃ j' < j, ∃ stateIn1 stateOut1, baseTrace[j'] = ⟨.inr <|.inl stateIn1, stateOut1⟩ ∧
    stateOut1.capacitySegment = capSeg) ∨
  (∃ j' < j, ∃ stateOut2 stateIn2, baseTrace[j'] = ⟨.inr <|.inr stateOut2, stateIn2⟩ ∧
    stateIn2.capacitySegment = capSeg) ∨
  (∃ j' ≤ j, ∃ stateIn3 stateOut3, baseTrace[j'] = ⟨.inr <|.inl stateIn3, stateOut3⟩ ∧
    stateIn3.capacitySegment = capSeg) ∨
  (∃ j' ≤ j, ∃ stateOut4 stateIn4, baseTrace[j'] = ⟨.inr <|.inr stateOut4, stateIn4⟩ ∧
    stateOut4.capacitySegment = capSeg)

omit [SpongeUnit U] in
/-- Transport the common capacity-duplication predicate across an equality of base traces.
The explicit index transport avoids dependent rewriting at the raw-D2S / `getBaseTrace` boundary. -/
lemma isDuplicatedPriorCapacity_eq_of_eq
    {baseTrace baseTrace' : QueryLog (duplexSpongeOracle StmtIn U)}
    (hbase : baseTrace = baseTrace')
    (j : Fin baseTrace.length) (capSeg : Vector U (SpongeSize.C U)) :
    isDuplicatedPriorCapacity baseTrace j capSeg ↔
      isDuplicatedPriorCapacity baseTrace'
        ⟨j.val, by simpa [hbase] using j.isLt⟩ capSeg := by
  subst baseTrace'
  rfl

/-- **[CO25, Definition 5.7, Eq. (26)]** Event `E_h(tr)`.
An output capacity segment `s_C` of an `h`-entry in the base trace `tr̄` previously appears
as an output or input capacity segment of `h`, `p`, or `p⁻¹`:

```
E_h(tr) := ∃ j > 0, s_C ∈ Σ^c :  tr̄_j = (h, ·, s_C)  and  ∃ j' < j :
  tr̄_{j'} = (h, ·, s_C)  ∨  tr̄_{j'} = (p, ·, (·, s_C))  ∨  tr̄_{j'} = (p⁻¹, ·, (·, s_C))
  ∨  tr̄_{j'} = (p, (·, s_C), ·)  ∨  tr̄_{j'} = (p⁻¹, (·, s_C), ·)
```

All five prior-entry branches are unified via `isDuplicatedPriorCapacity`. -/
def capacitySegmentDupHash : Prop :=
  let baseTrace := getBaseTrace trace
  ∃ j : Fin baseTrace.length, ∃ capSeg : Vector U (SpongeSize.C U),
    (∃ stmt : StmtIn, baseTrace[j] = ⟨.inl stmt, capSeg⟩) ∧
    isDuplicatedPriorCapacity baseTrace j capSeg

alias E_h := capacitySegmentDupHash

/-- **[CO25, Definition 5.7, Eq. (27)]** Event `E_p(tr)`.
An output capacity segment `s_C` of a `p`-entry in the base trace `tr̄` previously (or
simultaneously for some branches) appears as an output or input capacity segment of `h`, `p`,
or `p⁻¹`:

```
E_p(tr) := ∃ j > 0, s_C ∈ Σ^c :  tr̄_j = (p, ·, (·, s_C))  and
  ∃ j' < j : tr̄_{j'} = (h, ·, s_C)  ∨  ∃ j' < j : tr̄_{j'} = (p, ·, (·, s_C))
  ∨  ∃ j' < j : tr̄_{j'} = (p⁻¹, ·, (·, s_C))
  ∨  ∃ j' ≤ j : tr̄_{j'} = (p, (·, s_C), ·)  ∨  ∃ j' ≤ j : tr̄_{j'} = (p⁻¹, (·, s_C), ·)
```

The shared predicate uses `< j` for output arms 1–3 and `≤ j` for input arms 4–5; the extra
`j' = j` case in arm 5 is vacuous for a `p` entry. -/
def capacitySegmentDupPerm : Prop :=
  let baseTrace := getBaseTrace trace
  ∃ j : Fin baseTrace.length, ∃ capSeg : Vector U (SpongeSize.C U),
    (∃ stateIn stateOut, baseTrace[j] = ⟨.inr <|.inl stateIn, stateOut⟩ ∧
      stateOut.capacitySegment = capSeg) ∧
    isDuplicatedPriorCapacity baseTrace j capSeg

alias E_p := capacitySegmentDupPerm

/-- **[CO25, Definition 5.7, Eq. (28)]** Event `E_{p⁻¹}(tr)`.
An output capacity segment `s_C` (i.e. the output of `p⁻¹`, which is the input side `s_in`) of a
`p⁻¹`-entry in the base trace `tr̄` previously (or simultaneously for some branches) appears as
an output or input capacity segment of `h`, `p`, or `p⁻¹`:

```
E_{p⁻¹}(tr) := ∃ j > 0, s_C ∈ Σ^c :  tr̄_j = (p⁻¹, ·, (·, s_C))  and
  ∃ j' < j : tr̄_{j'} = (h, ·, s_C)  ∨  ∃ j' < j : tr̄_{j'} = (p, ·, (·, s_C))
  ∨  ∃ j' < j : tr̄_{j'} = (p⁻¹, ·, (·, s_C))
  ∨  ∃ j' ≤ j : tr̄_{j'} = (p, (·, s_C), ·)  ∨  ∃ j' ≤ j : tr̄_{j'} = (p⁻¹, (·, s_C), ·)
```

As above, the shared predicate uses `< j` for output arms 1–3 and `≤ j` for input arms 4–5; the
extra `j' = j` case in arm 4 is vacuous for a `p⁻¹` entry. -/
def capacitySegmentDupPermInv : Prop :=
  let baseTrace := getBaseTrace trace
  ∃ j : Fin baseTrace.length, ∃ capSeg : Vector U (SpongeSize.C U),
    (∃ stateOut stateIn, baseTrace[j] = ⟨.inr <|.inr stateOut, stateIn⟩ ∧
      stateIn.capacitySegment = capSeg) ∧
    isDuplicatedPriorCapacity baseTrace j capSeg

alias E_pinv := capacitySegmentDupPermInv

/-- **[CO25, Definition 5.7]** Combined capacity-segment duplication event (the paper's
`E_h(tr) ∨ E_p(tr) ∨ E_{p⁻¹}(tr)`). Holds iff at least one of `E_h(tr)`, `E_p(tr)`, or
`E_{p⁻¹}(tr)` holds: there exists an output capacity segment in the base trace `tr̄` that
previously appeared as an output or input capacity segment. -/
def capacitySegmentDup : Prop :=
  capacitySegmentDupHash trace ∨ capacitySegmentDupPerm trace ∨ capacitySegmentDupPermInv trace

/-- **[CO25, Definition 5.7, Eq. (29)]** Event `E_func(tr)`.
**The same query to `p` leads to different answers**, or there are inconsistent queries across `p`
and `p⁻¹`:

```
E_func(tr) := ∃ j > 0 :
  [Case 1] tr̄_j = (p, s_in, s_out)  and  ∃ j' < j :
    (tr̄_{j'} = (p, s_in, s_out') ∧ s_out' ≠ s_out)  ∨
      (tr̄_{j'} = (p⁻¹, s_out', s_in) ∧ s_out' ≠ s_out)
  or
  [Case 2] tr̄_j = (p⁻¹, s_out, s_in)  and  ∃ j' < j :
    (tr̄_{j'} = (p⁻¹, s_out, s_in') ∧ s_in' ≠ s_in)  ∨
      (tr̄_{j'} = (p, s_in', s_out) ∧ s_in' ≠ s_in)
```

Note: `E_func(tr)` never holds for a true permutation `p` and its inverse `p⁻¹`, but may hold
(with small probability) for the D2SQuery oracle wrapper.

Both cases are the two lines of [CO25, Eq. (29)]: Case 1 is anchored at a forward query and
Case 2 at an inverse query. Case 2 is needed by `not_collisionFwdBwd_of_not_combined`
([CO25, Lemma 5.10], Item 3): it excludes a later inverse query on the same output that disagrees
with an earlier query. The `≠`-output guards are automatic on a base trace, where an entry that
repeats an earlier query with the same answer, in either direction, is redundant. -/
def E_func : Prop :=
  let baseTrace := getBaseTrace trace
  ∃ j : Fin baseTrace.length, ∃ stateIn stateOut : CanonicalSpongeState U,
    (baseTrace[j] = ⟨.inr <|.inl stateIn, stateOut⟩ ∧
      ∃ j' < j,
        (∃ stateOut1 : CanonicalSpongeState U,
          baseTrace[j'] = ⟨.inr <|.inl stateIn, stateOut1⟩ ∧ stateOut1 ≠ stateOut) ∨
        (∃ stateOut2 : CanonicalSpongeState U,
          baseTrace[j'] = ⟨.inr <|.inr stateOut2, stateIn⟩ ∧ stateOut2 ≠ stateOut)) ∨
    (baseTrace[j] = ⟨.inr <|.inr stateOut, stateIn⟩ ∧
      ∃ j' < j,
        (∃ stateIn1 : CanonicalSpongeState U,
          baseTrace[j'] = ⟨.inr <|.inr stateOut, stateIn1⟩ ∧ stateIn1 ≠ stateIn) ∨
        (∃ stateIn2 : CanonicalSpongeState U,
          baseTrace[j'] = ⟨.inr <|.inl stateIn2, stateOut⟩ ∧ stateIn2 ≠ stateIn))

/-- **[CO25, Definition 5.7]** Combined bad event `E(tr)`.
`E(tr)` is the disjunction of `capacitySegmentDup` (paper `E_h ∨ E_p ∨ E_{p⁻¹}`) and
`E_func(tr)`, i.e., either a capacity-segment duplication occurs or `p` behaves
non-functionally.  Lemma 5.8 bounds `Pr[E(tr_P̃ ‖ tr_V)]` in both the real `𝒟_𝔖` and
oracle-wrapped `𝒟_Σ` experiments. -/
def E : Prop :=
  capacitySegmentDup trace ∨ E_func trace

/-- **[CO25, Definition 5.7]** Evaluated directly on a base trace. The original definitions take a
raw trace and compute `getBaseTrace` internally; the stopped rate-only monitor instead carries an
equality of base traces after a redundant hit. This factored form makes that transport an ordinary
rewrite, without asking Lean to rewrite the dependent `Fin baseTrace.length` witnesses inside the
event. -/
def EOnBase (baseTrace : QueryLog (duplexSpongeOracle StmtIn U)) : Prop :=
  ((∃ j : Fin baseTrace.length, ∃ capSeg : Vector U (SpongeSize.C U),
      (∃ stmt : StmtIn, baseTrace[j] = ⟨.inl stmt, capSeg⟩) ∧
        isDuplicatedPriorCapacity baseTrace j capSeg) ∨
    (∃ j : Fin baseTrace.length, ∃ capSeg : Vector U (SpongeSize.C U),
      (∃ stateIn stateOut : CanonicalSpongeState U,
        baseTrace[j] = ⟨.inr <| .inl stateIn, stateOut⟩ ∧
          stateOut.capacitySegment = capSeg) ∧
        isDuplicatedPriorCapacity baseTrace j capSeg) ∨
    (∃ j : Fin baseTrace.length, ∃ capSeg : Vector U (SpongeSize.C U),
      (∃ stateOut stateIn : CanonicalSpongeState U,
        baseTrace[j] = ⟨.inr <| .inr stateOut, stateIn⟩ ∧
          stateIn.capacitySegment = capSeg) ∧
        isDuplicatedPriorCapacity baseTrace j capSeg)) ∨
    ∃ j : Fin baseTrace.length, ∃ stateIn stateOut : CanonicalSpongeState U,
      (baseTrace[j] = ⟨.inr <| .inl stateIn, stateOut⟩ ∧
        ∃ j' < j,
          (∃ stateOut1 : CanonicalSpongeState U,
            baseTrace[j'] = ⟨.inr <| .inl stateIn, stateOut1⟩ ∧ stateOut1 ≠ stateOut) ∨
          (∃ stateOut2 : CanonicalSpongeState U,
            baseTrace[j'] = ⟨.inr <| .inr stateOut2, stateIn⟩ ∧ stateOut2 ≠ stateOut)) ∨
      (baseTrace[j] = ⟨.inr <| .inr stateOut, stateIn⟩ ∧
        ∃ j' < j,
          (∃ stateIn1 : CanonicalSpongeState U,
            baseTrace[j'] = ⟨.inr <| .inr stateOut, stateIn1⟩ ∧ stateIn1 ≠ stateIn) ∨
          (∃ stateIn2 : CanonicalSpongeState U,
            baseTrace[j'] = ⟨.inr <| .inl stateIn2, stateOut⟩ ∧ stateIn2 ≠ stateIn))

omit [SpongeUnit U] in
/-- Supporting lemma for **[CO25, Definition 5.7]**. The raw-trace event is exactly `EOnBase` on the
computed base trace. -/
lemma E_iff_EOnBase : E trace ↔ EOnBase (getBaseTrace trace) := Iff.rfl

end TraceOnlyBadEvents

/-! ## Definition 5.9 — permutation collisions; paper `E_prp`; well-formed trace predicate -/
section PermutationCollisionEvents

/-! Then we define other bad events that don't hold (`= 0`)
if the combined event doesn't hold (`= 0`)
-/

/-- **[CO25, Definition 5.9]** Item 1 — Event `E_{col,p}(tr)`.
There exist `(p, s_in, s_out)` and `(p, s_in', s_out)` in `tr̄` with `s_in ≠ s_in'`:
two distinct permutation inputs map to the same output. -/
def collisionFwdFwd : Prop :=
  let baseTrace := getBaseTrace trace
  ∃ stateIn stateIn' stateOut,
    ⟨.inr <|.inl stateIn, stateOut⟩ ∈ baseTrace ∧
    ⟨.inr <|.inl stateIn', stateOut⟩ ∈ baseTrace ∧
    stateIn ≠ stateIn'

/-- **[CO25, Definition 5.9]** Item 2 — Event `E_{col,p⁻¹}(tr)`.
There exist `(p⁻¹, s_out, s_in)` and `(p⁻¹, s_out', s_in)` in `tr̄` with `s_out ≠ s_out'`:
two distinct inverse-permutation inputs map to the same output. -/
def collisionBwdBwd : Prop :=
  let baseTrace := getBaseTrace trace
  ∃ stateOut stateOut' stateIn,
    ⟨.inr <| .inr stateOut, stateIn⟩ ∈ baseTrace ∧
    ⟨.inr <| .inr stateOut', stateIn⟩ ∈ baseTrace ∧
    stateOut ≠ stateOut'

/-- **[CO25, Definition 5.9]** Item 3 — Event `E_{col,p,p⁻¹}(tr)` in exact paper shape.
There exist `(p, s_in, s_out)` and `(p⁻¹, s_out, s_in')` in `tr̄` with
`s_in ≠ s_in'`: the forward and inverse answers are inconsistent. -/
def collisionFwdBwd : Prop :=
  let baseTrace := getBaseTrace trace
  ∃ stateIn stateOut stateIn',
    ⟨.inr <| .inl stateIn, stateOut⟩ ∈ baseTrace ∧
    ⟨.inr <| .inr stateOut, stateIn'⟩ ∈ baseTrace ∧
    stateIn ≠ stateIn'

/-- **[CO25, Definition 5.9]** Item 4 — Event `E_{col,p⁻¹,p}(tr)` in exact paper shape.
There exist `(p⁻¹, s_out, s_in)` and `(p, s_in, s_out')` in `tr̄` with `s_out ≠ s_out'`:
the inverse and forward answers are inconsistent. -/
def collisionBwdFwd : Prop :=
  let baseTrace := getBaseTrace trace
  ∃ stateOut stateIn stateOut',
    ⟨.inr <| .inr stateOut, stateIn⟩ ∈ baseTrace ∧
    ⟨.inr <| .inl stateIn, stateOut'⟩ ∈ baseTrace ∧
    stateOut ≠ stateOut'

/-- **[CO25, Definition 5.9]** Event `E_prp(tr)`: the disjunction of the four collision events above
(`E_col_p`, `E_col_pinv`, `E_col_p_pinv`, `E_col_pinv_p`). Items 1/2 violate forward/inverse
injectivity; Items 3/4 violate consistency between the two directions. -/
def collisionPerm : Prop :=
  collisionFwdFwd trace ∨ collisionBwdBwd trace
    ∨ collisionFwdBwd trace ∨ collisionBwdFwd trace

/-- **[CO25, Definition 5.9]** Event `E_prp(tr)`, the paper name for `collisionPerm`. -/
alias E_prp := collisionPerm

/-- **[CO25, Definition 5.9]** Event `E_{col,p}`: the paper name for `collisionFwdFwd`. -/
alias E_col_p := collisionFwdFwd

/-- **[CO25, Definition 5.9]** Event `E_{col,p⁻¹}`: the paper name for `collisionBwdBwd`. -/
alias E_col_pinv := collisionBwdBwd

/-- **[CO25, Definition 5.9]** Event `E_{col,p,p⁻¹}`: the paper name for `collisionFwdBwd`. -/
alias E_col_p_pinv := collisionFwdBwd

/-- **[CO25, Definition 5.9]** Event `E_{col,p⁻¹,p}`: the paper name for `collisionBwdFwd`. -/
alias E_col_pinv_p := collisionBwdFwd

end PermutationCollisionEvents

/-! ## Toolbox for Lemmas 5.12 / 5.14 / 5.16

The proofs of the three BackTrack-family lemmas reduce to two freshness corollaries of
`¬ capacitySegmentDup`:

- **(B1)** distinct base entries have distinct *answer capacities* (`answerCap_inj`);
- **(B2)** a base entry's answer capacity never equals the *query capacity* of an earlier-or-equal
  base entry (`answerCap_ne_queryCap_le`).

`answerCap`/`queryCap` name the paper's `acap`/`qcap`. -/
section BadEventToolbox

/-- The *answer capacity* `acap(e)` of a base trace entry (patch §1, terminology table):
the capacity segment of the value the entry returns. -/
def answerCap (e : Sigma (duplexSpongeOracle StmtIn U)) : Vector U (SpongeSize.C U) :=
  match e with
  | ⟨.inl _, cap⟩ => cap
  | ⟨.inr (.inl _), sOut⟩ => sOut.capacitySegment
  | ⟨.inr (.inr _), sIn⟩ => sIn.capacitySegment

/-- The *query capacity* `qcap(e)` of a base trace entry: the capacity segment of the value the
entry was queried on.  Defined only for permutation entries (`none` for `h`). -/
def queryCap (e : Sigma (duplexSpongeOracle StmtIn U)) : Option (Vector U (SpongeSize.C U)) :=
  match e with
  | ⟨.inl _, _⟩ => none
  | ⟨.inr (.inl sIn), _⟩ => some sIn.capacitySegment
  | ⟨.inr (.inr sOut), _⟩ => some sOut.capacitySegment

omit [SpongeUnit U] in
/-- `¬E` splits into `¬ capacitySegmentDup`. -/
lemma not_E_dup_of_not_E (h : ¬ E trace) : ¬ capacitySegmentDup trace :=
  fun hd => h (Or.inl hd)

omit [SpongeUnit U] in
/-- `¬E` splits into `¬E_func`. -/
lemma not_E_func_of_not_E (h : ¬ E trace) : ¬ E_func trace :=
  fun hf => h (Or.inr hf)

omit [SpongeUnit U] in
/-- If an earlier base entry has answer capacity `c`, then index `j` sees a duplicated prior
capacity `c` (the `< j` clauses of `isDuplicatedPriorCapacity`). -/
private lemma isDup_of_earlier_answerCap
    {baseTrace : QueryLog (duplexSpongeOracle StmtIn U)}
    {i j : Fin baseTrace.length} (hij : i < j)
    {e₁ : Sigma (duplexSpongeOracle StmtIn U)} (h1 : baseTrace[i] = e₁)
    {c : Vector U (SpongeSize.C U)} (hc : answerCap e₁ = c) :
    isDuplicatedPriorCapacity baseTrace j c := by
  obtain ⟨q, r⟩ := e₁
  match q with
  | .inl stmt =>
      simp only [answerCap] at hc
      exact Or.inl ⟨i, hij, stmt, by rw [h1, hc]⟩
  | .inr (.inl sIn) =>
      simp only [answerCap] at hc
      exact Or.inr <| Or.inl ⟨i, hij, sIn, r, by rw [h1], hc⟩
  | .inr (.inr sOut) =>
      simp only [answerCap] at hc
      exact Or.inr <| Or.inr <| Or.inl ⟨i, hij, sOut, r, by rw [h1], hc⟩

omit [SpongeUnit U] in
/-- If an earlier-or-equal base entry is a permutation entry with query capacity `c`, then index
`j` sees a duplicated prior capacity `c` (the `≤ j` clauses of `isDuplicatedPriorCapacity`). -/
private lemma isDup_of_le_queryCap
    {baseTrace : QueryLog (duplexSpongeOracle StmtIn U)}
    {i j : Fin baseTrace.length} (hij : i ≤ j)
    {e₁ : Sigma (duplexSpongeOracle StmtIn U)} (h1 : baseTrace[i] = e₁)
    {c : Vector U (SpongeSize.C U)} (hc : queryCap e₁ = some c) :
    isDuplicatedPriorCapacity baseTrace j c := by
  obtain ⟨q, r⟩ := e₁
  match q with
  | .inl stmt =>
      simp only [queryCap, reduceCtorEq] at hc
  | .inr (.inl sIn) =>
      simp only [queryCap, Option.some.injEq] at hc
      exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, hij, sIn, r, by rw [h1], hc⟩
  | .inr (.inr sOut) =>
      simp only [queryCap, Option.some.injEq] at hc
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨i, hij, sOut, r, by rw [h1], hc⟩

omit [SpongeUnit U] in
/-- The duplication predicate reads only answer capacities strictly before its index and
query capacities through that index. This prefix form is independent of the entry shapes. -/
lemma isDuplicatedPriorCapacity_iff_prefix
    (baseTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (j : Fin baseTrace.length) (c : Vector U (SpongeSize.C U)) :
    isDuplicatedPriorCapacity baseTrace j c ↔
      c ∈ (baseTrace.take j.val).map answerCap ∨
        c ∈ (baseTrace.take (j.val + 1)).filterMap queryCap := by
  have mem_prefix (i : Fin baseTrace.length) (m : ℕ) (him : i.val < m) :
      baseTrace[i] ∈ baseTrace.take m :=
    List.mem_take_iff_getElem.mpr ⟨i.val, Nat.lt_min.mpr ⟨him, i.isLt⟩, rfl⟩
  constructor
  · rintro (⟨i, hi, stmt, he⟩ | ⟨i, hi, x, y, he, hc⟩ |
      ⟨i, hi, y, x, he, hc⟩ | ⟨i, hi, x, y, he, hc⟩ | ⟨i, hi, y, x, he, hc⟩)
    · exact Or.inl (List.mem_map.mpr
        ⟨baseTrace[i], mem_prefix i _ hi, by rw [he]; rfl⟩)
    · exact Or.inl (List.mem_map.mpr
        ⟨baseTrace[i], mem_prefix i _ hi, by simpa only [he, answerCap] using hc⟩)
    · exact Or.inl (List.mem_map.mpr
        ⟨baseTrace[i], mem_prefix i _ hi, by simpa only [he, answerCap] using hc⟩)
    · exact Or.inr (List.mem_filterMap.mpr
        ⟨baseTrace[i], mem_prefix i _ (Nat.lt_succ_of_le hi),
          by simpa only [he, queryCap] using congrArg some hc⟩)
    · exact Or.inr (List.mem_filterMap.mpr
        ⟨baseTrace[i], mem_prefix i _ (Nat.lt_succ_of_le hi),
          by simpa only [he, queryCap] using congrArg some hc⟩)
  · rintro (ha | hq)
    · obtain ⟨entry, he, hc⟩ := List.mem_map.mp ha
      obtain ⟨i, hi, he⟩ := List.mem_take_iff_getElem.mp he
      exact isDup_of_earlier_answerCap (i := ⟨i, (Nat.lt_min.mp hi).2⟩)
        (Nat.lt_min.mp hi).1 he hc
    · obtain ⟨entry, he, hc⟩ := List.mem_filterMap.mp hq
      obtain ⟨i, hi, he⟩ := List.mem_take_iff_getElem.mp he
      exact isDup_of_le_queryCap (i := ⟨i, (Nat.lt_min.mp hi).2⟩)
        (Nat.le_of_lt_succ (Nat.lt_min.mp hi).1) he hc

omit [SpongeUnit U] in
/-- If the entry at index `j` has a duplicated prior capacity equal to its own answer capacity,
then `capacitySegmentDup` holds. -/
private lemma capacitySegmentDup_of_isDup_at
    {j : Fin (getBaseTrace trace).length}
    {e₂ : Sigma (duplexSpongeOracle StmtIn U)} (h2 : (getBaseTrace trace)[j] = e₂)
    (hdupCap : isDuplicatedPriorCapacity (getBaseTrace trace) j (answerCap e₂)) :
    capacitySegmentDup trace := by
  obtain ⟨q, r⟩ := e₂
  match q with
  | .inl stmt =>
      refine Or.inl ⟨j, answerCap ⟨.inl stmt, r⟩, ⟨stmt, ?_⟩, hdupCap⟩
      simp only [answerCap]; exact h2
  | .inr (.inl sIn) =>
      refine Or.inr <| Or.inl ⟨j, answerCap ⟨.inr (.inl sIn), r⟩, ⟨sIn, r, h2, ?_⟩, hdupCap⟩
      simp only [answerCap]
  | .inr (.inr sOut) =>
      refine Or.inr <| Or.inr ⟨j, answerCap ⟨.inr (.inr sOut), r⟩, ⟨sOut, r, h2, ?_⟩, hdupCap⟩
      simp only [answerCap]

omit [SpongeUnit U] in
/-- **(B1)** If `¬ capacitySegmentDup`, then distinct base entries have distinct answer
capacities. -/
lemma answerCap_inj (hdup : ¬ capacitySegmentDup trace)
    {e₁ e₂ : Sigma (duplexSpongeOracle StmtIn U)}
    (h1 : e₁ ∈ getBaseTrace trace) (h2 : e₂ ∈ getBaseTrace trace)
    (hne : e₁ ≠ e₂) : answerCap e₁ ≠ answerCap e₂ := by
  intro hAcap
  apply hdup
  rw [List.mem_iff_getElem] at h1 h2
  obtain ⟨i, hi, hgi⟩ := h1
  obtain ⟨j, hj, hgj⟩ := h2
  have hij : i ≠ j := by
    intro h; subst h; rw [hgi] at hgj; exact hne hgj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · -- `e₁` (index i) earlier; collide at `j` with `e₂`.
    refine capacitySegmentDup_of_isDup_at trace (j := ⟨j, hj⟩) hgj ?_
    exact isDup_of_earlier_answerCap (i := ⟨i, hi⟩) hlt hgi (by rw [hAcap])
  · -- `e₂` (index j) earlier; collide at `i` with `e₁`.
    refine capacitySegmentDup_of_isDup_at trace (j := ⟨i, hi⟩) hgi ?_
    exact isDup_of_earlier_answerCap (i := ⟨j, hj⟩) hlt hgj (by rw [hAcap])

omit [SpongeUnit U] in
/-- Injectivity of the permutation entry shape. -/
lemma fwdEntry_inj {a a' b b' : CanonicalSpongeState U}
    (heq : (⟨.inr (.inl a), b⟩ : Sigma (duplexSpongeOracle StmtIn U))
         = ⟨.inr (.inl a'), b'⟩) : a = a' ∧ b = b' := by
  rw [Sigma.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  rw [Sum.inr.injEq, Sum.inl.injEq] at h1
  subst h1
  exact ⟨rfl, eq_of_heq h2⟩

omit [SpongeUnit U] in
/-- Contrapositive of (B1): base entries with equal answer capacities are equal. -/
lemma eq_of_answerCap_eq (hdup : ¬ capacitySegmentDup trace)
    {e₁ e₂ : Sigma (duplexSpongeOracle StmtIn U)}
    (h1 : e₁ ∈ getBaseTrace trace) (h2 : e₂ ∈ getBaseTrace trace)
    (heq : answerCap e₁ = answerCap e₂) : e₁ = e₂ := by
  by_contra hne
  exact answerCap_inj trace hdup h1 h2 hne heq

omit [SpongeUnit U] in
/-- **(B2)** If `¬ capacitySegmentDup`, then a base entry's answer capacity never equals the
query capacity of an earlier-or-equal base entry. -/
lemma answerCap_ne_queryCap_le (hdup : ¬ capacitySegmentDup trace)
    {i j : Fin (getBaseTrace trace).length} (hij : i ≤ j)
    {c : Vector U (SpongeSize.C U)} (hq : queryCap (getBaseTrace trace)[i] = some c) :
    answerCap (getBaseTrace trace)[j] ≠ c := by
  intro hAcap
  apply hdup
  refine capacitySegmentDup_of_isDup_at trace (j := j) rfl ?_
  rw [hAcap]
  exact isDup_of_le_queryCap (i := i) (j := j) hij rfl hq

omit [SpongeUnit U] in
/-- **[CO25, Definition 5.7]** Capacity freshness at the terminal base entry. -/
lemma answerCap_append_singleton_fresh
    {trace base : QueryLog (duplexSpongeOracle StmtIn U)}
    {newEntry : Sigma (duplexSpongeOracle StmtIn U)}
    (hbase : getBaseTrace trace = base ++ [newEntry])
    (hdup : ¬ capacitySegmentDup trace) :
    (∀ e ∈ base, answerCap newEntry ≠ answerCap e) ∧
      (∀ e ∈ base ++ [newEntry], ∀ c, queryCap e = some c → answerCap newEntry ≠ c) := by
  have hj : base.length < (getBaseTrace trace).length := by simp [hbase]
  have hfresh : ¬ isDuplicatedPriorCapacity (getBaseTrace trace)
      ⟨base.length, hj⟩ (answerCap newEntry) := by
    intro hd
    exact hdup (capacitySegmentDup_of_isDup_at trace (by simp [hbase]) hd)
  rw [isDuplicatedPriorCapacity_iff_prefix] at hfresh
  dsimp only at hfresh
  constructor
  · intro e he hc
    exact hfresh (Or.inl (List.mem_map.mpr
      ⟨e, by simpa [hbase] using he, hc.symm⟩))
  · intro e he c hq hc
    exact hfresh (Or.inr (List.mem_filterMap.mpr
      ⟨e, by rw [hbase, List.take_of_length_le (by simp)]; exact he,
        by simpa only [hc] using hq⟩))

end BadEventToolbox

/-! ## Lemma 5.10 — trace-level bad-event implication -/
section CollisionImpliesBadEvent

omit [SpongeUnit U] in
/-- Supporting lemma for **[CO25, Lemma 5.10]**. `¬E(tr)` rules out Item 1 of Definition 5.9. -/
lemma not_collisionFwdFwd_of_not_combined (h : ¬ E trace) : ¬ collisionFwdFwd trace := by
  rintro ⟨sI, sI', sO, hm1, hm2, hne⟩
  have heq := eq_of_answerCap_eq trace (not_E_dup_of_not_E trace h) hm1 hm2 rfl
  exact hne (fwdEntry_inj heq).1

omit [SpongeUnit U] in
/-- Supporting lemma for **[CO25, Lemma 5.10]**. `¬E(tr)` rules out Item 2 of Definition 5.9. -/
lemma not_collisionBwdBwd_of_not_combined (h : ¬ E trace) : ¬ collisionBwdBwd trace := by
  rintro ⟨sO, sO', sI, hm1, hm2, hne⟩
  have heq := eq_of_answerCap_eq trace (not_E_dup_of_not_E trace h) hm1 hm2 rfl
  exact hne (by simpa using congrArg Sigma.fst heq)

omit [SpongeUnit U] in
/-- Supporting lemma for **[CO25, Lemma 5.10]**. `¬E(tr)` rules out Item 3 of Definition 5.9. -/
lemma not_collisionFwdBwd_of_not_combined (h : ¬ E trace) : ¬ collisionFwdBwd trace := by
  rintro ⟨sI, sO, sI', hm1, hm2, hne⟩
  obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hm1
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hm2
  by_cases hlt : i < j
  · -- The later inverse answer conflicts with the earlier forward mapping (`E_func`).
    exact not_E_func_of_not_E trace h
      ⟨⟨j, hj⟩, sI', sO, Or.inr ⟨hgj, ⟨⟨i, hi⟩, hlt, Or.inr ⟨sI, hgi, hne⟩⟩⟩⟩
  · -- In the opposite order, the later answer repeats the earlier query capacity (B2).
    exact answerCap_ne_queryCap_le trace (not_E_dup_of_not_E trace h)
      (i := ⟨j, hj⟩) (j := ⟨i, hi⟩) (Nat.le_of_not_gt hlt)
      (by rw [Fin.getElem_fin, hgj]; rfl) (by rw [Fin.getElem_fin, hgi]; rfl)

omit [SpongeUnit U] in
/-- Supporting lemma for **[CO25, Lemma 5.10]**. `¬E(tr)` rules out Item 4 of Definition 5.9. -/
lemma not_collisionBwdFwd_of_not_combined (h : ¬ E trace) : ¬ collisionBwdFwd trace := by
  rintro ⟨sO, sI, sO', hm1, hm2, hne⟩
  obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hm1
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hm2
  by_cases hlt : i < j
  · -- The later forward answer conflicts with the earlier inverse mapping (`E_func`).
    exact not_E_func_of_not_E trace h
      ⟨⟨j, hj⟩, sI, sO', Or.inl ⟨hgj, ⟨⟨i, hi⟩, hlt, Or.inr ⟨sO, hgi, hne⟩⟩⟩⟩
  · -- In the opposite order, the later answer repeats the earlier query capacity (B2).
    exact answerCap_ne_queryCap_le trace (not_E_dup_of_not_E trace h)
      (i := ⟨j, hj⟩) (j := ⟨i, hi⟩) (Nat.le_of_not_gt hlt)
      (by rw [Fin.getElem_fin, hgj]; rfl) (by rw [Fin.getElem_fin, hgi]; rfl)

omit [SpongeUnit U] in
/-- **[CO25, Lemma 5.10]**
For a well-formed `(h, p, p⁻¹)` trace, if `E(tr) = 0` then `E_prp(tr) = 0`. -/
theorem not_E_prp_of_not_E (h : ¬ E trace) : ¬ E_prp trace := by
  intro hprp
  rcases hprp with hff | hbb | hfb | hbf
  · exact not_collisionFwdFwd_of_not_combined (trace := trace) h hff
  · exact not_collisionBwdBwd_of_not_combined (trace := trace) h hbb
  · exact not_collisionFwdBwd_of_not_combined (trace := trace) h hfb
  · exact not_collisionBwdFwd_of_not_combined (trace := trace) h hbf

end CollisionImpliesBadEvent

/-! ## Definition 5.11 and Lemma 5.12 — inverse-step event -/
section InverseStepEvent

/-- **[CO25, Definition 5.11, Eq. (38)]** Event `E_inv(tr, s)`.

Paper-faithful [CO25, Eq. (38)]: `E_inv(tr, s) = 1` iff there exists an index list
`J^(k) = (j_h^(k), j_0^(k), …, j_{m_k}^(k)) ∈ 𝒥_BT(tr, s)` and an index `ι ∈ [0, m_k - 1]` such
that `tr_{j_ι^(k)} = ('p⁻¹', ·, ·)`, i.e., the `ι`-th step of the corresponding BackTrack
sequence is constructed using `p⁻¹` rather than `p`.

`𝒥_BT(tr, s)` is computed deterministically from `S_BT(tr, s)` via
`Backtrack.BacktrackSequence.Index` (cf. [CO25, Def 5.4]), so this definition takes `S_BT` as
input but quantifies directly over `Backtrack.J_BT S_BT` in the body. -/
def E_inv (S_BT : Backtrack.S_BT trace state) : Prop :=
  ∃ p ∈ Backtrack.J_BT S_BT,
  ∃ ι : Fin p.1.outputState.length,
  ∃ s_out s_in : CanonicalSpongeState U,
    (trace)[(p.2.2 ⟨ι.val, by
      have := p.1.inputState_length_eq_outputState_length_succ
      omega⟩).val]? = some ⟨.inr (.inr s_out), s_in⟩
    -- (Eq. (39)): ι = 0
    -- (Eq. (40)): 0 < ι ≤ m_k - 1

omit [SpongeUnit U] in
/-- Base-trace index of the hash anchor (`|getBaseTrace (trace.take j_h)|`). -/
lemma hashAnchor_base (seq : Backtrack.BacktrackSequence trace state)
    (hpos : 0 < seq.inputState.length) :
    ∃ idx : Fin (getBaseTrace trace).length,
      idx.val = (getBaseTrace (trace.take
        ((Backtrack.BacktrackSequence.Index trace state seq).1).val)).length ∧
      (getBaseTrace trace)[idx]
        = ⟨.inl seq.stmt, Vector.drop (seq.inputState[0]'hpos) (SpongeSize.R U)⟩ := by
  have hget : (trace)[((Backtrack.BacktrackSequence.Index trace state seq).1).val]?
      = some ⟨.inl seq.stmt, Vector.drop (seq.inputState[0]'hpos) (SpongeSize.R U)⟩ := by
    rw [List.getElem?_eq_getElem (Backtrack.BacktrackSequence.Index trace state seq).1.isLt,
      ← List.get_eq_getElem]
    exact congrArg some (Backtrack.BacktrackSequence.Index_fst_get seq hpos)
  have hnr : ¬ isRedundantEntryOfPrefix
      (trace.take ((Backtrack.BacktrackSequence.Index trace state seq).1).val)
      ⟨.inl seq.stmt, Vector.drop (seq.inputState[0]'hpos) (SpongeSize.R U)⟩ := by
    intro hred; simp only [isRedundantEntryOfPrefix] at hred
    exact (Backtrack.BacktrackSequence.Index_fst_not_mem_take seq hpos) hred
  obtain ⟨hb, _, heq⟩ := basePrefix_of_getElem?_not_redundant trace hget hnr
  exact ⟨⟨_, hb⟩, rfl, heq⟩

omit [SpongeUnit U] in
/-- The hash anchor entry is a member of the base trace. -/
lemma hashAnchor_mem (seq : Backtrack.BacktrackSequence trace state)
    (hpos : 0 < seq.inputState.length) :
    (⟨.inl seq.stmt, Vector.drop (seq.inputState[0]'hpos) (SpongeSize.R U)⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ getBaseTrace trace := by
  obtain ⟨idx, _, heq⟩ := hashAnchor_base (trace := trace) (state := state) seq hpos
  exact heq ▸ List.getElem_mem idx.isLt

omit [SpongeUnit U] in
/-- Every sequence representative is forward on a good trace. The family membership is
irrelevant: the sequence's hash anchor and capacity links already force the orientation. -/
lemma representative_forward_of_not_E (h : ¬ E trace)
    (seq : Backtrack.BacktrackSequence trace state) :
    ∀ (k : ℕ) (hk : k < seq.outputState.length) (hki : k < seq.inputState.length),
      (trace)[((Backtrack.BacktrackSequence.Index trace state seq).2 ⟨k, hki⟩).val]?
        = some ⟨.inr (.inl seq.inputState[k]), seq.outputState[k]⟩ := by
  have hdup := not_E_dup_of_not_E trace h
  have hlen := seq.inputState_length_eq_outputState_length_succ
  intro k
  induction k with
  | zero =>
      intro hk hki
      rcases Backtrack.BacktrackSequence.Index_snd_getElem? seq ⟨0, hk⟩ hki with hfwd | hinv
      · exact hfwd
      · -- ι* = 0: collide the inverted step with the retained hash anchor.
        have hnotmem := Backtrack.BacktrackSequence.Index_snd_not_mem_take seq ⟨0, hk⟩ hki
        have hmem := mem_getBaseTrace_of_getElem?_not_redundant trace hinv
          (not_or.mpr ⟨hnotmem.2, hnotmem.1⟩)
        exact False.elim (answerCap_inj trace hdup (hashAnchor_mem trace state seq hki) hmem
          (by intro he; have htag := congrArg Sigma.fst he; simp at htag) rfl)
  | succ j ih =>
      intro hk hki
      rcases Backtrack.BacktrackSequence.Index_snd_getElem? seq ⟨j + 1, hk⟩ hki with hfwd | hinv
      · exact hfwd
      · -- Minimal inversion: the preceding step is forward and supplies the same answer capacity.
        have hj : j < seq.outputState.length := by omega
        have hji : j < seq.inputState.length := by omega
        have hnotmemJ := Backtrack.BacktrackSequence.Index_snd_not_mem_take seq ⟨j, hj⟩ hji
        have hmemA := mem_getBaseTrace_of_getElem?_not_redundant trace (ih hj hji)
          (not_or.mpr hnotmemJ)
        have hnotmemB := Backtrack.BacktrackSequence.Index_snd_not_mem_take seq ⟨j + 1, hk⟩ hki
        have hmemB := mem_getBaseTrace_of_getElem?_not_redundant trace hinv
          (not_or.mpr ⟨hnotmemB.2, hnotmemB.1⟩)
        -- Chain condition (d) equates the preceding output capacity to this inverted answer.
        exact False.elim (answerCap_inj trace hdup hmemA hmemB (by simp)
          (seq.capacitySegment_output_eq_input ⟨j, hj⟩))

omit [SpongeUnit U] in
/-- **[CO25, Lemma 5.12]** If `E(tr) = 0` then `E_inv(tr, s) = 0`.

Patch §5.2: by **minimal inversion**.  Suppose some step's representative is a `p⁻¹` entry; take the
minimal such step `ι*` (induction along the sequence). If `ι* = 0`, the hash anchor and the
inverted step are two distinct base entries with equal answer capacity (`acap = s_{C,in,0}`),
contradicting (B1). If `ι* ≥ 1`, minimality makes step `ι*-1` forward, and the chain condition
forces its answer capacity
to equal the inverted step's — again two distinct base entries colliding, contradicting (B1). -/
lemma not_E_inv_of_not_E (h : ¬ E trace)
    (seq_BT : Backtrack.S_BT trace state) :
    ¬ E_inv trace state seq_BT := by
  classical
  rintro ⟨p, hp, ι, s_out, s_in, hentry⟩
  obtain ⟨seq, _, rfl⟩ := Finset.mem_image.mp hp
  have hιlt : ι.val < seq.outputState.length := ι.isLt
  have hki : ι.val < seq.inputState.length := by
    have := seq.inputState_length_eq_outputState_length_succ; omega
  rw [representative_forward_of_not_E trace state h seq ι.val hιlt hki] at hentry
  simp at hentry

omit [SpongeUnit U] in
/-- Corollary of Lemma 5.12: under `¬E`, every backtrack step's representative is the *forward*
(`p`) query form. -/
lemma step_forward (h : ¬ E trace) (S_BT : Backtrack.S_BT trace state)
    {seq : Backtrack.BacktrackSequence trace state} (_hseq : seq ∈ S_BT.seqFamily)
    (k : ℕ) (hk : k < seq.outputState.length) (hki : k < seq.inputState.length) :
    (trace)[((Backtrack.BacktrackSequence.Index trace state seq).2 ⟨k, hki⟩).val]?
      = some ⟨.inr (.inl seq.inputState[k]), seq.outputState[k]⟩ :=
  representative_forward_of_not_E trace state h seq k hk hki

omit [SpongeUnit U] in
/-- Base-trace index of a forward step's representative (`|getBaseTrace (trace.take j_k)|`). -/
lemma fwdStep_base (h : ¬ E trace) (S_BT : Backtrack.S_BT trace state)
    {seq : Backtrack.BacktrackSequence trace state} (hseq : seq ∈ S_BT.seqFamily)
    (k : ℕ) (hk : k < seq.outputState.length) (hki : k < seq.inputState.length) :
    ∃ idx : Fin (getBaseTrace trace).length,
      idx.val = (getBaseTrace (trace.take
        ((Backtrack.BacktrackSequence.Index trace state seq).2 ⟨k, hki⟩).val)).length ∧
      (getBaseTrace trace)[idx] = ⟨.inr (.inl seq.inputState[k]), seq.outputState[k]⟩ := by
  have hget := step_forward (trace := trace) (state := state) h S_BT hseq k hk hki
  have hnotmem := Backtrack.BacktrackSequence.Index_snd_not_mem_take seq ⟨k, hk⟩ hki
  have hnr : ¬ isRedundantEntryOfPrefix
      (trace.take ((Backtrack.BacktrackSequence.Index trace state seq).2 ⟨k, hki⟩).val)
      ⟨.inr (.inl seq.inputState[k]), seq.outputState[k]⟩ := by
    intro hred; simp only [isRedundantEntryOfPrefix] at hred
    rcases hred with hh | hh
    · exact hnotmem.1 hh
    · exact hnotmem.2 hh
  obtain ⟨hb, _, heq⟩ := basePrefix_of_getElem?_not_redundant trace hget hnr
  exact ⟨⟨_, hb⟩, rfl, heq⟩

omit [SpongeUnit U] in
/-- A forward step's representative entry is a member of the base trace. -/
lemma fwdStep_mem (h : ¬ E trace) (S_BT : Backtrack.S_BT trace state)
    {seq : Backtrack.BacktrackSequence trace state} (hseq : seq ∈ S_BT.seqFamily)
    (k : ℕ) (hk : k < seq.outputState.length) (hki : k < seq.inputState.length) :
    (⟨.inr (.inl seq.inputState[k]), seq.outputState[k]⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ getBaseTrace trace := by
  obtain ⟨idx, _, heq⟩ := fwdStep_base (trace := trace) (state := state) h S_BT hseq k hk hki
  exact heq ▸ List.getElem_mem idx.isLt

end InverseStepEvent

end BadEventDS

end DuplexSpongeFS
