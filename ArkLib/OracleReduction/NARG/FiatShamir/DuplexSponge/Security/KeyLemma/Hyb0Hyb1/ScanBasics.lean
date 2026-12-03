/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents

/-!
# Capacity distinctness and edge functionality under `¬E`

Consequences of the bad event `E` ([CO25, Definition 5.7]) used by the scan analysis: answer
capacities of the base trace are pairwise distinct and differ from earlier query capacities, and
on the raw trace the recorded permutation edges form a partial injection without self-loops.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.Hyb0Hyb1

open BadEventDS

variable {StmtIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U]

/-! ## Structural facts about the base trace -/
section Structural

/-- The forward/inverse **mirror** of a trace entry: a forward query `⟨p, sIn, sOut⟩` and the
inverse query `⟨p⁻¹, sOut, sIn⟩` record the same permutation mapping, and Definition 5.5 treats
each as redundant in the presence of the other.  Hash entries are their own mirror. -/
def mirrorEntry (e : Sigma (duplexSpongeOracle StmtIn U)) :
    Sigma (duplexSpongeOracle StmtIn U) :=
  match e with
  | ⟨.inl stmt, cap⟩ => ⟨.inl stmt, cap⟩
  | ⟨.inr (.inl sIn), sOut⟩ => ⟨.inr (.inr sOut), sIn⟩
  | ⟨.inr (.inr sOut), sIn⟩ => ⟨.inr (.inl sIn), sOut⟩

omit [SpongeUnit U] in
@[simp] lemma mirrorEntry_permFwd (sIn sOut : CanonicalSpongeState U) :
    mirrorEntry (⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U))
      = ⟨dsPermInvQuery sOut, sIn⟩ := rfl

omit [SpongeUnit U] in
@[simp] lemma mirrorEntry_permInv (sOut sIn : CanonicalSpongeState U) :
    mirrorEntry (⟨dsPermInvQuery sOut, sIn⟩ : Sigma (duplexSpongeOracle StmtIn U))
      = ⟨dsPermQuery sIn, sOut⟩ := rfl

omit [SpongeUnit U] in
/-- **[CO25, Definition 5.5]** Restated: an entry is redundant against a prefix iff the entry or its
mirror already occurs in that prefix. -/
lemma isRedundantEntryOfPrefix_iff (pref : QueryLog (duplexSpongeOracle StmtIn U))
    (e : Sigma (duplexSpongeOracle StmtIn U)) :
    isRedundantEntryOfPrefix pref e ↔ e ∈ pref ∨ mirrorEntry e ∈ pref := by
  obtain ⟨q, r⟩ := e
  match q with
  | .inl stmt => simp [isRedundantEntryOfPrefix, mirrorEntry]
  | .inr (.inl sIn) => exact Iff.rfl
  | .inr (.inr sOut) => exact Iff.rfl

omit [SpongeUnit U] in
/-- Membership in the prefix makes an entry redundant. -/
lemma isRedundantEntryOfPrefix_of_mem
    {pref : QueryLog (duplexSpongeOracle StmtIn U)}
    {e : Sigma (duplexSpongeOracle StmtIn U)} (h : e ∈ pref) :
    isRedundantEntryOfPrefix pref e :=
  (isRedundantEntryOfPrefix_iff pref e).mpr (Or.inl h)

omit [SpongeUnit U] in
/-- The base trace has no repeated entries: an entry repeated at a later index would be redundant
against its own prefix, contradicting `getBaseTrace_noRedundant`. -/
lemma getBaseTrace_nodup (tr : QueryLog (duplexSpongeOracle StmtIn U)) :
    (getBaseTrace tr).Nodup := by
  have hnr := getBaseTrace_noRedundant tr
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  refine hnr j hj (isRedundantEntryOfPrefix_of_mem ?_)
  have hlt : i < ((getBaseTrace tr).take j).length := by
    rw [List.length_take]; omega
  have hmem : ((getBaseTrace tr).take j)[i]'hlt ∈ (getBaseTrace tr).take j :=
    List.getElem_mem hlt
  rwa [List.getElem_take, heq] at hmem

omit [SpongeUnit U] in
private lemma mem_or_mirror_mem_getBaseTraceAux
    (remaining acc : QueryLog (duplexSpongeOracle StmtIn U))
    {e : Sigma (duplexSpongeOracle StmtIn U)} (he : e ∈ acc ++ remaining) :
    e ∈ getBaseTraceAux remaining acc ∨ mirrorEntry e ∈ getBaseTraceAux remaining acc := by
  classical
  induction remaining generalizing acc with
  | nil =>
      rw [List.append_nil] at he
      exact Or.inl (mem_getBaseTraceAux_of_mem_acc _ _ he)
  | cons entry rest ih =>
      by_cases hRed : isRedundantEntryOfPrefix acc entry
      · simp only [getBaseTraceAux, hRed, ↓reduceDIte]
        rcases List.mem_append.mp he with h | h
        · exact Or.inl (mem_getBaseTraceAux_of_mem_acc _ _ h)
        · rcases List.mem_cons.mp h with rfl | h
          · rcases (isRedundantEntryOfPrefix_iff acc e).mp hRed with h' | h'
            · exact Or.inl (mem_getBaseTraceAux_of_mem_acc _ _ h')
            · exact Or.inr (mem_getBaseTraceAux_of_mem_acc _ _ h')
          · exact ih acc (List.mem_append.mpr (Or.inr h))
      · simp only [getBaseTraceAux, hRed, ↓reduceDIte]
        refine ih (acc ++ [entry]) ?_
        rw [List.append_assoc]
        simpa using he

omit [SpongeUnit U] in
/-- **The raw-to-base transfer.**  Every entry of the raw trace occurs in the base trace either
verbatim or as its forward/inverse mirror. -/
lemma mem_getBaseTrace_or_mirror_mem
    {tr : QueryLog (duplexSpongeOracle StmtIn U)}
    {e : Sigma (duplexSpongeOracle StmtIn U)} (he : e ∈ tr) :
    e ∈ getBaseTrace tr ∨ mirrorEntry e ∈ getBaseTrace tr := by
  have h := mem_or_mirror_mem_getBaseTraceAux tr [] (e := e) (by simpa using he)
  simpa [getBaseTrace] using h

omit [SpongeUnit U] in
/-- Hash entries are their own mirror, so they survive into the base trace verbatim. -/
lemma hash_mem_getBaseTrace_of_mem
    {tr : QueryLog (duplexSpongeOracle StmtIn U)}
    {stmt : StmtIn} {cap : Vector U (SpongeSize.C U)}
    (he : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ tr) :
    (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr := by
  rcases mem_getBaseTrace_or_mirror_mem he with h | h
  · exact h
  · exact h

/-- `tr` records the permutation mapping `a ↦ b`, in either orientation.  This is the
orientation-free currency in which the raw trace and its base trace agree. -/
def HasPermEdge (l : QueryLog (duplexSpongeOracle StmtIn U))
    (a b : CanonicalSpongeState U) : Prop :=
  (⟨dsPermQuery a, b⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ l ∨
    (⟨dsPermInvQuery b, a⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ l

omit [SpongeUnit U] in
/-- Edges are preserved by `getBaseTrace`: this is the transfer that makes every `¬E` consequence
below available on the raw trace. -/
lemma hasPermEdge_getBaseTrace {tr : QueryLog (duplexSpongeOracle StmtIn U)}
    {a b : CanonicalSpongeState U} (h : HasPermEdge tr a b) :
    HasPermEdge (getBaseTrace tr) a b := by
  rcases h with h | h <;> rcases mem_getBaseTrace_or_mirror_mem h with h' | h'
  · exact Or.inl h'
  · exact Or.inr (by simpa using h')
  · exact Or.inr h'
  · exact Or.inl (by simpa using h')

end Structural

/-! ## Answer capacities on the base trace are pairwise distinct -/
section AnswerCapNodup

variable (tr : QueryLog (duplexSpongeOracle StmtIn U))

omit [SpongeUnit U] in
/-- **Answer-capacity injectivity, pointwise form.** Under `¬E`, distinct base indices carry
distinct answer capacities. -/
lemma answerCap_getElem_ne_of_not_E (h : ¬ E tr) {j j' : ℕ}
    (hj : j < (getBaseTrace tr).length) (hj' : j' < (getBaseTrace tr).length) (hne : j ≠ j') :
    answerCap (getBaseTrace tr)[j] ≠ answerCap (getBaseTrace tr)[j'] := by
  refine answerCap_inj tr (not_E_dup_of_not_E tr h) (List.getElem_mem hj)
    (List.getElem_mem hj') ?_
  intro hEq
  exact hne ((getBaseTrace_nodup tr).getElem_inj_iff.mp hEq)

omit [SpongeUnit U] in
/-- **Answer-capacity injectivity, membership form.** Under `¬E`, base entries with equal answer
capacities are equal. (Alias for `eq_of_answerCap_eq` with the `E`-shaped hypothesis.) -/
lemma eq_of_answerCap_eq_of_not_E (h : ¬ E tr)
    {e₁ e₂ : Sigma (duplexSpongeOracle StmtIn U)}
    (h1 : e₁ ∈ getBaseTrace tr) (h2 : e₂ ∈ getBaseTrace tr)
    (heq : answerCap e₁ = answerCap e₂) : e₁ = e₂ :=
  eq_of_answerCap_eq tr (not_E_dup_of_not_E tr h) h1 h2 heq

end AnswerCapNodup

/-! ## An answer capacity never repeats an earlier-or-equal query capacity -/
section AnswerCapVsQueryCap

variable (tr : QueryLog (duplexSpongeOracle StmtIn U))

omit [SpongeUnit U] in
/-- **Answer-vs-query distinctness, forward-input arm** (`isDuplicatedPriorCapacity` arm 4). Under
`¬E`, for base indices `j' ≤ j`, the answer capacity at `j` differs from the *input* capacity of a
forward entry at `j'`. -/
lemma answerCap_ne_fwdInputCap_le_of_not_E (h : ¬ E tr) {j' j : ℕ}
    (hj' : j' < (getBaseTrace tr).length) (hj : j < (getBaseTrace tr).length) (hle : j' ≤ j)
    {sIn sOut : CanonicalSpongeState U}
    (hEntry : (getBaseTrace tr)[j'] = ⟨dsPermQuery sIn, sOut⟩) :
    answerCap (getBaseTrace tr)[j] ≠ sIn.capacitySegment := by
  refine answerCap_ne_queryCap_le tr (not_E_dup_of_not_E tr h)
    (i := ⟨j', hj'⟩) (j := ⟨j, hj⟩) hle ?_
  change queryCap (getBaseTrace tr)[j'] = _
  rw [hEntry]; rfl

omit [SpongeUnit U] in
/-- **Answer-vs-query distinctness, inverse-query arm** (`isDuplicatedPriorCapacity` arm 5). Under
`¬E`, for base indices `j' ≤ j`, the answer capacity at `j` differs from the *query* capacity of an
inverse entry at `j'`. -/
lemma answerCap_ne_invQueryCap_le_of_not_E (h : ¬ E tr) {j' j : ℕ}
    (hj' : j' < (getBaseTrace tr).length) (hj : j < (getBaseTrace tr).length) (hle : j' ≤ j)
    {sOut sIn : CanonicalSpongeState U}
    (hEntry : (getBaseTrace tr)[j'] = ⟨dsPermInvQuery sOut, sIn⟩) :
    answerCap (getBaseTrace tr)[j] ≠ sOut.capacitySegment := by
  refine answerCap_ne_queryCap_le tr (not_E_dup_of_not_E tr h)
    (i := ⟨j', hj'⟩) (j := ⟨j, hj⟩) hle ?_
  change queryCap (getBaseTrace tr)[j'] = _
  rw [hEntry]; rfl

omit [SpongeUnit U] in
/-- No self-loop, base forward form: the `j' = j` instance of answer-vs-query distinctness (arm
4). -/
lemma no_self_loop_base_fwd_of_not_E (h : ¬ E tr) {sIn sOut : CanonicalSpongeState U}
    (hmem : (⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr) :
    sIn.capacitySegment ≠ sOut.capacitySegment := by
  obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hmem
  intro hcap
  refine answerCap_ne_fwdInputCap_le_of_not_E tr h hj hj le_rfl hEq ?_
  rw [hEq]
  exact hcap.symm

omit [SpongeUnit U] in
/-- No self-loop, base inverse form: the `j' = j` instance of answer-vs-query distinctness (arm
5). -/
lemma no_self_loop_base_inv_of_not_E (h : ¬ E tr) {sOut sIn : CanonicalSpongeState U}
    (hmem : (⟨dsPermInvQuery sOut, sIn⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr) :
    sIn.capacitySegment ≠ sOut.capacitySegment := by
  obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hmem
  intro hcap
  refine answerCap_ne_invQueryCap_le_of_not_E tr h hj hj le_rfl hEq ?_
  rw [hEq]
  exact hcap

end AnswerCapVsQueryCap

/-! ## Functionality of the base trace

The two "same query, two answers" facts are the two cases of `E_func`; the other four are the
items of [CO25, Definition 5.9]. -/
section BaseFunctional

variable (tr : QueryLog (duplexSpongeOracle StmtIn U))

omit [SpongeUnit U] in
/-- Injectivity of the inverse-permutation entry shape (mirror of `fwdEntry_inj`). -/
private lemma invEntry_inj {a a' b b' : CanonicalSpongeState U}
    (heq : (⟨dsPermInvQuery b, a⟩ : Sigma (duplexSpongeOracle StmtIn U))
      = ⟨dsPermInvQuery b', a'⟩) : b = b' ∧ a = a' := by
  rw [Sigma.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  rw [Sum.inr.injEq, Sum.inr.injEq] at h1
  subst h1
  exact ⟨rfl, eq_of_heq h2⟩

omit [SpongeUnit U] in
/-- `E_func` case 1(a): a forward query has at most one answer in the base trace. -/
lemma fwd_output_unique_base_of_not_E (h : ¬ E tr) {a b b' : CanonicalSpongeState U}
    (h1 : (⟨dsPermQuery a, b⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr)
    (h2 : (⟨dsPermQuery a, b'⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr) : b = b' := by
  by_contra hne
  refine not_E_func_of_not_E tr h ?_
  obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp h2
  have hij : i ≠ j := by
    intro he; subst he; exact hne (fwdEntry_inj (hgi.symm.trans hgj)).2
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨⟨j, hj⟩, a, b', Or.inl ⟨hgj, ⟨i, hi⟩, hlt, Or.inl ⟨b, hgi, hne⟩⟩⟩
  · exact ⟨⟨i, hi⟩, a, b, Or.inl ⟨hgi, ⟨j, hj⟩, hlt, Or.inl ⟨b', hgj, Ne.symm hne⟩⟩⟩

omit [SpongeUnit U] in
/-- `E_func` case 2(a): an inverse query has at most one answer in the base trace. -/
lemma inv_answer_unique_base_of_not_E (h : ¬ E tr) {a a' b : CanonicalSpongeState U}
    (h1 : (⟨dsPermInvQuery b, a⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr)
    (h2 : (⟨dsPermInvQuery b, a'⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr) : a = a' := by
  by_contra hne
  refine not_E_func_of_not_E tr h ?_
  obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp h2
  have hij : i ≠ j := by
    intro he; subst he; exact hne (invEntry_inj (hgi.symm.trans hgj)).2
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨⟨j, hj⟩, a', b, Or.inr ⟨hgj, ⟨i, hi⟩, hlt, Or.inl ⟨a, hgi, hne⟩⟩⟩
  · exact ⟨⟨i, hi⟩, a, b, Or.inr ⟨hgi, ⟨j, hj⟩, hlt, Or.inl ⟨a', hgj, Ne.symm hne⟩⟩⟩

omit [SpongeUnit U] in
/-- **[CO25, Definition 5.9]** Item 1 (`not_collisionFwdFwd_of_not_combined`): two forward entries
with the same output have the same input. -/
lemma fwd_input_unique_base_of_not_E (h : ¬ E tr) {a a' b : CanonicalSpongeState U}
    (h1 : (⟨dsPermQuery a, b⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr)
    (h2 : (⟨dsPermQuery a', b⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr) : a = a' := by
  by_contra hne
  exact not_collisionFwdFwd_of_not_combined tr h ⟨a, a', b, h1, h2, hne⟩

omit [SpongeUnit U] in
/-- **[CO25, Definition 5.9]** Item 2 (`not_collisionBwdBwd_of_not_combined`): two inverse entries
with the same answer have the same query. -/
lemma inv_query_unique_base_of_not_E (h : ¬ E tr) {a b b' : CanonicalSpongeState U}
    (h1 : (⟨dsPermInvQuery b, a⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr)
    (h2 : (⟨dsPermInvQuery b', a⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr) : b = b' := by
  by_contra hne
  exact not_collisionBwdBwd_of_not_combined tr h ⟨b, b', a, h1, h2, hne⟩

omit [SpongeUnit U] in
/-- **[CO25, Definition 5.9]** Item 3 (`not_collisionFwdBwd_of_not_combined`): a forward entry
`(a', b)` and an inverse entry `(b, a)` are consistent. -/
lemma fwd_inv_input_eq_of_not_E (h : ¬ E tr) {a a' b : CanonicalSpongeState U}
    (hfwd : (⟨dsPermQuery a', b⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr)
    (hinv : (⟨dsPermInvQuery b, a⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr) : a' = a := by
  by_contra hne
  exact not_collisionFwdBwd_of_not_combined tr h ⟨a', b, a, hfwd, hinv, hne⟩

omit [SpongeUnit U] in
/-- **[CO25, Definition 5.9]** Item 4 (`not_collisionBwdFwd_of_not_combined`): an inverse entry
`(b', a)` and a forward entry `(a, b)` are consistent. -/
lemma inv_fwd_output_eq_of_not_E (h : ¬ E tr) {a b b' : CanonicalSpongeState U}
    (hinv : (⟨dsPermInvQuery b', a⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr)
    (hfwd : (⟨dsPermQuery a, b⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr) : b' = b := by
  by_contra hne
  exact not_collisionBwdFwd_of_not_combined tr h ⟨b', a, b, hinv, hfwd, hne⟩

end BaseFunctional

/-! ## The `¬E` edge relation is a partial injection — on the base trace and on the raw trace -/
section EdgeFunctional

variable (tr : QueryLog (duplexSpongeOracle StmtIn U))

omit [SpongeUnit U] in
/-- Under `¬E`, the base trace's permutation edges are **functional**. -/
lemma hasPermEdge_output_unique_base_of_not_E (h : ¬ E tr) {a b b' : CanonicalSpongeState U}
    (h1 : HasPermEdge (getBaseTrace tr) a b) (h2 : HasPermEdge (getBaseTrace tr) a b') :
    b = b' := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact fwd_output_unique_base_of_not_E tr h h1 h2
  · exact (inv_fwd_output_eq_of_not_E tr h h2 h1).symm
  · exact inv_fwd_output_eq_of_not_E tr h h1 h2
  · exact inv_query_unique_base_of_not_E tr h h1 h2

omit [SpongeUnit U] in
/-- Under `¬E`, the base trace's permutation edges are **injective**. -/
lemma hasPermEdge_input_unique_base_of_not_E (h : ¬ E tr) {a a' b : CanonicalSpongeState U}
    (h1 : HasPermEdge (getBaseTrace tr) a b) (h2 : HasPermEdge (getBaseTrace tr) a' b) :
    a = a' := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact fwd_input_unique_base_of_not_E tr h h1 h2
  · exact fwd_inv_input_eq_of_not_E tr h h1 h2
  · exact (fwd_inv_input_eq_of_not_E tr h h2 h1).symm
  · exact inv_answer_unique_base_of_not_E tr h h1 h2

omit [SpongeUnit U] in
/-- **Raw-trace edge functionality.** Under `¬E`, the *raw* trace's permutation edges
are functional. -/
lemma hasPermEdge_output_unique_of_not_E (h : ¬ E tr) {a b b' : CanonicalSpongeState U}
    (h1 : HasPermEdge tr a b) (h2 : HasPermEdge tr a b') : b = b' :=
  hasPermEdge_output_unique_base_of_not_E tr h (hasPermEdge_getBaseTrace h1)
    (hasPermEdge_getBaseTrace h2)

omit [SpongeUnit U] in
/-- **Raw-trace edge injectivity.** Under `¬E`, the *raw* trace's permutation edges are
injective. -/
lemma hasPermEdge_input_unique_of_not_E (h : ¬ E tr) {a a' b : CanonicalSpongeState U}
    (h1 : HasPermEdge tr a b) (h2 : HasPermEdge tr a' b) : a = a' :=
  hasPermEdge_input_unique_base_of_not_E tr h (hasPermEdge_getBaseTrace h1)
    (hasPermEdge_getBaseTrace h2)

omit [SpongeUnit U] in
/-- **No self-loops on the raw trace.**  Under `¬E`, an edge recorded anywhere in `tr`
never connects two states with the same capacity segment. -/
lemma no_self_loop_of_not_E (h : ¬ E tr) {a b : CanonicalSpongeState U}
    (he : HasPermEdge tr a b) : a.capacitySegment ≠ b.capacitySegment := by
  rcases hasPermEdge_getBaseTrace he with h' | h'
  · exact no_self_loop_base_fwd_of_not_E tr h h'
  · exact no_self_loop_base_inv_of_not_E tr h h'

end EdgeFunctional

/-! ## The `tr_∇` tables are partial injections under `¬E`

`TraceNabla.IsSubsetOfQueryLog`'s permutation clause is `HasPermEdge`, so the edge facts above
transfer to every table contained in the log. -/
section TraceNablaTables

open DSTraceStorage

variable [DecidableEq StmtIn] [DecidableEq U] {T_H T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]
  (tr : QueryLog (duplexSpongeOracle StmtIn U))
  (trΔ : TraceNabla T_H T_P StmtIn U)

omit [SpongeSize U] in
private lemma mem_toMultiSet_iff_mem_entries {T K V : Type} [DecidableEq K] [DecidableEq V]
    [LawfulTraceTable T K V] (t : T) (pair : K × V) :
    pair ∈ LawfulTraceTable.toMultiSet t ↔ pair ∈ TraceTableOps.entries t := by
  rw [← LawfulTraceTable.toMultiSet_ofEntries]
  exact Multiset.mem_coe

/-- Mirroring the log is stronger than being a subset of it. -/
lemma isSubsetOfQueryLog_of_mirrorsQueryLog (hMirror : trΔ.MirrorsQueryLog tr) :
    trΔ.IsSubsetOfQueryLog tr :=
  ⟨fun stmt cap hmem => (hMirror.1 stmt cap).mpr hmem,
    fun sIn sOut hmem => (hMirror.2 sIn sOut).mpr hmem⟩

/-- The permutation table's entries are exactly edges of the underlying log. -/
lemma hasPermEdge_of_mem_entries_p (hsub : trΔ.IsSubsetOfQueryLog tr)
    {a b : CanonicalSpongeState U} (hmem : (a, b) ∈ TraceTableOps.entries trΔ.p) :
    HasPermEdge tr a b := hsub.2 a b hmem

/-- Under `¬E`, `tr_∇.p` is functional: one input has at most one recorded output. -/
lemma entries_p_output_unique_of_not_E (h : ¬ E tr) (hsub : trΔ.IsSubsetOfQueryLog tr)
    {a b b' : CanonicalSpongeState U} (h1 : (a, b) ∈ TraceTableOps.entries trΔ.p)
    (h2 : (a, b') ∈ TraceTableOps.entries trΔ.p) : b = b' :=
  hasPermEdge_output_unique_of_not_E tr h (hasPermEdge_of_mem_entries_p tr trΔ hsub h1)
    (hasPermEdge_of_mem_entries_p tr trΔ hsub h2)

/-- Under `¬E`, `tr_∇.p` is injective: one output has at most one recorded input. -/
lemma entries_p_input_unique_of_not_E (h : ¬ E tr) (hsub : trΔ.IsSubsetOfQueryLog tr)
    {a a' b : CanonicalSpongeState U} (h1 : (a, b) ∈ TraceTableOps.entries trΔ.p)
    (h2 : (a', b) ∈ TraceTableOps.entries trΔ.p) : a = a' :=
  hasPermEdge_input_unique_of_not_E tr h (hasPermEdge_of_mem_entries_p tr trΔ hsub h1)
    (hasPermEdge_of_mem_entries_p tr trΔ hsub h2)

/-- Under `¬E`, every recorded permutation pair is a *unique* forward lookup: `inlu` succeeds. -/
lemma inlu_p_eq_some_of_not_E (h : ¬ E tr) (hsub : trΔ.IsSubsetOfQueryLog tr)
    {a b : CanonicalSpongeState U} (hmem : (a, b) ∈ TraceTableOps.entries trΔ.p) :
    TraceTableOps.inlu trΔ.p a = some b := by
  rw [LawfulTraceTable.inlu_eq_some]
  refine ⟨(mem_toMultiSet_iff_mem_entries _ _).mpr hmem, fun b' hb' => ?_⟩
  exact entries_p_output_unique_of_not_E tr trΔ h hsub
    ((mem_toMultiSet_iff_mem_entries _ _).mp hb') hmem

/-- Under `¬E`, every recorded permutation pair is a *unique* backward lookup: `outlu` succeeds. -/
lemma outlu_p_eq_some_of_not_E (h : ¬ E tr) (hsub : trΔ.IsSubsetOfQueryLog tr)
    {a b : CanonicalSpongeState U} (hmem : (a, b) ∈ TraceTableOps.entries trΔ.p) :
    TraceTableOps.outlu trΔ.p b = some a := by
  rw [LawfulTraceTable.outlu_eq_some]
  refine ⟨(mem_toMultiSet_iff_mem_entries _ _).mpr hmem, fun a' ha' => ?_⟩
  exact entries_p_input_unique_of_not_E tr trΔ h hsub
    ((mem_toMultiSet_iff_mem_entries _ _).mp ha') hmem

end TraceNablaTables

end DuplexSpongeFS.Hyb0Hyb1
