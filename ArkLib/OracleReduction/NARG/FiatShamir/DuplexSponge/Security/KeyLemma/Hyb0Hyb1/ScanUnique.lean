/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ScanBasics
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.ForkTime

/-!
# Uniqueness of the scan lookups under `¬E`

Under `¬E`, the predecessor lookup of the forward-first scan `backTrackFwd`, the hash-anchor
lookup and `LookAhead`'s successor lookup each return at most one candidate. Predecessors are read
from forward-first pairs only, since an inverse query can place an arbitrary pair in the table.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.Hyb0Hyb1

open BadEventDS DSTraceStorage Backtrack

variable {StmtIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U]

/-! ## Forward-first pairs survive into the base trace as forward entries -/
section ForwardFirstBase

/-- The forward entry of a forward-first pair really occurs in the raw trace. -/
lemma mem_of_permutationForwardFirst
    {tr : QueryLog (duplexSpongeOracle StmtIn U)} {a b : CanonicalSpongeState U}
    (h : PermutationForwardFirst tr a b) :
    (⟨dsPermQuery a, b⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ tr := by
  obtain ⟨pre, suffix, hTrace, -⟩ := h
  rw [hTrace]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- A pair whose first raw occurrence is the forward query `p(a) = b` is kept by `getBaseTrace` in
that orientation, since deduplication ([CO25, Definitions 5.5-5.6]) keeps first occurrences. -/
lemma mem_getBaseTrace_of_permutationForwardFirst
    {tr : QueryLog (duplexSpongeOracle StmtIn U)} {a b : CanonicalSpongeState U}
    (h : PermutationForwardFirst tr a b) :
    (⟨dsPermQuery a, b⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ getBaseTrace tr := by
  obtain ⟨pre, suffix, rfl, hFresh⟩ := h
  apply mem_getBaseTrace_of_getElem?_not_redundant _ (k := pre.length) (by simp)
  simpa only [List.take_left] using
    not_isRedundantEntryOfPrefix_of_normalizedPermutationPair_fresh rfl hFresh

end ForwardFirstBase

/-! ## Scan lookups are subsingletons under `¬E` -/
section Lookups

open Lookahead

variable [DecidableEq StmtIn] [DecidableEq U] {T_H T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]
  (tr : QueryLog (duplexSpongeOracle StmtIn U))
  (trΔ : TraceNabla T_H T_P StmtIn U)

omit [SpongeSize U] in
/-- A duplicate-free list all of whose members coincide has at most one element. -/
private lemma length_le_one_of_nodup_of_subsingleton {α : Type _} {l : List α}
    (hnd : l.Nodup) (hsub : ∀ a ∈ l, ∀ b ∈ l, a = b) : l.length ≤ 1 := by
  match l with
  | [] => simp
  | [_] => simp
  | a :: b :: t =>
      have hab : a = b := hsub a (by simp) b (by simp)
      subst hab
      exact absurd (List.mem_cons_self ..) (List.nodup_cons.mp hnd).1

/-- Membership in the `BackTrack` Step 2(b) candidate list. -/
lemma mem_predecessorEntries_iff (cap : Vector U (SpongeSize.C U))
    (pair : CanonicalSpongeState U × CanonicalSpongeState U) :
    pair ∈ predecessorEntries trΔ cap ↔
      pair ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p ∧
        pair.2.capacitySegment = cap := by
  classical
  simp only [predecessorEntries, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, hEq⟩
    split at hEq
    · next hcap => exact ⟨(Option.some.inj hEq) ▸ hq, by rw [← Option.some.inj hEq]; exact hcap⟩
    · exact absurd hEq (by simp)
  · rintro ⟨hmem, hcap⟩
    exact ⟨pair, hmem, by rw [ite_eq_left hcap]⟩

/-- Membership in the `BackTrack` Step 2(c) hash-anchor list. -/
lemma mem_hashAnchorStmts_iff (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn) :
    stmt ∈ hashAnchorStmts trΔ cap ↔
      (stmt, cap) ∈ TraceTableOps.entries (V := Vector U (SpongeSize.C U)) trΔ.h := by
  classical
  simp only [hashAnchorStmts, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, hEq⟩
    split at hEq
    · next hcap => rw [← Option.some.inj hEq, ← hcap]; simpa using hq
    · exact absurd hEq (by simp)
  · intro hmem
    exact ⟨(stmt, cap), hmem, by simp⟩

/-- Membership in the `LookAhead` Step 1 successor list. -/
lemma mem_successorCandidates_iff (s next : CanonicalSpongeState U) :
    next ∈ successorCandidates (T_P := T_P) (U := U) trΔ.p s ↔
      (s, next) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p :=
  Lookahead.mem_successorCandidates_iff_mem_entries trΔ.p s next

/-! ### The forward-first predecessor lookup is a subsingleton -/

/-- `tr_∇` with its permutation table replaced by the **forward-first sub-index**: exactly the
table `backTrackFwd` scans. -/
def forwardIndexNabla : TraceNabla T_H T_P StmtIn U :=
  { trΔ with p := buildForwardPermutationIndex tr trΔ.p }

/-- The forward-first sub-index replaces the permutation table. -/
@[simp] lemma forwardIndexNabla_p :
    (forwardIndexNabla tr trΔ).p = buildForwardPermutationIndex tr trΔ.p := rfl

/-- Every pair of the forward-first sub-index is forward-first in the raw trace. -/
lemma permutationForwardFirst_of_mem_entries_forwardIndex
    {pair : CanonicalSpongeState U × CanonicalSpongeState U}
    (hmem : pair ∈ TraceTableOps.entries (V := CanonicalSpongeState U)
      (forwardIndexNabla tr trΔ).p) :
    PermutationForwardFirst tr pair.1 pair.2 :=
  ((mem_entries_buildForwardPermutationIndex tr trΔ.p pair).mp hmem).2

/-- The forward entry of any pair of the forward-first sub-index sits in the base trace. -/
lemma mem_getBaseTrace_of_mem_entries_forwardIndex
    {pair : CanonicalSpongeState U × CanonicalSpongeState U}
    (hmem : pair ∈ TraceTableOps.entries (V := CanonicalSpongeState U)
      (forwardIndexNabla tr trΔ).p) :
    (⟨dsPermQuery pair.1, pair.2⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr :=
  mem_getBaseTrace_of_permutationForwardFirst
    (permutationForwardFirst_of_mem_entries_forwardIndex tr trΔ hmem)

/-- **Predecessor uniqueness, pointwise form.** Under `¬E`, two forward-first pairs with the same
output capacity are the same pair, by answer-capacity injectivity on the base trace. -/
theorem eq_of_mem_predecessorEntries_forwardIndex_of_not_E (h : ¬ E tr)
    {cap : Vector U (SpongeSize.C U)} {pair pair' : CanonicalSpongeState U × CanonicalSpongeState U}
    (hp : pair ∈ predecessorEntries (forwardIndexNabla tr trΔ) cap)
    (hp' : pair' ∈ predecessorEntries (forwardIndexNabla tr trΔ) cap) : pair = pair' := by
  rw [mem_predecessorEntries_iff] at hp hp'
  have hEq := eq_of_answerCap_eq_of_not_E tr h
    (mem_getBaseTrace_of_mem_entries_forwardIndex tr trΔ hp.1)
    (mem_getBaseTrace_of_mem_entries_forwardIndex tr trΔ hp'.1)
    (by simpa only [answerCap] using hp.2.trans hp'.2.symm)
  obtain ⟨h1, h2⟩ := fwdEntry_inj hEq
  exact Prod.ext h1 h2

/-- **Predecessor uniqueness.** Under `¬E`, `BackTrack`'s Step 2(b) lookup over the forward-first
sub-index returns at most one candidate, so the scan never detects a predecessor fork. -/
theorem predecessorEntriesFwd_length_le_one_of_not_E (h : ¬ E tr)
    (cap : Vector U (SpongeSize.C U)) :
    (predecessorEntries (forwardIndexNabla tr trΔ) cap).length ≤ 1 :=
  length_le_one_of_nodup_of_subsingleton (List.nodup_dedup _)
    (fun _ ha _ hb => eq_of_mem_predecessorEntries_forwardIndex_of_not_E tr trΔ h ha hb)

/-! ### The hash-anchor lookup is a subsingleton -/

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- Two hash anchors at the same state give two complete empty chains, so [CO25, Lemma 5.14]
identifies their statements. -/
private lemma hash_stmt_eq_of_not_E_fork (h : ¬ E tr)
    (state : CanonicalSpongeState U) {x y : StmtIn}
    (hx : (⟨dsHashQuery x, state.capacitySegment⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ tr)
    (hy : (⟨dsHashQuery y, state.capacitySegment⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ tr) : x = y := by
  classical
  let chain (stmt : StmtIn) (hh : (⟨dsHashQuery stmt, state.capacitySegment⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ tr) : BacktrackSequence tr state :=
    { stmt := stmt
      inputState := [state]
      outputState := []
      inputState_length_eq_outputState_length_succ := rfl
      last_inputState_eq_state := rfl
      hash_in_trace := hh
      permute_or_inv_in_trace := fun i => Fin.elim0 i
      capacitySegment_output_eq_input := fun i => Fin.elim0 i
      capacitySegment_input_ne_output := fun i => Fin.elim0 i }
  let family : S_BT tr state :=
    { seqFamily := {chain x hx, chain y hy}
      maximality := by
        intro a ha b hb hab heq
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact hab (BacktrackSequence.ext heq.1 rfl rfl)
        · exact hab (BacktrackSequence.ext heq.1 rfl rfl)
        · exact hab rfl }
  have hc : family.seqFamily.card ≤ 1 :=
    Nat.le_of_not_gt (not_E_fork_of_not_E tr state h family)
  have he := (Finset.card_le_one.mp hc) (chain x hx) (by simp [family])
    (chain y hy) (by simp [family])
  exact congrArg BacktrackSequence.stmt he

/-- **Hash-anchor uniqueness.** Under `¬E`, `BackTrack`'s Step 2(c) hash-anchor lookup returns at
most one statement, so the scan never detects a hash fork. -/
theorem hashAnchorStmts_length_le_one_of_not_E (h : ¬ E tr)
    (hsub : trΔ.IsSubsetOfQueryLog tr) (cap : Vector U (SpongeSize.C U)) :
    (hashAnchorStmts trΔ cap).length ≤ 1 := by
  refine length_le_one_of_nodup_of_subsingleton (List.nodup_dedup _) ?_
  intro a ha b hb
  rw [mem_hashAnchorStmts_iff] at ha hb
  let state : CanonicalSpongeState U :=
    ((Vector.replicate (SpongeSize.R U) (0 : U)).append cap).cast (SpongeSize.R_plus_C_eq_N U)
  have hcap : state.capacitySegment = cap := by
    change Vector.drop ((Vector.append (Vector.replicate (SpongeSize.R U) (0 : U)) cap).cast
      (SpongeSize.R_plus_C_eq_N U)) (SpongeSize.R U) = cap
    ext i
    simp only [Vector.drop_eq_cast_extract, Vector.getElem_cast, Vector.getElem_extract]
    have hi : (SpongeSize.R U) + i < (SpongeSize.R U) + (SpongeSize.C U) := by
      rw [SpongeSize.R_plus_C_eq_N]
      omega
    change ((Vector.replicate (SpongeSize.R U) (0 : U)) ++ cap)[(SpongeSize.R U) + i]'hi = cap[i]
    rw [Vector.getElem_append_right]
    · simp only [Nat.add_sub_cancel_left]
      rfl
    · omega
  apply hash_stmt_eq_of_not_E_fork tr h state
  · simpa only [hcap] using hsub.1 _ _ ha
  · simpa only [hcap] using hsub.1 _ _ hb

/-- A hash anchor and a forward-first predecessor cannot meet at the same capacity
on a good trace. Their distinct query tags would have equal answer capacities. -/
private lemma no_hash_predecessor_overlap_of_not_E (h : ¬ E tr)
    (hsub : trΔ.IsSubsetOfQueryLog tr) (cap : Vector U (SpongeSize.C U))
    {pair : CanonicalSpongeState U × CanonicalSpongeState U} {stmt : StmtIn}
    (hp : pair ∈ predecessorEntries (forwardIndexNabla tr trΔ) cap)
    (hh : stmt ∈ hashAnchorStmts (forwardIndexNabla tr trΔ) cap) : False := by
  obtain ⟨hp, hcap⟩ := (mem_predecessorEntries_iff _ cap pair).mp hp
  have hh' := (mem_hashAnchorStmts_iff _ cap stmt).mp hh
  have hhash := hsub.forwardIndex.1 _ _ hh'
  have he := eq_of_answerCap_eq_of_not_E tr h
    (mem_getBaseTrace_of_mem_entries_forwardIndex tr trΔ hp)
    (hash_mem_getBaseTrace_of_mem hhash) (by simpa only [answerCap] using hcap)
  cases he

/-- **[CO25, Lemma 5.14, local-candidate adaptation].** At each capacity, the combined
number of forward-first predecessors and hash anchors is at most one: no two hash anchors, no
two permutation predecessors, and no mixed hash/permutation pair. -/
theorem scan_fork_exclusion_of_not_E (h : ¬ E tr)
    (hsub : trΔ.IsSubsetOfQueryLog tr) (cap : Vector U (SpongeSize.C U)) :
    (predecessorEntries (forwardIndexNabla tr trΔ) cap).length +
      (hashAnchorStmts (forwardIndexNabla tr trΔ) cap).length ≤ 1 := by
  have hp := predecessorEntriesFwd_length_le_one_of_not_E tr trΔ h cap
  have hh := hashAnchorStmts_length_le_one_of_not_E tr (forwardIndexNabla tr trΔ) h
    hsub.forwardIndex cap
  by_cases hnil : predecessorEntries (forwardIndexNabla tr trΔ) cap = []
  · simpa only [hnil, List.length_nil, Nat.zero_add] using hh
  · have hhash : hashAnchorStmts (forwardIndexNabla tr trΔ) cap = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro stmt hstmt
      obtain ⟨pair, hpair⟩ := List.exists_mem_of_ne_nil _ hnil
      exact no_hash_predecessor_overlap_of_not_E tr trΔ h hsub cap hpair hstmt
    simpa only [hhash, List.length_nil, Nat.add_zero] using hp

/-! ### Forward-first pairs are loop-free -/

omit [DecidableEq StmtIn] [DecidableEq U] in
/-- **Loop-freeness.** Under `¬E`, a forward-first pair never links two states with the same
capacity segment: this is the `j' = j` instance of answer-vs-query distinctness (arm 4). -/
theorem no_self_loop_fwdFirst_of_not_E (h : ¬ E tr) {a b : CanonicalSpongeState U}
    (hff : PermutationForwardFirst tr a b) : a.capacitySegment ≠ b.capacitySegment :=
  no_self_loop_base_fwd_of_not_E tr h (mem_getBaseTrace_of_permutationForwardFirst hff)

/-- Scan-facing form of loop-freeness: the candidate the scan continues with is never a self-loop,
so the `s_in.cap = s_out.cap` abort branch of `linearScanBackwards` is unreachable. -/
theorem no_self_loop_mem_predecessorEntries_forwardIndex_of_not_E (h : ¬ E tr)
    {cap : Vector U (SpongeSize.C U)} {pair : CanonicalSpongeState U × CanonicalSpongeState U}
    (hp : pair ∈ predecessorEntries (forwardIndexNabla tr trΔ) cap) :
    pair.1.capacitySegment ≠ pair.2.capacitySegment :=
  no_self_loop_fwdFirst_of_not_E tr h
    (permutationForwardFirst_of_mem_entries_forwardIndex tr trΔ
      ((mem_predecessorEntries_iff _ cap pair).mp hp).1)

/-! ### The `LookAhead` successor lookup is a subsingleton -/

/-- **Successor uniqueness.** Under `¬E`, `LookAhead`'s Step 1 successor lookup returns at most one
candidate, so `linearScanForwards` never reports a successor fork: two candidates would be one
input state with two recorded outputs. -/
theorem successorCandidates_subsingleton_of_not_E (h : ¬ E tr)
    (hsub : trΔ.IsSubsetOfQueryLog tr) (s : CanonicalSpongeState U) :
    (successorCandidates (T_P := T_P) (U := U) trΔ.p s).length ≤ 1 := by
  refine length_le_one_of_nodup_of_subsingleton (List.nodup_dedup _) ?_
  intro a ha b hb
  rw [mem_successorCandidates_iff] at ha hb
  exact entries_p_output_unique_of_not_E tr trΔ h hsub ha hb

end Lookups

end DuplexSpongeFS.Hyb0Hyb1
