/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.Probability

/-!
# Prefix stability for per-index bad events

This file contains pure trace/list lemmas used by the Lemma 5.8 state-invariant arguments.
The main statement is `E_at_of_getBaseTrace_append_eq`: once a later trace has a base trace
extending an earlier base trace, every earlier per-index bad-event witness remains a witness at
the same base index.

The lemmas here deliberately do not mention the oracle-wrapper state machine or probability
monad.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

open scoped ENNReal

namespace DuplexSpongeFS

namespace BadEventDS

open DuplexSpongeFS.DSTraceStorage

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U]

omit [SpongeUnit U] in
/-- If a later trace has base trace `getBaseTrace trace ++ extra`, then old base-trace entries
at old indices are unchanged. -/
lemma getBaseTrace_getElem_eq_of_append_eq
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (hj : j < (getBaseTrace trace).length)
    (hj' : j < (getBaseTrace trace').length) :
    (getBaseTrace trace')[j]'hj' = (getBaseTrace trace)[j]'hj := by
  rw [List.getElem_of_eq hbt, List.getElem_append_left hj]

omit [SpongeUnit U] in
/-- Helper combining append stability with transport along `getBaseTrace trace' = ...`. -/
lemma duplicated_event_lift_append
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (hj : j < (getBaseTrace trace).length)
    {capSeg : Vector U (SpongeSize.C U)}
    (hdup : isDuplicatedPriorCapacity (getBaseTrace trace) ⟨j, hj⟩ capSeg)
    (hjNew : j < (getBaseTrace trace').length) :
    isDuplicatedPriorCapacity (getBaseTrace trace') ⟨j, hjNew⟩ capSeg := by
  simpa only [isDuplicatedPriorCapacity_iff_prefix, hbt,
    List.take_append_of_le_length (Nat.le_of_lt hj),
    List.take_append_of_le_length (Nat.succ_le_of_lt hj)] using hdup

omit [SpongeUnit U] in
/-- Reflect a duplicate-capacity witness from an appended base trace to its left prefix. -/
lemma duplicated_event_reflect_append
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (hj : j < (getBaseTrace trace).length)
    {capSeg : Vector U (SpongeSize.C U)}
    (hdup : isDuplicatedPriorCapacity (getBaseTrace trace')
      ⟨j, by
        rw [hbt, List.length_append]
        exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)⟩ capSeg) :
    isDuplicatedPriorCapacity (getBaseTrace trace) ⟨j, hj⟩ capSeg := by
  simpa only [isDuplicatedPriorCapacity_iff_prefix, hbt,
    List.take_append_of_le_length (Nat.le_of_lt hj),
    List.take_append_of_le_length (Nat.succ_le_of_lt hj)] using hdup

omit [SpongeUnit U] in
lemma E_h_at_of_getBaseTrace_append_eq
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (hj : j < (getBaseTrace trace).length)
    (h : E_h_at trace j) :
    E_h_at trace' j := by
  unfold E_h_at at h ⊢
  rcases h with ⟨_, capSeg, hentry, hdup⟩
  let hjNew : j < (getBaseTrace trace').length := by
    rw [hbt, List.length_append]
    exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
  refine ⟨hjNew, capSeg, ?_, duplicated_event_lift_append hbt hj hdup hjNew⟩
  rcases hentry with ⟨stmt, hidx⟩
  exact ⟨stmt, (getBaseTrace_getElem_eq_of_append_eq hbt hj hjNew).trans hidx⟩

omit [SpongeUnit U] in
/-- A hash duplicate event at an old base index is equivalent in a trace and any of its base
trace extensions.  This is the reverse half of the first-bad prefix transport. -/
lemma E_h_at_of_getBaseTrace_append_eq_of_lt
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (hj : j < (getBaseTrace trace).length)
    (h : E_h_at trace' j) :
    E_h_at trace j := by
  unfold E_h_at at h ⊢
  rcases h with ⟨hjNew, capSeg, hentry, hdup⟩
  refine ⟨hj, capSeg, ?_, duplicated_event_reflect_append hbt hj hdup⟩
  rcases hentry with ⟨stmt, hidx⟩
  exact ⟨stmt, (getBaseTrace_getElem_eq_of_append_eq hbt hj hjNew).symm.trans hidx⟩

omit [SpongeUnit U] in
lemma E_p_at_of_getBaseTrace_append_eq
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (hj : j < (getBaseTrace trace).length)
    (h : E_p_at trace j) :
    E_p_at trace' j := by
  unfold E_p_at at h ⊢
  rcases h with ⟨_, capSeg, hentry, hdup⟩
  let hjNew : j < (getBaseTrace trace').length := by
    rw [hbt, List.length_append]
    exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
  refine ⟨hjNew, capSeg, ?_, duplicated_event_lift_append hbt hj hdup hjNew⟩
  rcases hentry with ⟨stateIn, stateOut, hidx, hcap⟩
  exact ⟨stateIn, stateOut,
    (getBaseTrace_getElem_eq_of_append_eq hbt hj hjNew).trans hidx, hcap⟩

omit [SpongeUnit U] in
/-- Reflect a permutation duplicate event from an extension to an old base index. -/
lemma E_p_at_of_getBaseTrace_append_eq_of_lt
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (hj : j < (getBaseTrace trace).length)
    (h : E_p_at trace' j) :
    E_p_at trace j := by
  unfold E_p_at at h ⊢
  rcases h with ⟨hjNew, capSeg, hentry, hdup⟩
  refine ⟨hj, capSeg, ?_, duplicated_event_reflect_append hbt hj hdup⟩
  rcases hentry with ⟨stateIn, stateOut, hidx, hcap⟩
  exact ⟨stateIn, stateOut,
    (getBaseTrace_getElem_eq_of_append_eq hbt hj hjNew).symm.trans hidx, hcap⟩

omit [SpongeUnit U] in
lemma E_pinv_at_of_getBaseTrace_append_eq
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (hj : j < (getBaseTrace trace).length)
    (h : E_pinv_at trace j) :
    E_pinv_at trace' j := by
  unfold E_pinv_at at h ⊢
  rcases h with ⟨_, capSeg, hentry, hdup⟩
  let hjNew : j < (getBaseTrace trace').length := by
    rw [hbt, List.length_append]
    exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
  refine ⟨hjNew, capSeg, ?_, duplicated_event_lift_append hbt hj hdup hjNew⟩
  rcases hentry with ⟨stateOut, stateIn, hidx, hcap⟩
  exact ⟨stateOut, stateIn,
    (getBaseTrace_getElem_eq_of_append_eq hbt hj hjNew).trans hidx, hcap⟩

omit [SpongeUnit U] in
/-- Reflect an inverse-permutation duplicate event from an extension to an old base index. -/
lemma E_pinv_at_of_getBaseTrace_append_eq_of_lt
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (hj : j < (getBaseTrace trace).length)
    (h : E_pinv_at trace' j) :
    E_pinv_at trace j := by
  unfold E_pinv_at at h ⊢
  rcases h with ⟨hjNew, capSeg, hentry, hdup⟩
  refine ⟨hj, capSeg, ?_, duplicated_event_reflect_append hbt hj hdup⟩
  rcases hentry with ⟨stateOut, stateIn, hidx, hcap⟩
  exact ⟨stateOut, stateIn,
    (getBaseTrace_getElem_eq_of_append_eq hbt hj hjNew).symm.trans hidx, hcap⟩

omit [SpongeUnit U] in
lemma E_func_at_of_getBaseTrace_append_eq
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (hj : j < (getBaseTrace trace).length)
    (h : E_func_at trace j) :
    E_func_at trace' j := by
  have hjNew : j < (getBaseTrace trace').length := by
    rw [hbt, List.length_append]; omega
  unfold E_func_at at h ⊢
  rcases h with ⟨_, stateIn, stateOut, h⟩
  refine ⟨hjNew, stateIn, stateOut, ?_⟩
  refine Or.imp ?_ ?_ h <;> rintro ⟨hNow, hPrior⟩
  all_goals
    refine ⟨(getBaseTrace_getElem_eq_of_append_eq hbt hj hjNew).trans hNow, ?_⟩
    rcases hPrior with ⟨j', hlt, hprior⟩
    have hjpNew : j'.1 < (getBaseTrace trace').length := by
      rw [hbt, List.length_append]; omega
    refine ⟨⟨j'.1, hjpNew⟩, hlt, ?_⟩
    rcases hprior with ⟨s, hidx, hne⟩ | ⟨s, hidx, hne⟩
    · exact Or.inl ⟨s, (getBaseTrace_getElem_eq_of_append_eq hbt j'.2 hjpNew).trans hidx, hne⟩
    · exact Or.inr ⟨s, (getBaseTrace_getElem_eq_of_append_eq hbt j'.2 hjpNew).trans hidx, hne⟩

omit [SpongeUnit U] in
/-- Reflect a functionality event from an extension to an old base index.  Both entries in its
witness lie at indices at most `j`, so neither can be introduced by the appended suffix. -/
lemma E_func_at_of_getBaseTrace_append_eq_of_lt
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (hj : j < (getBaseTrace trace).length)
    (h : E_func_at trace' j) :
    E_func_at trace j := by
  unfold E_func_at at h ⊢
  rcases h with ⟨hjNew, stateIn, stateOut, h⟩
  refine ⟨hj, stateIn, stateOut, ?_⟩
  refine Or.imp ?_ ?_ h <;> rintro ⟨hNow, hPrior⟩
  all_goals
    refine ⟨(getBaseTrace_getElem_eq_of_append_eq hbt hj hjNew).symm.trans hNow, ?_⟩
    rcases hPrior with ⟨j', hlt, hprior⟩
    have hjp : j'.1 < (getBaseTrace trace).length := Nat.lt_trans hlt hj
    refine ⟨⟨j'.1, hjp⟩, hlt, ?_⟩
    rcases hprior with ⟨s, hidx, hne⟩ | ⟨s, hidx, hne⟩
    · exact Or.inl ⟨s, (getBaseTrace_getElem_eq_of_append_eq hbt hjp j'.2).symm.trans hidx, hne⟩
    · exact Or.inr ⟨s, (getBaseTrace_getElem_eq_of_append_eq hbt hjp j'.2).symm.trans hidx, hne⟩

omit [SpongeUnit U] in
/-- Any old per-index bad event remains true after extending the base trace by an arbitrary
suffix. -/
lemma E_at_of_getBaseTrace_append_eq
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (h : E_at trace j) :
    E_at trace' j := by
  have hj : j < (getBaseTrace trace).length := E_at_lt_length trace h
  rcases h with hH | hP | hPinv | hFunc
  · exact Or.inl (E_h_at_of_getBaseTrace_append_eq hbt hj hH)
  · exact Or.inr (Or.inl (E_p_at_of_getBaseTrace_append_eq hbt hj hP))
  · exact Or.inr (Or.inr (Or.inl (E_pinv_at_of_getBaseTrace_append_eq hbt hj hPinv)))
  · exact Or.inr (Or.inr (Or.inr (E_func_at_of_getBaseTrace_append_eq hbt hj hFunc)))

omit [SpongeUnit U] in
/-- Every per-index event whose index lies in a base-trace prefix reflects from an arbitrary
suffix extension to that prefix. -/
lemma E_at_of_getBaseTrace_append_eq_of_lt
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (hj : j < (getBaseTrace trace).length)
    (h : E_at trace' j) :
    E_at trace j := by
  rcases h with hH | hP | hPinv | hFunc
  · exact Or.inl (E_h_at_of_getBaseTrace_append_eq_of_lt hbt hj hH)
  · exact Or.inr (Or.inl (E_p_at_of_getBaseTrace_append_eq_of_lt hbt hj hP))
  · exact Or.inr (Or.inr (Or.inl (E_pinv_at_of_getBaseTrace_append_eq_of_lt hbt hj hPinv)))
  · exact Or.inr (Or.inr (Or.inr (E_func_at_of_getBaseTrace_append_eq_of_lt hbt hj hFunc)))

omit [SpongeUnit U] in
/-- Global bad-event monotonicity under a base-trace suffix extension. -/
lemma E_of_getBaseTrace_append_eq
    {trace trace' : QueryLog (duplexSpongeOracle StmtIn U)}
    {extra : QueryLog (duplexSpongeOracle StmtIn U)}
    (hbt : getBaseTrace trace' = getBaseTrace trace ++ extra)
    (h : E trace) :
    E trace' := by
  obtain ⟨j, hj⟩ := (E_iff_exists_E_at trace).mp h
  exact (E_iff_exists_E_at trace').mpr ⟨j, E_at_of_getBaseTrace_append_eq hbt hj⟩

omit [SpongeUnit U] in
/-- At a first-bad position, excluding the functional branch leaves exactly the canonical
capacity event.  This is the small classifier used by every fresh rate-only leaf: a certified
table miss rules out `E_func`, so a monitor stop is charged to the one freshly sampled capacity. -/
lemma E_cap_at_of_E_first_at_of_not_E_func
    {trace : QueryLog (duplexSpongeOracle StmtIn U)} {j : ℕ}
    (hFirst : E_first_at trace j) (hNotFunc : ¬ E_func trace) :
    E_cap_at trace j := by
  rcases hFirst.1 with hHash | hPerm | hInv | hFunc
  · exact Or.inl hHash
  · exact Or.inr (Or.inl hPerm)
  · exact Or.inr (Or.inr hInv)
  · exact False.elim (hNotFunc ((E_func_iff_exists_at trace).mpr ⟨j, hFunc⟩))

end BadEventDS

end DuplexSpongeFS
