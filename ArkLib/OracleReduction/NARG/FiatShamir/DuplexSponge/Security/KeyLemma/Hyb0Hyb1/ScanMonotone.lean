/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ScanUnique

/-!
# Acyclicity and fuel independence of `BackTrack` under `¬E`

Under `¬E` the capacity rank `capRank` strictly decreases along the backwards scan. Hence the
scan never revisits a capacity, `backTrackFwd` never returns `err` ([CO25, Claim 5.19]), and every
depth bound above the trace length gives the same result.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.Hyb0Hyb1

open BadEventDS DSTraceStorage Backtrack

variable {StmtIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]

/-! ## The capacity rank -/
section CapRank

variable (tr : QueryLog (duplexSpongeOracle StmtIn U))

/-- `capRank tr c`: one plus the base-trace position of the first entry that answers capacity `c`,
and `0` when no base entry answers `c`. Under `¬E` the backwards scan strictly decreases it. -/
noncomputable def capRank (c : Vector U (SpongeSize.C U)) : ℕ := by
  classical
  exact if (getBaseTrace tr).any (fun e => decide (answerCap e = c)) then
      (getBaseTrace tr).findIdx (fun e => decide (answerCap e = c)) + 1
    else 0

variable {tr}

omit [SpongeUnit U] in
/-- If no base entry answers `c`, the rank is `0`. -/
lemma capRank_eq_zero {c : Vector U (SpongeSize.C U)}
    (h : ∀ e ∈ getBaseTrace tr, answerCap e ≠ c) : capRank tr c = 0 := by
  classical
  rw [capRank, ite_eq_right]
  intro hany
  rw [List.any_eq_true] at hany
  obtain ⟨e, he, hc⟩ := hany
  exact h e he (by simpa using hc)

omit [SpongeUnit U] in
/-- If some base entry answers `c`, the rank is one plus the position of the *first* such
entry, and that position is a genuine index into the base trace. -/
lemma capRank_eq_succ_of_mem {c : Vector U (SpongeSize.C U)}
    {e : Sigma (duplexSpongeOracle StmtIn U)}
    (he : e ∈ getBaseTrace tr) (hc : answerCap e = c) :
    ∃ k, ∃ hk : k < (getBaseTrace tr).length,
      answerCap ((getBaseTrace tr)[k]'hk) = c ∧ capRank tr c = k + 1 := by
  classical
  have hex : ∃ x ∈ getBaseTrace tr, (fun e => decide (answerCap e = c)) x = true :=
    ⟨e, he, by simpa using hc⟩
  have hlt : (getBaseTrace tr).findIdx (fun e => decide (answerCap e = c))
      < (getBaseTrace tr).length := List.findIdx_lt_length_of_exists hex
  refine ⟨_, hlt, ?_, ?_⟩
  · simpa using List.findIdx_getElem (w := hlt)
  · rw [capRank, ite_eq_left]
    rw [List.any_eq_true]
    exact ⟨e, he, by simpa using hc⟩

omit [SpongeUnit U] in
/-- The rank is bounded by the base-trace length. -/
lemma capRank_le_length_getBaseTrace (c : Vector U (SpongeSize.C U)) :
    capRank tr c ≤ (getBaseTrace tr).length := by
  classical
  rw [capRank]
  split
  · next hany =>
      rw [List.any_eq_true] at hany
      exact List.findIdx_lt_length_of_exists hany
  · exact Nat.zero_le _

end CapRank

/-! ## The rank strictly decreases along a chain edge -/
section Monotone

variable (tr : QueryLog (duplexSpongeOracle StmtIn U))

omit [SpongeUnit U] in
/-- **Rank decrease, core.**  Under `¬E`, a *forward* base entry `p(a) = b` strictly decreases the
capacity rank: the entry answering `a.capacitySegment`, if any, sits strictly earlier in the
base trace than `⟨p, a, b⟩` itself (answer-vs-query distinctness, arm 4). -/
theorem capRank_lt_of_fwd_mem_getBaseTrace (h : ¬ E tr) {a b : CanonicalSpongeState U}
    (hmem : (⟨dsPermQuery a, b⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr) :
    capRank tr a.capacitySegment < capRank tr b.capacitySegment := by
  classical
  obtain ⟨j, hj, hjcap, hrankb⟩ :=
    capRank_eq_succ_of_mem (c := b.capacitySegment) hmem rfl
  have hjEntry : (getBaseTrace tr)[j]'hj
      = (⟨dsPermQuery a, b⟩ : Sigma (duplexSpongeOracle StmtIn U)) :=
    eq_of_answerCap_eq_of_not_E tr h (List.getElem_mem hj) hmem (by rw [hjcap]; rfl)
  by_cases hex : ∃ e ∈ getBaseTrace tr, answerCap e = a.capacitySegment
  · obtain ⟨e, he, hec⟩ := hex
    obtain ⟨k, hk, hkcap, hranka⟩ := capRank_eq_succ_of_mem he hec
    rw [hranka, hrankb]
    have hkj : k < j := by
      by_contra hle
      exact answerCap_ne_fwdInputCap_le_of_not_E tr h hj hk (Nat.le_of_not_lt hle) hjEntry hkcap
    omega
  · rw [capRank_eq_zero (fun e he hc => hex ⟨e, he, hc⟩), hrankb]
    omega

/-- **Rank decrease, forward-first form.** A forward-first pair strictly decreases the rank, since
its forward entry survives into the base trace. -/
theorem capRank_lt_of_permutationForwardFirst (h : ¬ E tr) {a b : CanonicalSpongeState U}
    (hff : PermutationForwardFirst tr a b) :
    capRank tr a.capacitySegment < capRank tr b.capacitySegment :=
  capRank_lt_of_fwd_mem_getBaseTrace tr h (mem_getBaseTrace_of_permutationForwardFirst hff)

omit [DecidableEq U] [SpongeUnit U] in
/-- Deduplication never lengthens: `|tr̄| ≤ |tr|`. -/
lemma getBaseTrace_length_le : (getBaseTrace tr).length ≤ tr.length := by
  exact (getBaseTrace_sublist tr).length_le

omit [SpongeUnit U] in
/-- The rank never exceeds the raw trace length — this is what makes the depth bound
`|tr| + 1` non-binding. -/
lemma capRank_le_length (c : Vector U (SpongeSize.C U)) : capRank tr c ≤ tr.length :=
  le_trans (capRank_le_length_getBaseTrace c) (getBaseTrace_length_le tr)

end Monotone

/-! ## The forward-first scan is acyclic -/
section Acyclic

variable [DecidableEq StmtIn] {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  (tr : QueryLog (duplexSpongeOracle StmtIn U))
  (trΔ : TraceNabla T_H T_P StmtIn U)

/-- **The scan step strictly decreases the rank.**  Every candidate the forward-first Step 2(b)
lookup at capacity `c` can return has strictly smaller input rank than `c`. -/
theorem capRank_lt_of_mem_predecessorEntries_forwardIndex (h : ¬ E tr)
    {cap : Vector U (SpongeSize.C U)} {pair : CanonicalSpongeState U × CanonicalSpongeState U}
    (hp : pair ∈ predecessorEntries (forwardIndexNabla tr trΔ) cap) :
    capRank tr pair.1.capacitySegment < capRank tr cap := by
  obtain ⟨hmem, hcap⟩ := (mem_predecessorEntries_iff _ cap pair).mp hp
  have hlt := capRank_lt_of_permutationForwardFirst tr h
    (permutationForwardFirst_of_mem_entries_forwardIndex tr trΔ hmem)
  rwa [hcap] at hlt

/-- **Acyclicity, rank form.** Along a forward-first chain the rank strictly decreases, so the chain
is no longer than the rank of its starting capacity. -/
theorem honestScanPrefixFwd_capRank_of_not_E (h : ¬ E tr) {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)} {cur : CanonicalSpongeState U}
    (hchain : HonestScanPrefix (forwardIndexNabla tr trΔ) stmt rem cur) :
    (∀ p ∈ rem, capRank tr p.1.capacitySegment < capRank tr cur.capacitySegment) ∧
      rem.length ≤ capRank tr cur.capacitySegment := by
  induction hchain with
  | anchor _ _ => exact ⟨by simp, by simp⟩
  | @step cur s_in s_out rem hPred _ _ ih =>
      have hstep : capRank tr s_in.capacitySegment < capRank tr cur.capacitySegment :=
        capRank_lt_of_mem_predecessorEntries_forwardIndex tr trΔ h
          (by rw [hPred]; exact List.mem_cons_self ..)
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hstep
        · exact lt_trans (ih.1 p hp) hstep
      · have := ih.2
        simp only [List.length_cons]
        omega

/-- **Acyclicity: cycle-freeness.**  The visited capacities of a forward-first chain are pairwise
distinct, so the scan's `s_in.capacitySegment ∈ vCap` branch is unreachable. -/
theorem honestScanPrefixFwd_capacities_nodup_of_not_E (h : ¬ E tr) {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)} {cur : CanonicalSpongeState U}
    (hchain : HonestScanPrefix (forwardIndexNabla tr trΔ) stmt rem cur) :
    (rem.map fun p => p.1.capacitySegment).Nodup := by
  induction hchain with
  | anchor _ _ => exact List.nodup_nil
  | @step cur s_in s_out rem hPred _ hRest ih =>
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hmem
      obtain ⟨p, hp, hpc⟩ := List.mem_map.mp hmem
      exact absurd hpc
        (Nat.ne_of_lt ((honestScanPrefixFwd_capRank_of_not_E tr trΔ h hRest).1 p hp) ∘
          congrArg (capRank tr))

/-- **Acyclicity: the seed obligation.** No input capacity of a forward-first chain equals the
capacity of its start state, which `linearBackTrack` seeds the visited list with. -/
theorem honestScanPrefixFwd_fresh_of_not_E (h : ¬ E tr) {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)} {cur : CanonicalSpongeState U}
    (hchain : HonestScanPrefix (forwardIndexNabla tr trΔ) stmt rem cur) :
    ∀ p ∈ rem, p.1.capacitySegment ≠ cur.capacitySegment := by
  intro p hp hEq
  exact absurd (congrArg (capRank tr) hEq)
    (Nat.ne_of_lt ((honestScanPrefixFwd_capRank_of_not_E tr trΔ h hchain).1 p hp))

/-- A forward-first chain is never longer than the raw trace: the depth bound `|tr| + 1` used by
`StdTrace` (and any larger one) never truncates it. -/
theorem honestScanPrefixFwd_length_le_of_not_E (h : ¬ E tr) {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)} {cur : CanonicalSpongeState U}
    (hchain : HonestScanPrefix (forwardIndexNabla tr trΔ) stmt rem cur) :
    rem.length ≤ tr.length :=
  le_trans (honestScanPrefixFwd_capRank_of_not_E tr trΔ h hchain).2 (capRank_le_length tr _)

/-- On a good trace, an anchored chain in the forward-first index is an honest scan prefix: every
lookup along it is unique, and its hash anchor has no competing permutation predecessor. -/
theorem honestScanPrefix_of_anchoredChain_of_not_E (h : ¬ E tr)
    (hsub : trΔ.IsSubsetOfQueryLog tr) {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {state : CanonicalSpongeState U}
    (hc : AnchoredChain (forwardIndexNabla tr trΔ) stmt rem state) :
    HonestScanPrefix (forwardIndexNabla tr trΔ) stmt rem state := by
  have hfork := scan_fork_exclusion_of_not_E tr trΔ h hsub
  have singleton : ∀ {α : Type} (xs : List α) (x : α),
      xs.length ≤ 1 → x ∈ xs → xs = [x] := by
    intro α xs x hl hm
    cases xs with
    | nil => simp at hm
    | cons a tail =>
      have ht : tail = [] := List.length_eq_zero_iff.mp (by
        simp only [List.length_cons] at hl
        omega)
      subst tail
      simpa using (List.mem_singleton.mp hm).symm
  induction hc with
  | @anchor cur hh =>
    have hb := hfork cur.capacitySegment
    have hp : 0 < (hashAnchorStmts (forwardIndexNabla tr trΔ) cur.capacitySegment).length :=
      List.length_pos_of_mem hh
    exact .anchor (List.length_eq_zero_iff.mp (by omega)) (singleton _ _ (by omega) hh)
  | @step cur si so rem hp hn _ ih =>
    have hb := hfork cur.capacitySegment
    exact .step (singleton _ _ (by omega) hp) hn ih

/-- On a good trace, the forward-first scan finds every anchored chain shorter than the depth
bound, with its statement and both state lists. -/
theorem scan_complete_of_anchoredChain_of_not_E (h : ¬ E tr)
    (hsub : trΔ.IsSubsetOfQueryLog tr) {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {state : CanonicalSpongeState U}
    (hc : AnchoredChain (forwardIndexNabla tr trΔ) stmt rem state)
    {depthBound : ℕ} (hd : rem.length < depthBound) :
    ∃ seq : BacktrackSequence tr state,
      linearScanBackwards tr (forwardIndexNabla tr trΔ) hsub.forwardIndex
        depthBound state state [state.capacitySegment] (emptyPartialSequence tr state) = .done seq ∧
      seq.stmt = stmt ∧ seq.inputState = HonestScanPrefix.inputStates rem state ∧
      seq.outputState = HonestScanPrefix.outputStates rem := by
  have hs := honestScanPrefix_of_anchoredChain_of_not_E tr trΔ h hsub hc
  exact linearScanBackwards_top_of_honestScanPrefix hsub.forwardIndex hs hd
    (honestScanPrefixFwd_fresh_of_not_E tr trΔ h hs)
    (honestScanPrefixFwd_capacities_nodup_of_not_E tr trΔ h hs)

/-- On a good trace, the forward-first scan finishes with `seq` iff `seq` is an anchored chain
shorter than the depth bound. -/
theorem scan_done_iff_anchoredChain_of_not_E (h : ¬ E tr)
    (hsub : trΔ.IsSubsetOfQueryLog tr) {state : CanonicalSpongeState U}
    {depthBound : ℕ} (seq : BacktrackSequence tr state) :
    linearScanBackwards tr (forwardIndexNabla tr trΔ) hsub.forwardIndex
        depthBound state state [state.capacitySegment] (emptyPartialSequence tr state) = .done seq ↔
      ∃ rem, AnchoredChain (forwardIndexNabla tr trΔ) seq.stmt rem state ∧
        rem.length < depthBound ∧ seq.inputState = HonestScanPrefix.inputStates rem state ∧
        seq.outputState = HonestScanPrefix.outputStates rem := by
  constructor
  · intro hs
    obtain ⟨rem, hc, hlen, _, _, hi, ho⟩ :=
      linearScanBackwards_top_honestScanPrefix_of_done hsub.forwardIndex hs
    exact ⟨rem, hc.anchoredChain, hlen, hi, ho⟩
  · rintro ⟨rem, hc, hd, _, _⟩
    obtain ⟨found, hs, _, _, _⟩ :=
      scan_complete_of_anchoredChain_of_not_E tr trΔ h hsub hc hd
    have heq : found = seq := backtrackSequence_eq_of_not_E tr state h found seq
    simpa only [heq] using hs

end Acyclic

/-! ## A rank criterion for the executable scan -/
section ScanCriterion

variable [DecidableEq StmtIn] {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

omit [SpongeSize U] [DecidableEq U] [LawfulTraceNablaImpl T_H T_P StmtIn U] in
private lemma two_le_length_of_classifyLookup_eq_conflict {α : Type _} {xs : List α}
    (h : classifyLookup xs = .conflict) : 2 ≤ xs.length := by
  match xs with
  | [] => unfold classifyLookup at h; contradiction
  | [_] => unfold classifyLookup at h; contradiction
  | _ :: _ :: _ => simp

variable {trace : QueryLog (duplexSpongeOracle StmtIn U)}
  {trΔ : TraceNabla T_H T_P StmtIn U}

/-- **Generic no-fork criterion for `linearScanBackwards`.** Subsingleton lookups (`hPred`,
`hHash`), loop-free steps (`hLoop`) and a rank that strictly decreases at every step (`hRank`)
exclude all four `.forkErr` producers. -/
theorem linearScanBackwards_ne_forkErr_of_rank
    (h_trΔ : trΔ.IsSubsetOfQueryLog trace) (rank : Vector U (SpongeSize.C U) → ℕ)
    (hHash : ∀ c, (hashAnchorStmts trΔ c).length ≤ 1)
    (hPred : ∀ c, (predecessorEntries trΔ c).length ≤ 1)
    (hLoop : ∀ c pair, predecessorEntries trΔ c = [pair] →
      pair.1.capacitySegment ≠ pair.2.capacitySegment)
    (hRank : ∀ c pair, predecessorEntries trΔ c = [pair] →
      rank pair.1.capacitySegment < rank c) :
    ∀ (fuel : ℕ) (cur target : CanonicalSpongeState U) (vCap : List (Vector U (SpongeSize.C U)))
      (acc : PartialBacktrackSequence trace cur target),
      (∀ c ∈ vCap, rank cur.capacitySegment ≤ rank c) →
      linearScanBackwards trace trΔ h_trΔ fuel cur target vCap acc ≠ .forkErr := by
  intro fuel
  induction fuel with
  | zero =>
      intro cur target vCap acc _
      simp only [linearScanBackwards]
      simp
  | succ f ih =>
      intro cur target vCap acc hvis
      simp only [linearScanBackwards]
      split <;> rename_i heqP
      · -- no predecessor: classify the hash anchor
        split <;> rename_i heqH
        · simp
        · simp
        · exfalso
          have h2 := two_le_length_of_classifyLookup_eq_conflict heqH
          rw [hashAnchorCandidates_eq_hashAnchorStmts] at h2
          exact absurd (hHash cur.capacitySegment) (by omega)
      · -- unique predecessor
        rename_i pred
        obtain ⟨s_in, s_out⟩ := pred
        have hsing : predecessorEntries trΔ cur.capacitySegment = [(s_in, s_out)] := by
          rw [← predecessorCandidates_eq_predecessorEntries]
          exact Backtrack.eq_singleton_of_classifyLookup_unique heqP
        have hlt : rank s_in.capacitySegment < rank cur.capacitySegment :=
          hRank cur.capacitySegment (s_in, s_out) hsing
        rw [dite_eq_right (hLoop cur.capacitySegment (s_in, s_out) hsing)]
        have hfresh : s_in.capacitySegment ∉ vCap := by
          intro hmem
          exact absurd (hvis _ hmem) (by omega)
        rw [ite_eq_right hfresh]
        refine ih s_in target (s_in.capacitySegment :: vCap) _ ?_
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_rfl
        · exact le_of_lt (lt_of_lt_of_le hlt (hvis c hc))
      · -- predecessor conflict
        exfalso
        have h2 := two_le_length_of_classifyLookup_eq_conflict heqP
        rw [predecessorCandidates_eq_predecessorEntries] at h2
        exact absurd (hPred cur.capacitySegment) (by omega)

/-- **Fuel is irrelevant above the rank.**  Once the depth bound exceeds the rank of the start
capacity, the scan reaches its natural end (anchor, dead end, or fork) before running out of
fuel, so the result no longer depends on the bound. -/
theorem linearScanBackwards_fuel_irrelevant_of_rank
    (h_trΔ : trΔ.IsSubsetOfQueryLog trace) (rank : Vector U (SpongeSize.C U) → ℕ)
    (hRank : ∀ c pair, predecessorEntries trΔ c = [pair] →
      rank pair.1.capacitySegment < rank c) :
    ∀ (fuel fuel' : ℕ) (cur target : CanonicalSpongeState U)
      (vCap : List (Vector U (SpongeSize.C U)))
      (acc : PartialBacktrackSequence trace cur target),
      rank cur.capacitySegment < fuel → rank cur.capacitySegment < fuel' →
      linearScanBackwards trace trΔ h_trΔ fuel cur target vCap acc
        = linearScanBackwards trace trΔ h_trΔ fuel' cur target vCap acc := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ _ _ hf _ => absurd hf (Nat.not_lt_zero _)
  | succ f ih =>
      intro fuel' cur target vCap acc hf hf'
      obtain ⟨f', rfl⟩ : ∃ x, fuel' = x + 1 := ⟨fuel' - 1, by omega⟩
      simp only [linearScanBackwards]
      split <;> rename_i heqP
      · rfl
      · rename_i pred
        obtain ⟨s_in, s_out⟩ := pred
        have hsing : predecessorEntries trΔ cur.capacitySegment = [(s_in, s_out)] := by
          rw [← predecessorCandidates_eq_predecessorEntries]
          exact Backtrack.eq_singleton_of_classifyLookup_unique heqP
        have hlt : rank s_in.capacitySegment < rank cur.capacitySegment :=
          hRank cur.capacitySegment (s_in, s_out) hsing
        by_cases h1 : s_in.capacitySegment = s_out.capacitySegment
        · simp only [dite_eq_left h1]
        · simp only [dite_eq_right h1]
          by_cases h2 : s_in.capacitySegment ∈ vCap
          · simp only [ite_eq_left h2]
          · simp only [ite_eq_right h2]
            exact ih f' s_in target _ _ (by omega) (by omega)
      · rfl

end ScanCriterion

/-! ## The criterion at the top level, and its `¬E` instance -/
section TopLevel

variable [DecidableEq StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {trace : QueryLog (duplexSpongeOracle StmtIn U)}
  {trΔ : TraceNabla T_H T_P StmtIn U}

/-- Top-level form of `linearScanBackwards_ne_forkErr_of_rank`: `BackTrack` never returns
paper-`err` when its two lookups are subsingletons, its steps are loop-free, and a rank strictly
decreases along them. -/
theorem backTrack_ne_err_of_rank
    (h_trΔ : trΔ.IsSubsetOfQueryLog trace) (rank : Vector U (SpongeSize.C U) → ℕ)
    (hHash : ∀ c, (hashAnchorStmts trΔ c).length ≤ 1)
    (hPred : ∀ c, (predecessorEntries trΔ c).length ≤ 1)
    (hLoop : ∀ c pair, predecessorEntries trΔ c = [pair] →
      pair.1.capacitySegment ≠ pair.2.capacitySegment)
    (hRank : ∀ c pair, predecessorEntries trΔ c = [pair] →
      rank pair.1.capacitySegment < rank c)
    (state : CanonicalSpongeState U) (depthBound : ℕ) :
    backTrack (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ state depthBound ≠ .err := by
  have hscan := linearScanBackwards_ne_forkErr_of_rank h_trΔ rank hHash hPred hLoop hRank
    depthBound state state [state.capacitySegment] (emptyPartialSequence trace state)
    (by intro c hc; rw [List.mem_singleton.mp hc])
  unfold backTrack linearBackTrack
  rcases hs : linearScanBackwards trace trΔ h_trΔ depthBound state state
      [state.capacitySegment] (emptyPartialSequence trace state) with _ | _ | seq
  · exact absurd hs hscan
  · simp
  · split
    · rename_i heq; exact absurd heq (by simp)
    · simp
    · split
      · simp
      · split <;> simp

/-- Top-level form of `linearScanBackwards_fuel_irrelevant_of_rank`. -/
theorem backTrack_depthBound_irrelevant_of_rank
    (h_trΔ : trΔ.IsSubsetOfQueryLog trace) (rank : Vector U (SpongeSize.C U) → ℕ)
    (hRank : ∀ c pair, predecessorEntries trΔ c = [pair] →
      rank pair.1.capacitySegment < rank c)
    (state : CanonicalSpongeState U) {d d' : ℕ}
    (hd : rank state.capacitySegment < d) (hd' : rank state.capacitySegment < d') :
    backTrack (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ state d
      = backTrack (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ state d' := by
  unfold backTrack linearBackTrack
  rw [linearScanBackwards_fuel_irrelevant_of_rank h_trΔ rank hRank d d' state state
    [state.capacitySegment] (emptyPartialSequence trace state) hd hd']

/-- `backTrackFwd` is `backTrack` over the forward-first sub-index. -/
lemma backTrackFwd_eq_backTrack_forwardIndexNabla
    (h_trΔ : trΔ.IsSubsetOfQueryLog trace) (state : CanonicalSpongeState U) (depthBound : ℕ) :
    backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ state depthBound
      = backTrack (δ := δ) (pSpec := pSpec) trace (forwardIndexNabla trace trΔ)
          h_trΔ.forwardIndex state depthBound := rfl

/-- **Core of [CO25, Claim 5.19].** Under `¬E`, the forward-first `BackTrack` never returns
paper-`err`, for every depth bound: forks by `scan_fork_exclusion_of_not_E`, self-loops by
`no_self_loop_fwdFirst_of_not_E`, revisits by the strictly decreasing `capRank`. -/
private theorem backTrackFwd_ne_err_of_local_checks (h : ¬ E trace)
    (h_trΔ : trΔ.IsSubsetOfQueryLog trace) (state : CanonicalSpongeState U) (depthBound : ℕ) :
    backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ state depthBound ≠ .err := by
  have hfork := scan_fork_exclusion_of_not_E trace trΔ h h_trΔ
  rw [backTrackFwd_eq_backTrack_forwardIndexNabla]
  refine backTrack_ne_err_of_rank _ (capRank trace) (fun c => ?_) (fun c => ?_)
    (fun c pair hp => ?_) (fun c pair hp => ?_) state depthBound
  · have := hfork c
    omega
  · have := hfork c
    omega
  · exact no_self_loop_mem_predecessorEntries_forwardIndex_of_not_E trace trΔ h
      (by rw [hp]; exact List.mem_cons_self ..)
  · exact capRank_lt_of_mem_predecessorEntries_forwardIndex trace trΔ h
      (by rw [hp]; exact List.mem_cons_self ..)

/-- Under `¬E`, `backTrackFwd` either returns `noResult`, or reconstructs an anchored chain `seq`
shorter than the depth bound and returns the candidate extracted from `seq`. -/
theorem backTrackFwd_result_of_not_E (h : ¬ E trace)
    (hsub : trΔ.IsSubsetOfQueryLog trace) (state : CanonicalSpongeState U) (depthBound : ℕ) :
    backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ hsub state depthBound = .noResult ∨
      ∃ seq : BacktrackSequence trace state,
        (∃ rem, AnchoredChain (forwardIndexNabla trace trΔ) seq.stmt rem state ∧
          rem.length < depthBound ∧
          seq.inputState = HonestScanPrefix.inputStates rem state ∧
          seq.outputState = HonestScanPrefix.outputStates rem) ∧
        backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ hsub state depthBound =
          (match seq.constructCandidateSalt (δ := δ) with
          | none => .noResult
          | some salt => match seq.extractCandidate (pSpec := pSpec) state trace salt with
            | none => .noResult
            | some out => .some out) := by
  classical
  by_cases hex : ∃ seq : BacktrackSequence trace state,
      ∃ rem, AnchoredChain (forwardIndexNabla trace trΔ) seq.stmt rem state ∧
        rem.length < depthBound ∧ seq.inputState = HonestScanPrefix.inputStates rem state ∧
        seq.outputState = HonestScanPrefix.outputStates rem
  · obtain ⟨seq, hc⟩ := hex
    have hs := (scan_done_iff_anchoredChain_of_not_E trace trΔ h hsub seq).mpr hc
    refine Or.inr ⟨seq, hc, ?_⟩
    rw [backTrackFwd_eq_backTrack_forwardIndexNabla]
    rw [backTrack_eq_of_scan_done (δ := δ) (pSpec := pSpec) hs]
    split
    · simp_all
    · split <;> simp_all
  · have hn := backTrackFwd_ne_err_of_local_checks (δ := δ) (pSpec := pSpec)
      h hsub state depthBound
    rw [backTrackFwd_eq_backTrack_forwardIndexNabla] at hn ⊢
    unfold backTrack linearBackTrack at hn ⊢
    cases hs : linearScanBackwards trace (forwardIndexNabla trace trΔ) hsub.forwardIndex
        depthBound state state [state.capacitySegment] (emptyPartialSequence trace state) with
    | forkErr => exact (hn (by simp only [hs])).elim
    | noResult => exact Or.inl rfl
    | done seq =>
      exact (hex ⟨seq,
        (scan_done_iff_anchoredChain_of_not_E trace trΔ h hsub seq).mp hs⟩).elim

/-- **[CO25, Claim 5.19, adapted to the forward-first scan]** BackTrack does not error on a
good trace. -/
theorem backTrackFwd_ne_err_of_not_E (h : ¬ E trace)
    (hsub : trΔ.IsSubsetOfQueryLog trace) (state : CanonicalSpongeState U) (depthBound : ℕ) :
    backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ hsub state depthBound ≠ .err := by
  rcases backTrackFwd_result_of_not_E (δ := δ) (pSpec := pSpec) h hsub state depthBound with
    hn | ⟨seq, _, hp⟩
  · rw [hn]; simp
  · rw [hp]
    split
    · simp
    · split <;> simp

/-- **The depth bound is irrelevant.** Under `¬E`, any two depth bounds exceeding the trace length
give the same `backTrackFwd` result, since both exceed the `capRank` that bounds the chain. -/
theorem backTrackFwd_depthBound_irrelevant (h : ¬ E trace)
    (h_trΔ : trΔ.IsSubsetOfQueryLog trace) (state : CanonicalSpongeState U) {d d' : ℕ}
    (hd : trace.length < d) (hd' : trace.length < d') :
    backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ state d
      = backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ state d' := by
  rw [backTrackFwd_eq_backTrack_forwardIndexNabla, backTrackFwd_eq_backTrack_forwardIndexNabla]
  refine backTrack_depthBound_irrelevant_of_rank _ (capRank trace) (fun c pair hp => ?_) state
    (lt_of_le_of_lt (capRank_le_length trace _) hd)
    (lt_of_le_of_lt (capRank_le_length trace _) hd')
  exact capRank_lt_of_mem_predecessorEntries_forwardIndex trace trΔ h
    (by rw [hp]; exact List.mem_cons_self ..)

/-- Under `¬E` and the trace-index invariant `IsNormalizedSubindex`, `backTrackFwd` at depth bound
`|trace| + 1` never returns `err`. -/
theorem backTrackFwd_ne_err_of_not_E_of_isNormalizedSubindex (h : ¬ E trace)
    (h_trΔ : trΔ.IsNormalizedSubindex trace) (state : CanonicalSpongeState U) :
    backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ.isSubset state (trace.length + 1)
      ≠ .err :=
  backTrackFwd_ne_err_of_not_E h h_trΔ.isSubset state _

end TopLevel

end DuplexSpongeFS.Hyb0Hyb1

/-!
## A successful `BackTrack` hands back its own chain certificate

A finished backwards scan is an honest chain, whose length is the reported round's exact fit.
-/

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.Hyb0Hyb1 DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS
open DuplexSpongeFS.DSTraceStorage

section ScanCertificate

variable {StmtIn : Type} [DecidableEq StmtIn] {U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq U] {n : ℕ} {pSpec : ProtocolSpec n} [HasProverMessageSize pSpec]
  [HasVerifierMessageSize pSpec]
  {δ : ℕ} {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {trace : QueryLog (duplexSpongeOracle StmtIn U)}
  {trΔ : TraceNabla T_H T_P StmtIn U}

/-- **A `BackTrack` success carries an honest chain at its own start state.** -/
theorem honestScanPrefix_of_backTrack_some (h_trΔ : trΔ.IsSubsetOfQueryLog trace)
    {state : CanonicalSpongeState U} {d : ℕ}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (h : backTrack (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ state d = .some out) :
    ∃ (stmt : StmtIn) (rem : List (CanonicalSpongeState U × CanonicalSpongeState U)),
      HonestScanPrefix trΔ stmt rem state := by
  obtain ⟨rem, _, _, hchain, -⟩ := backTrack_some_certificate h
  exact ⟨out.stmt, rem, hchain⟩

/-- The forward-first instance of `honestScanPrefix_of_backTrack_some`. -/
theorem honestScanPrefixFwd_of_backTrackFwd_some (h_trΔ : trΔ.IsSubsetOfQueryLog trace)
    {state : CanonicalSpongeState U} {d : ℕ}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (h : backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ state d = .some out) :
    ∃ (stmt : StmtIn) (rem : List (CanonicalSpongeState U × CanonicalSpongeState U)),
      HonestScanPrefix (forwardIndexNabla trace trΔ) stmt rem state := by
  rw [backTrackFwd_eq_backTrack_forwardIndexNabla] at h
  exact honestScanPrefix_of_backTrack_some _ h

/-- Under `¬E`, a `backTrackFwd` success from `state` with depth bound above `|trace|`
reconstructs an honest chain of exactly `exactFitBlocks out.roundIdx` input states. -/
theorem exactFitBlocks_of_backTrackFwd_some (hE : ¬ E trace)
    (h_trΔ : trΔ.IsSubsetOfQueryLog trace) {state : CanonicalSpongeState U} {d : ℕ}
    (hd : trace.length < d)
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (h : backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ state d = .some out) :
    ∃ (stmt : StmtIn) (rem : List (CanonicalSpongeState U × CanonicalSpongeState U)),
      HonestScanPrefix (forwardIndexNabla trace trΔ) stmt rem state ∧
        rem.length + 1 = exactFitBlocks (U := U) (δ := δ) out.roundIdx := by
  obtain ⟨stmt, rem, hc⟩ := honestScanPrefixFwd_of_backTrackFwd_some h_trΔ h
  rw [backTrackFwd_eq_backTrack_forwardIndexNabla] at h
  obtain ⟨-, -, hfit⟩ := backTrack_some_spec_of_honestScanPrefix h_trΔ.forwardIndex hc
    (lt_of_le_of_lt (honestScanPrefixFwd_length_le_of_not_E trace trΔ hE hc) hd)
    (honestScanPrefixFwd_fresh_of_not_E trace trΔ hE hc)
    (honestScanPrefixFwd_capacities_nodup_of_not_E trace trΔ hE hc) h
  exact ⟨stmt, rem, hc, hfit.symm⟩

end ScanCertificate

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
