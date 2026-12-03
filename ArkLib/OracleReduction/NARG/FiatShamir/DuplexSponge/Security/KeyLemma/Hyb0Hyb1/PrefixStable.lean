/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.PrefixEvents
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.ForkTime
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ScanMonotone

/-!
# Prefix stability of `BackTrack` under `¬E`

Under `¬E`, `BackTrack` at a permutation query returns the same result on the trace
prefix seen by the oracle wrapper as `StdTrace` computes on the whole trace ([CO25, §5.7]).
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.Hyb0Hyb1

open BadEventDS DSTraceStorage Backtrack

variable {StmtIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]

/-! ## Transport of the linear scan across traces and tables -/
section ScanTransport

variable [DecidableEq StmtIn] {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- Two scan results, possibly computed over *different* raw traces, reconstruct the same
chain data. -/
def ScanAgree {tr₁ tr₂ : QueryLog (duplexSpongeOracle StmtIn U)}
    {target : CanonicalSpongeState U} :
    LinearScanResult tr₁ target → LinearScanResult tr₂ target → Prop
  | .forkErr, .forkErr => True
  | .noResult, .noResult => True
  | .done s₁, .done s₂ =>
      s₁.stmt = s₂.stmt ∧ s₁.inputState = s₂.inputState ∧ s₁.outputState = s₂.outputState
  | _, _ => False

/-! ### Step equations for `linearScanBackwards`

One equation per branch of the scan. -/

variable {trace : QueryLog (duplexSpongeOracle StmtIn U)}
  {trΔ : TraceNabla T_H T_P StmtIn U} {h_trΔ : trΔ.IsSubsetOfQueryLog trace}

/-- Out of fuel: the scan stops with `noResult`. -/
lemma linearScanBackwards_zero (cur target : CanonicalSpongeState U)
    (vCap : List (Vector U (SpongeSize.C U))) (acc : PartialBacktrackSequence trace cur target) :
    linearScanBackwards trace trΔ h_trΔ 0 cur target vCap acc = .noResult := rfl

/-- A predecessor fork aborts the scan. -/
lemma linearScanBackwards_predConflict {f : ℕ} {cur target : CanonicalSpongeState U}
    {vCap : List (Vector U (SpongeSize.C U))} {acc : PartialBacktrackSequence trace cur target}
    (hp : classifyLookup (predecessorEntries trΔ cur.capacitySegment) = .conflict) :
    linearScanBackwards trace trΔ h_trΔ (f + 1) cur target vCap acc = .forkErr := by
  rw [← Backtrack.predecessorCandidates_eq_predecessorEntries] at hp
  simp only [linearScanBackwards]
  split <;> rename_i heq <;> rw [hp] at heq <;> cases heq

/-- No predecessor and no hash anchor: the chain is a dead end. -/
lemma linearScanBackwards_deadEnd {f : ℕ} {cur target : CanonicalSpongeState U}
    {vCap : List (Vector U (SpongeSize.C U))} {acc : PartialBacktrackSequence trace cur target}
    (hp : classifyLookup (predecessorEntries trΔ cur.capacitySegment) = .noMatch)
    (hh : classifyLookup (hashAnchorStmts trΔ cur.capacitySegment) = .noMatch) :
    linearScanBackwards trace trΔ h_trΔ (f + 1) cur target vCap acc = .noResult := by
  rw [← Backtrack.predecessorCandidates_eq_predecessorEntries] at hp
  rw [← Backtrack.hashAnchorCandidates_eq_hashAnchorStmts] at hh
  simp only [linearScanBackwards]
  split <;> rename_i heq <;> rw [hp] at heq <;> cases heq
  split <;> rename_i heq <;> rw [hh] at heq <;> cases heq

/-- No predecessor but an ambiguous hash anchor: `E_fork,h,p`. -/
lemma linearScanBackwards_hashConflict {f : ℕ} {cur target : CanonicalSpongeState U}
    {vCap : List (Vector U (SpongeSize.C U))} {acc : PartialBacktrackSequence trace cur target}
    (hp : classifyLookup (predecessorEntries trΔ cur.capacitySegment) = .noMatch)
    (hh : classifyLookup (hashAnchorStmts trΔ cur.capacitySegment) = .conflict) :
    linearScanBackwards trace trΔ h_trΔ (f + 1) cur target vCap acc = .forkErr := by
  rw [← Backtrack.predecessorCandidates_eq_predecessorEntries] at hp
  rw [← Backtrack.hashAnchorCandidates_eq_hashAnchorStmts] at hh
  simp only [linearScanBackwards]
  split <;> rename_i heq <;> rw [hp] at heq <;> cases heq
  split <;> rename_i heq <;> rw [hh] at heq <;> cases heq

/-- No predecessor and a unique hash anchor: the chain closes, and the reconstructed sequence
carries exactly the accumulator's data. -/
lemma linearScanBackwards_anchor {f : ℕ} {cur target : CanonicalSpongeState U}
    {vCap : List (Vector U (SpongeSize.C U))} {acc : PartialBacktrackSequence trace cur target}
    {stmt : StmtIn}
    (hp : classifyLookup (predecessorEntries trΔ cur.capacitySegment) = .noMatch)
    (hh : classifyLookup (hashAnchorStmts trΔ cur.capacitySegment) = .unique stmt) :
    ∃ seq : BacktrackSequence trace target,
      linearScanBackwards trace trΔ h_trΔ (f + 1) cur target vCap acc = .done seq ∧
      seq.stmt = stmt ∧ seq.inputState = acc.inputState ∧ seq.outputState = acc.outputState := by
  rw [← Backtrack.predecessorCandidates_eq_predecessorEntries] at hp
  rw [← Backtrack.hashAnchorCandidates_eq_hashAnchorStmts] at hh
  simp only [linearScanBackwards]
  split <;> rename_i heq <;> rw [hp] at heq <;> cases heq
  split <;> rename_i heq <;> rw [hh] at heq <;> cases heq
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- A unique predecessor that is a self-loop aborts the scan. -/
lemma linearScanBackwards_selfLoop {f : ℕ} {cur target s_in s_out : CanonicalSpongeState U}
    {vCap : List (Vector U (SpongeSize.C U))} {acc : PartialBacktrackSequence trace cur target}
    (hp : classifyLookup (predecessorEntries trΔ cur.capacitySegment) = .unique (s_in, s_out))
    (hloop : s_in.capacitySegment = s_out.capacitySegment) :
    linearScanBackwards trace trΔ h_trΔ (f + 1) cur target vCap acc = .forkErr := by
  rw [← Backtrack.predecessorCandidates_eq_predecessorEntries] at hp
  simp only [linearScanBackwards]
  split <;> rename_i heq <;> rw [hp] at heq <;> cases heq
  simp only [dite_eq_left hloop]

/-- A unique predecessor whose input capacity was already visited aborts the scan. -/
lemma linearScanBackwards_revisit {f : ℕ} {cur target s_in s_out : CanonicalSpongeState U}
    {vCap : List (Vector U (SpongeSize.C U))} {acc : PartialBacktrackSequence trace cur target}
    (hp : classifyLookup (predecessorEntries trΔ cur.capacitySegment) = .unique (s_in, s_out))
    (hloop : s_in.capacitySegment ≠ s_out.capacitySegment)
    (hvis : s_in.capacitySegment ∈ vCap) :
    linearScanBackwards trace trΔ h_trΔ (f + 1) cur target vCap acc = .forkErr := by
  rw [← Backtrack.predecessorCandidates_eq_predecessorEntries] at hp
  simp only [linearScanBackwards]
  split <;> rename_i heq <;> rw [hp] at heq <;> cases heq
  simp only [dite_eq_right hloop, ite_eq_left hvis]

/-- A unique, loop-free, unvisited predecessor: the scan prepends the step and recurses. -/
lemma linearScanBackwards_step {f : ℕ} {cur target s_in s_out : CanonicalSpongeState U}
    {vCap : List (Vector U (SpongeSize.C U))} {acc : PartialBacktrackSequence trace cur target}
    (hp : classifyLookup (predecessorEntries trΔ cur.capacitySegment) = .unique (s_in, s_out))
    (hloop : s_in.capacitySegment ≠ s_out.capacitySegment)
    (hvis : s_in.capacitySegment ∉ vCap) :
    ∃ acc' : PartialBacktrackSequence trace s_in target,
      acc'.inputState = s_in :: acc.inputState ∧
      acc'.outputState = s_out :: acc.outputState ∧
      linearScanBackwards trace trΔ h_trΔ (f + 1) cur target vCap acc =
        linearScanBackwards trace trΔ h_trΔ f s_in target (s_in.capacitySegment :: vCap) acc' := by
  rw [← Backtrack.predecessorCandidates_eq_predecessorEntries] at hp
  simp only [linearScanBackwards]
  split <;> rename_i heq <;> rw [hp] at heq <;> cases heq
  simp only [dite_eq_right hloop, ite_eq_right hvis]
  exact ⟨_, rfl, rfl, rfl⟩

/-- **The scan is a function of the table, not of the trace.** Two runs over different traces and
tables agree when both lookups agree on a set `P` of capacities that contains the start capacity
and is closed under the scan step. -/
theorem linearScanBackwards_agree
    {tr₁ tr₂ : QueryLog (duplexSpongeOracle StmtIn U)}
    {trΔ₁ trΔ₂ : TraceNabla T_H T_P StmtIn U}
    (h₁ : trΔ₁.IsSubsetOfQueryLog tr₁) (h₂ : trΔ₂.IsSubsetOfQueryLog tr₂)
    (P : Vector U (SpongeSize.C U) → Prop)
    (hPred : ∀ c, P c → predecessorEntries trΔ₁ c = predecessorEntries trΔ₂ c)
    (hHash : ∀ c, P c → hashAnchorStmts trΔ₁ c = hashAnchorStmts trΔ₂ c)
    (hClosed : ∀ c, P c → ∀ pair ∈ predecessorEntries trΔ₁ c, P pair.1.capacitySegment) :
    ∀ (fuel : ℕ) (cur target : CanonicalSpongeState U) (vCap : List (Vector U (SpongeSize.C U)))
      (acc₁ : PartialBacktrackSequence tr₁ cur target)
      (acc₂ : PartialBacktrackSequence tr₂ cur target),
      P cur.capacitySegment →
      acc₁.inputState = acc₂.inputState → acc₁.outputState = acc₂.outputState →
      ScanAgree (linearScanBackwards tr₁ trΔ₁ h₁ fuel cur target vCap acc₁)
        (linearScanBackwards tr₂ trΔ₂ h₂ fuel cur target vCap acc₂) := by
  intro fuel
  induction fuel with
  | zero =>
      intro cur target vCap acc₁ acc₂ _ _ _
      rw [linearScanBackwards_zero, linearScanBackwards_zero]
      trivial
  | succ f ih =>
      intro cur target vCap acc₁ acc₂ hP hin hout
      have hpe : predecessorEntries trΔ₁ cur.capacitySegment
          = predecessorEntries trΔ₂ cur.capacitySegment := hPred _ hP
      have hhe : hashAnchorStmts trΔ₁ cur.capacitySegment
          = hashAnchorStmts trΔ₂ cur.capacitySegment := hHash _ hP
      rcases hcp : classifyLookup (predecessorEntries trΔ₁ cur.capacitySegment) with
        _ | pred | _
      · rcases hch : classifyLookup (hashAnchorStmts trΔ₁ cur.capacitySegment) with _ | stmt | _
        · rw [linearScanBackwards_deadEnd hcp hch,
            linearScanBackwards_deadEnd (hpe ▸ hcp) (hhe ▸ hch)]
          trivial
        · obtain ⟨seq₁, hs₁, hst₁, hi₁, ho₁⟩ :=
            linearScanBackwards_anchor (f := f) (vCap := vCap) (acc := acc₁) hcp hch
          obtain ⟨seq₂, hs₂, hst₂, hi₂, ho₂⟩ :=
            linearScanBackwards_anchor (f := f) (vCap := vCap) (acc := acc₂)
              (hpe ▸ hcp) (hhe ▸ hch)
          rw [hs₁, hs₂]
          exact ⟨hst₁.trans hst₂.symm, by rw [hi₁, hi₂, hin], by rw [ho₁, ho₂, hout]⟩
        · rw [linearScanBackwards_hashConflict hcp hch,
            linearScanBackwards_hashConflict (hpe ▸ hcp) (hhe ▸ hch)]
          trivial
      · obtain ⟨s_in, s_out⟩ := pred
        by_cases hloop : s_in.capacitySegment = s_out.capacitySegment
        · rw [linearScanBackwards_selfLoop hcp hloop,
            linearScanBackwards_selfLoop (hpe ▸ hcp) hloop]
          trivial
        · by_cases hvis : s_in.capacitySegment ∈ vCap
          · rw [linearScanBackwards_revisit hcp hloop hvis,
              linearScanBackwards_revisit (hpe ▸ hcp) hloop hvis]
            trivial
          · obtain ⟨acc₁', hi₁, ho₁, he₁⟩ :=
              linearScanBackwards_step (h_trΔ := h₁) (vCap := vCap) (acc := acc₁)
                hcp hloop hvis
            obtain ⟨acc₂', hi₂, ho₂, he₂⟩ :=
              linearScanBackwards_step (h_trΔ := h₂) (vCap := vCap) (acc := acc₂)
                (hpe ▸ hcp) hloop hvis
            rw [he₁, he₂]
            refine ih s_in target _ acc₁' acc₂'
              (hClosed _ hP (s_in, s_out) ?_) (by rw [hi₁, hi₂, hin]) (by rw [ho₁, ho₂, hout])
            rw [Backtrack.eq_singleton_of_classifyLookup_unique hcp]
            simp
      · rw [linearScanBackwards_predConflict hcp,
          linearScanBackwards_predConflict (hpe ▸ hcp)]
        trivial

/-! ### From scan agreement to `BackTrack` agreement

Steps 3 and 4 of `BackTrack` read the reconstructed sequence only through its data fields. -/

/-- **The transport at the top level.**  Two `BackTrack` runs whose scans reconstruct the same
chain return the same result, whatever traces, tables and depth bounds they used. -/
theorem backTrack_eq_of_scanAgree {n : ℕ} {pSpec : ProtocolSpec n}
    [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : ℕ}
    {tr₁ tr₂ : QueryLog (duplexSpongeOracle StmtIn U)}
    {trΔ₁ trΔ₂ : TraceNabla T_H T_P StmtIn U}
    {h₁ : trΔ₁.IsSubsetOfQueryLog tr₁} {h₂ : trΔ₂.IsSubsetOfQueryLog tr₂}
    {state : CanonicalSpongeState U} {d₁ d₂ : ℕ}
    (hagree : ScanAgree
      (linearScanBackwards tr₁ trΔ₁ h₁ d₁ state state [state.capacitySegment]
        (emptyPartialSequence tr₁ state))
      (linearScanBackwards tr₂ trΔ₂ h₂ d₂ state state [state.capacitySegment]
        (emptyPartialSequence tr₂ state))) :
    backTrack (δ := δ) (pSpec := pSpec) tr₁ trΔ₁ h₁ state d₁
      = backTrack (δ := δ) (pSpec := pSpec) tr₂ trΔ₂ h₂ state d₂ := by
  unfold backTrack linearBackTrack
  cases hs₁ : linearScanBackwards tr₁ trΔ₁ h₁ d₁ state state [state.capacitySegment]
      (emptyPartialSequence tr₁ state) <;>
    cases hs₂ : linearScanBackwards tr₂ trΔ₂ h₂ d₂ state state [state.capacitySegment]
      (emptyPartialSequence tr₂ state) <;>
    simp only [hs₁, hs₂, ScanAgree] at hagree ⊢
  rename_i seq₁ seq₂
  obtain ⟨hst, hin, hout⟩ := hagree
  obtain ⟨st₁, in₁, out₁, hl₁, hlast₁, hh₁, hpi₁, hco₁, hci₁⟩ := seq₁
  obtain ⟨st₂, in₂, out₂, hl₂, hlast₂, hh₂, hpi₂, hco₂, hci₂⟩ := seq₂
  simp only at hst hin hout
  subst hst; subst hin; subst hout
  rfl

end ScanTransport

/-! ## Base-trace prefix algebra

Deduplication ([CO25, Definitions 5.5-5.6]) only appends, so the base trace of a prefix is a
prefix of the base trace. -/
section BaseTracePrefix

omit [DecidableEq U] [SpongeUnit U] in
@[simp] lemma mirrorEntry_mirrorEntry (e : Sigma (duplexSpongeOracle StmtIn U)) :
    mirrorEntry (mirrorEntry e) = e := by
  obtain ⟨q, r⟩ := e
  match q with
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr _) => rfl

omit [DecidableEq U] [SpongeUnit U] in
/-- The deduplication fold only appends to its accumulator. -/
private lemma getBaseTraceAux_eq_append
    (rem acc : QueryLog (duplexSpongeOracle StmtIn U)) :
    ∃ extra, getBaseTraceAux rem acc = acc ++ extra := by
  obtain ⟨extra, hextra⟩ := getBaseTraceAux_prefix rem acc
  exact ⟨extra, hextra.symm⟩

omit [DecidableEq U] [SpongeUnit U] in
/-- The base trace of `pre ++ post` is the base trace of `pre` continued through `post`. -/
lemma getBaseTrace_append_eq (pre post : QueryLog (duplexSpongeOracle StmtIn U)) :
    getBaseTrace (pre ++ post) = getBaseTraceAux post (getBaseTrace pre) := by
  rw [getBaseTrace, getBaseTrace, getBaseTraceAux_append]

omit [DecidableEq U] [SpongeUnit U] in
/-- **The base trace of a prefix is a prefix of the base trace.** -/
lemma getBaseTrace_prefix (pre post : QueryLog (duplexSpongeOracle StmtIn U)) :
    ∃ extra, getBaseTrace (pre ++ post) = getBaseTrace pre ++ extra := by
  rw [getBaseTrace_append_eq]
  exact getBaseTraceAux_eq_append _ _

omit [DecidableEq U] [SpongeUnit U] in
/-- Positions below `|tr̄(pre)|` read the same entry in both base traces. -/
lemma getElem_getBaseTrace_append
    (pre post : QueryLog (duplexSpongeOracle StmtIn U)) {i : ℕ}
    (hi : i < (getBaseTrace pre).length) :
    ∃ hi' : i < (getBaseTrace (pre ++ post)).length,
      (getBaseTrace (pre ++ post))[i]'hi' = (getBaseTrace pre)[i]'hi := by
  obtain ⟨extra, hextra⟩ := getBaseTrace_prefix pre post
  have hi' : i < (getBaseTrace (pre ++ post)).length := by
    rw [hextra, List.length_append]; omega
  refine ⟨hi', ?_⟩
  have : (getBaseTrace (pre ++ post))[i]'hi'
      = (getBaseTrace pre ++ extra)[i]'(by rw [← hextra]; exact hi') := by
    simp only [hextra]
  rw [this, List.getElem_append_left hi]

omit [DecidableEq U] [SpongeUnit U] in
/-- Base-trace membership witnesses a first raw occurrence: neither the entry nor its mirror occurs
in the raw prefix before it. -/
lemma mem_getBaseTrace_fresh {tr : QueryLog (duplexSpongeOracle StmtIn U)}
    {e : Sigma (duplexSpongeOracle StmtIn U)} (he : e ∈ getBaseTrace tr) :
    ∃ p s, tr = p ++ e :: s ∧ e ∉ p ∧ mirrorEntry e ∉ p := by
  classical
  induction tr using List.reverseRecOn with
  | nil => simp [getBaseTrace, getBaseTraceAux] at he
  | append_singleton tr entry ih =>
    by_cases red : isRedundantEntryOfPrefix (getBaseTrace tr) entry
    · rw [getBaseTrace_append_singleton_of_redundant tr entry red] at he
      obtain ⟨pre, post, ht, hn, hm⟩ := ih he
      exact ⟨pre, post ++ [entry], by rw [ht]; simp, hn, hm⟩
    · rw [getBaseTrace_append_singleton_of_not_redundant tr entry red] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨pre, post, ht, hn, hm⟩ := ih he
        exact ⟨pre, post ++ [entry], by rw [ht]; simp, hn, hm⟩
      · have heq : e = entry := List.mem_singleton.mp he
        subst entry
        have fresh : e ∉ tr ∧ mirrorEntry e ∉ tr := by
          constructor
          · intro hm
            exact red ((isRedundantEntryOfPrefix_iff _ _).mpr
              (mem_getBaseTrace_or_mirror_mem hm))
          · intro hm
            have h := mem_getBaseTrace_or_mirror_mem hm
            rw [mirrorEntry_mirrorEntry] at h
            exact red ((isRedundantEntryOfPrefix_iff _ _).mpr h.symm)
        exact ⟨tr, [], rfl, fresh⟩

omit [DecidableEq U] in
/-- **Converse of `mem_getBaseTrace_of_permutationForwardFirst`.**  A permutation entry that the
deduplication kept in the *forward* orientation is forward-first in the raw trace. -/
lemma permutationForwardFirst_of_mem_getBaseTrace
    {tr : QueryLog (duplexSpongeOracle StmtIn U)} {a b : CanonicalSpongeState U}
    (he : (⟨dsPermQuery a, b⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr) :
    PermutationForwardFirst tr a b := by
  obtain ⟨p, s, htr, hne, hnm⟩ := mem_getBaseTrace_fresh he
  refine ⟨p, s, htr, ?_⟩
  intro hmem
  obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp hmem
  obtain ⟨q, r⟩ := x
  match q with
  | .inl _ => exact absurd hxe (by simp [normalizedPermutationPair?])
  | .inr (.inl sIn) =>
      simp only [normalizedPermutationPair?, Option.some.injEq, Prod.mk.injEq] at hxe
      obtain ⟨rfl, rfl⟩ := hxe
      exact hne hx
  | .inr (.inr sOut) =>
      simp only [normalizedPermutationPair?, Option.some.injEq, Prod.mk.injEq] at hxe
      obtain ⟨rfl, rfl⟩ := hxe
      exact hnm (by simpa using hx)

end BaseTracePrefix

/-! ## `capRank` confines the chain to the prefix

Under `¬E`, `capRank tr c ≤ |tr̄(pre)|` means the entry that answers `c` already occurs in `pre`. -/
section CapRankPrefix

variable {pre post : QueryLog (duplexSpongeOracle StmtIn U)}

omit [SpongeUnit U] in
/-- Under `¬E`, a base entry of `pre ++ post` whose answer capacity has rank at most
`|tr̄(pre)|` is already a base entry of `pre`. -/
lemma mem_getBaseTrace_prefix_of_capRank_le (hE : ¬ E (pre ++ post))
    {e : Sigma (duplexSpongeOracle StmtIn U)}
    (he : e ∈ getBaseTrace (pre ++ post))
    (hrank : capRank (pre ++ post) (answerCap e) ≤ (getBaseTrace pre).length) :
    e ∈ getBaseTrace pre := by
  obtain ⟨k, hk, hkc, hrk⟩ := capRank_eq_succ_of_mem (tr := pre ++ post) he rfl
  have hek : (getBaseTrace (pre ++ post))[k]'hk = e :=
    eq_of_answerCap_eq_of_not_E _ hE (List.getElem_mem hk) he hkc
  have hklt : k < (getBaseTrace pre).length := by omega
  obtain ⟨_, hget⟩ := getElem_getBaseTrace_append pre post hklt
  have hE' : e = (getBaseTrace pre)[k]'hklt := hek.symm.trans hget
  exact hE' ▸ List.getElem_mem hklt

omit [SpongeUnit U] in
/-- Hash form: under `¬E`, a hash query whose answer capacity has rank at most `|tr̄(pre)|`
already occurs in `pre`. -/
lemma hash_mem_prefix_of_capRank_le (hE : ¬ E (pre ++ post))
    {stmt : StmtIn} {cap : Vector U (SpongeSize.C U)}
    (hx : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ pre ++ post)
    (hrank : capRank (pre ++ post) cap ≤ (getBaseTrace pre).length) :
    (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ pre :=
  (getBaseTrace_sublist pre).subset
    (mem_getBaseTrace_prefix_of_capRank_le hE (hash_mem_getBaseTrace_of_mem hx) hrank)

/-- Permutation form: under `¬E`, a forward-first pair of `pre ++ post` whose output capacity has
rank at most `|tr̄(pre)|` is already forward-first in `pre`. -/
lemma permutationForwardFirst_prefix_of_capRank_le (hE : ¬ E (pre ++ post))
    {a b : CanonicalSpongeState U} (hff : PermutationForwardFirst (pre ++ post) a b)
    (hrank : capRank (pre ++ post) b.capacitySegment ≤ (getBaseTrace pre).length) :
    PermutationForwardFirst pre a b :=
  permutationForwardFirst_of_mem_getBaseTrace
    (mem_getBaseTrace_prefix_of_capRank_le hE
      (mem_getBaseTrace_of_permutationForwardFirst hff) hrank)

omit [SpongeUnit U] in
/-- **The seed of prefix stability.** Under `¬E`, if the next raw entry after `pre` is the forward
query `p(s) = y`, then `s.capacitySegment` has rank at most `|tr̄(pre)|`: whatever answered it was
recorded inside `pre` (`isDuplicatedPriorCapacity` arm 4). -/
theorem capRank_le_of_forwardQuery_boundary {s y : CanonicalSpongeState U}
    (hE : ¬ E (pre ++ (⟨dsPermQuery s, y⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) :: post)) :
    capRank (pre ++ (⟨dsPermQuery s, y⟩ :
        Sigma (duplexSpongeOracle StmtIn U)) :: post) s.capacitySegment
      ≤ (getBaseTrace pre).length := by
  classical
  by_cases hex : ∃ x ∈ getBaseTrace (pre ++ (⟨dsPermQuery s, y⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) :: post),
      answerCap x = s.capacitySegment
  swap
  · push Not at hex
    rw [capRank_eq_zero hex]
    exact Nat.zero_le _
  obtain ⟨x, hx, hxc⟩ := hex
  obtain ⟨k, hk, hkc, hrk⟩ := capRank_eq_succ_of_mem hx hxc
  rw [hrk]
  suffices hlt : k < (getBaseTrace pre).length by omega
  by_cases hred : isRedundantEntryOfPrefix (getBaseTrace pre)
      (⟨dsPermQuery s, y⟩ : Sigma (duplexSpongeOracle StmtIn U))
  · rcases (isRedundantEntryOfPrefix_iff _ _).mp hred with hmem | hmem
    · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmem
      obtain ⟨hi', hget⟩ := getElem_getBaseTrace_append pre _ hi
      by_contra hle
      push Not at hle
      exact answerCap_ne_fwdInputCap_le_of_not_E _ hE hi' hk (by omega)
        (by rw [hget, hie]) hkc
    · rw [mirrorEntry_permFwd] at hmem
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmem
      obtain ⟨hi', hget⟩ := getElem_getBaseTrace_append pre _ hi
      have hki : k = i := by
        by_contra hne
        exact answerCap_getElem_ne_of_not_E _ hE hk hi' hne
          (by rw [hkc, hget, hie]; rfl)
      omega
  · obtain ⟨extra, hextra⟩ := getBaseTraceAux_eq_append post
      (getBaseTrace pre ++ [(⟨dsPermQuery s, y⟩ :
        Sigma (duplexSpongeOracle StmtIn U))])
    have hB : getBaseTrace (pre ++ (⟨dsPermQuery s, y⟩ :
        Sigma (duplexSpongeOracle StmtIn U)) :: post)
        = (getBaseTrace pre ++ [(⟨dsPermQuery s, y⟩ :
            Sigma (duplexSpongeOracle StmtIn U))]) ++ extra := by
      rw [getBaseTrace_append_eq, getBaseTraceAux, dite_eq_right hred, hextra]
    have hn : (getBaseTrace pre).length < (getBaseTrace (pre ++ (⟨dsPermQuery s, y⟩ :
        Sigma (duplexSpongeOracle StmtIn U)) :: post)).length := by
      rw [hB]; simp
    have hget : (getBaseTrace (pre ++ (⟨dsPermQuery s, y⟩ :
        Sigma (duplexSpongeOracle StmtIn U)) :: post))[(getBaseTrace pre).length]'hn
        = (⟨dsPermQuery s, y⟩ : Sigma (duplexSpongeOracle StmtIn U)) := by
      simp [hB]
    by_contra hle
    push Not at hle
    exact answerCap_ne_fwdInputCap_le_of_not_E _ hE hn hk hle hget hkc

end CapRankPrefix

/-! ## Forward-first complete tables -/
section Cover

variable [DecidableEq StmtIn] {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {tr : QueryLog (duplexSpongeOracle StmtIn U)} {trΔ : TraceNabla T_H T_P StmtIn U}

/-- `trΔ` **covers** `tr` for the forward-first `BackTrack` scan: it records nothing that `tr` does
not contain, and it records every forward-first permutation pair and every hash query of `tr`. -/
structure ForwardFirstCover (tr : QueryLog (duplexSpongeOracle StmtIn U))
    (trΔ : TraceNabla T_H T_P StmtIn U) : Prop where
  /-- Nothing is recorded that the raw trace does not contain. -/
  isSubset : trΔ.IsSubsetOfQueryLog tr
  /-- Every forward-first permutation pair of `tr` is recorded. -/
  perm : ∀ {a b : CanonicalSpongeState U}, PermutationForwardFirst tr a b →
    (a, b) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p
  /-- Every hash occurrence of `tr` is recorded. -/
  hash : ∀ {stmt : StmtIn} {cap : Vector U (SpongeSize.C U)},
    (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ tr →
    (stmt, cap) ∈ TraceTableOps.entries (V := Vector U (SpongeSize.C U)) trΔ.h

/-- A table that mirrors its trace is a cover. -/
lemma ForwardFirstCover.of_mirrorsQueryLog (h : trΔ.MirrorsQueryLog tr) :
    ForwardFirstCover tr trΔ where
  isSubset := isSubsetOfQueryLog_of_mirrorsQueryLog tr trΔ h
  perm hff := (h.2 _ _).mp (Or.inl (mem_of_permutationForwardFirst hff))
  hash hx := (h.1 _ _).mp hx

/-- The Step 2(b) lookup of a cover, read as a statement about the raw trace. -/
lemma mem_predecessorEntries_forwardIndex_iff_cover (hc : ForwardFirstCover tr trΔ)
    (cap : Vector U (SpongeSize.C U)) (pair : CanonicalSpongeState U × CanonicalSpongeState U) :
    pair ∈ predecessorEntries (forwardIndexNabla tr trΔ) cap ↔
      PermutationForwardFirst tr pair.1 pair.2 ∧ pair.2.capacitySegment = cap := by
  rw [mem_predecessorEntries_iff, forwardIndexNabla_p, mem_entries_buildForwardPermutationIndex]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hc.perm h.1, h.1⟩, h.2⟩⟩

/-- The forward-first restriction leaves the hash lookup alone. -/
@[simp] lemma hashAnchorStmts_forwardIndexNabla
    (tr : QueryLog (duplexSpongeOracle StmtIn U)) (trΔ : TraceNabla T_H T_P StmtIn U)
    (cap : Vector U (SpongeSize.C U)) :
    hashAnchorStmts (forwardIndexNabla tr trΔ) cap = hashAnchorStmts trΔ cap := rfl

/-- The Step 2(c) lookup of a cover, read as a statement about the raw trace. -/
lemma mem_hashAnchorStmts_iff_cover (hc : ForwardFirstCover tr trΔ)
    (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn) :
    stmt ∈ hashAnchorStmts trΔ cap ↔
      (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ tr := by
  rw [mem_hashAnchorStmts_iff]
  exact ⟨fun h => hc.isSubset.1 _ _ h, fun h => hc.hash h⟩

/-! ## The forward-only cover

StdTrace's table `TraceNabla.ofQueryLogForwardOnly` ([CO25, §5.5.1 Step 3]) covers its trace. -/
section Constructors

variable {l : QueryLog (duplexSpongeOracle StmtIn U)}

/-- Every hash occurrence is recorded by the forward-only constructor. -/
lemma mem_entries_h_ofQueryLogForwardOnly {stmt : StmtIn} {cap : Vector U (SpongeSize.C U)}
    (h : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ l) :
    (stmt, cap) ∈ TraceTableOps.entries (V := Vector U (SpongeSize.C U))
      (TraceNabla.ofQueryLogForwardOnly (T_H := T_H) (T_P := T_P) l).h :=
  (TraceNabla.mem_entries_ofQueryLogForwardOnly l).1 stmt cap |>.mpr h

/-- StdTrace's forward-only `tr_∇` covers its trace. -/
theorem forwardFirstCover_ofQueryLogForwardOnly
    (tr : QueryLog (duplexSpongeOracle StmtIn U)) :
    ForwardFirstCover tr (TraceNabla.ofQueryLogForwardOnly (T_H := T_H) (T_P := T_P) tr) where
  isSubset := TraceNabla.ofQueryLogForwardOnly_isSubset tr
  perm hff := (TraceNabla.mem_entries_ofQueryLogForwardOnly tr).2 _ _ |>.mpr
    (mem_of_permutationForwardFirst hff)
  hash hx := mem_entries_h_ofQueryLogForwardOnly hx

end Constructors

end Cover

/-! ## Prefix stability -/
section PrefixStable

variable [DecidableEq StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {pre post : QueryLog (duplexSpongeOracle StmtIn U)}
  {trΔ₁ trΔ₂ : TraceNabla T_H T_P StmtIn U}

omit [SpongeSize U] [DecidableEq U] [DecidableEq StmtIn]
  [LawfulTraceNablaImpl T_H T_P StmtIn U] in
private lemma list_eq_of_length_le_one {α : Type _} {l₁ l₂ : List α}
    (h₁ : l₁.length ≤ 1) (h₂ : l₂.length ≤ 1) (h : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁ = l₂ := by
  match l₁ with
  | [] =>
      match l₂ with
      | [] => rfl
      | b :: _ => exact absurd ((h b).mpr (List.mem_cons_self ..)) (by simp)
  | [a] =>
      match l₂ with
      | [] => exact absurd ((h a).mp (by simp)) (by simp)
      | [b] =>
          have hb : a = b := by simpa using (h a).mp (by simp)
          rw [hb]
      | _ :: _ :: _ => exact absurd h₂ (by simp)
  | _ :: _ :: _ => exact absurd h₁ (by simp)

omit [DecidableEq U] [DecidableEq StmtIn] [LawfulTraceNablaImpl T_H T_P StmtIn U] [SpongeUnit U] in
/-- `¬E` on an extended trace restricts to `¬E` on the prefix. -/
lemma not_E_prefix (h : ¬ E (pre ++ post)) : ¬ E pre := by
  intro hEp
  obtain ⟨extra, hextra⟩ := getBaseTrace_prefix pre post
  exact h (E_of_getBaseTrace_append_eq hextra hEp)

/-- **Prefix stability, general form.** Under `¬E`, `BackTrack` over the forward-first index returns
the same result on a prefix as on the whole trace when its start capacity has rank at most
`|tr̄(pre)|`, for any covering tables and depth bounds above the respective trace lengths. -/
private theorem backTrackFwd_eq_of_prefix_by_rank
    (hE : ¬ E (pre ++ post))
    (hc₁ : ForwardFirstCover pre trΔ₁) (hc₂ : ForwardFirstCover (pre ++ post) trΔ₂)
    {s : CanonicalSpongeState U}
    (hseed : capRank (pre ++ post) s.capacitySegment ≤ (getBaseTrace pre).length)
    {h₁ : trΔ₁.IsSubsetOfQueryLog pre} {h₂ : trΔ₂.IsSubsetOfQueryLog (pre ++ post)}
    {d d' : ℕ} (hd : pre.length < d) (hd' : (pre ++ post).length < d') :
    backTrackFwd (δ := δ) (pSpec := pSpec) (pre ++ post) trΔ₂ h₂ s d'
      = backTrackFwd (δ := δ) (pSpec := pSpec) pre trΔ₁ h₁ s d := by
  have hEpre : ¬ E pre := not_E_prefix hE
  have hdlen : pre.length < d' := lt_of_le_of_lt (by simp) hd'
  rw [backTrackFwd_depthBound_irrelevant hEpre h₁ s hd hdlen]
  rw [backTrackFwd_eq_backTrack_forwardIndexNabla, backTrackFwd_eq_backTrack_forwardIndexNabla]
  refine backTrack_eq_of_scanAgree ?_
  refine linearScanBackwards_agree _ _
    (fun c => capRank (pre ++ post) c ≤ (getBaseTrace pre).length) ?_ ?_ ?_ d' s s
    [s.capacitySegment] _ _ hseed rfl rfl
  · -- the Step 2(b) lookups agree at every safe capacity
    intro c hc
    refine list_eq_of_length_le_one
      (predecessorEntriesFwd_length_le_one_of_not_E _ trΔ₂ hE c)
      (predecessorEntriesFwd_length_le_one_of_not_E _ trΔ₁ hEpre c) (fun pair => ?_)
    rw [mem_predecessorEntries_forwardIndex_iff_cover hc₂,
      mem_predecessorEntries_forwardIndex_iff_cover hc₁]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨h.1.append post, h.2⟩⟩
    exact permutationForwardFirst_prefix_of_capRank_le hE h.1 (by rw [h.2]; exact hc)
  · -- the Step 2(c) lookups agree at every safe capacity
    intro c hc
    simp only [hashAnchorStmts_forwardIndexNabla]
    refine list_eq_of_length_le_one
      (hashAnchorStmts_length_le_one_of_not_E _ trΔ₂ hE hc₂.isSubset c)
      (hashAnchorStmts_length_le_one_of_not_E _ trΔ₁ hEpre hc₁.isSubset c) (fun stmt => ?_)
    rw [mem_hashAnchorStmts_iff_cover hc₂, mem_hashAnchorStmts_iff_cover hc₁]
    exact ⟨fun h => hash_mem_prefix_of_capRank_le hE h hc, fun h => List.mem_append_left _ h⟩
  · -- the safe set is closed under the scan step
    intro c hc pair hp
    exact le_of_lt (lt_of_lt_of_le
      (capRank_lt_of_mem_predecessorEntries_forwardIndex _ trΔ₂ hE hp) hc)

/-- **Prefix stability.** Under `¬E` on the whole trace, `BackTrack` over the forward-first index
returns the same result on a prefix as on the whole trace when its start capacity has rank at most
`|tr̄(pre)|`. -/
theorem backTrackFwd_eq_of_prefix_of_capRank_le
    (hE : ¬ E (pre ++ post))
    (hc₁ : ForwardFirstCover pre trΔ₁) (hc₂ : ForwardFirstCover (pre ++ post) trΔ₂)
    {s : CanonicalSpongeState U}
    (hseed : capRank (pre ++ post) s.capacitySegment ≤ (getBaseTrace pre).length)
    {h₁ : trΔ₁.IsSubsetOfQueryLog pre} {h₂ : trΔ₂.IsSubsetOfQueryLog (pre ++ post)}
    {d d' : ℕ} (hd : pre.length < d) (hd' : (pre ++ post).length < d') :
    backTrackFwd (δ := δ) (pSpec := pSpec) (pre ++ post) trΔ₂ h₂ s d'
      = backTrackFwd (δ := δ) (pSpec := pSpec) pre trΔ₁ h₁ s d :=
  backTrackFwd_eq_of_prefix_by_rank hE hc₁ hc₂ hseed hd hd'

/-- **Prefix stability at a permutation query.** Under `¬E`, `BackTrack` from `s` at the
query `p(s) = y` following `pre` returns the same result on `pre` as on the whole trace. -/
theorem backTrackFwd_prefix_stable {s y : CanonicalSpongeState U}
    (hE : ¬ E (pre ++ (⟨dsPermQuery s, y⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) :: post))
    (hc₁ : ForwardFirstCover pre trΔ₁)
    (hc₂ : ForwardFirstCover (pre ++ (⟨dsPermQuery s, y⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) :: post) trΔ₂)
    {h₁ : trΔ₁.IsSubsetOfQueryLog pre}
    {h₂ : trΔ₂.IsSubsetOfQueryLog (pre ++ (⟨dsPermQuery s, y⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) :: post)}
    {d d' : ℕ} (hd : pre.length < d)
    (hd' : (pre ++ (⟨dsPermQuery s, y⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) :: post).length < d') :
    backTrackFwd (δ := δ) (pSpec := pSpec)
        (pre ++ (⟨dsPermQuery s, y⟩ :
          Sigma (duplexSpongeOracle StmtIn U)) :: post) trΔ₂ h₂ s d'
      = backTrackFwd (δ := δ) (pSpec := pSpec) pre trΔ₁ h₁ s d :=
  backTrackFwd_eq_of_prefix_of_capRank_le hE hc₁ hc₂
    (capRank_le_of_forwardQuery_boundary hE) hd hd'

/-- `backTrackFwd` transported along an equation between raw traces. -/
lemma backTrackFwd_congr_trace {tr tr' : QueryLog (duplexSpongeOracle StmtIn U)}
    {trΔ : TraceNabla T_H T_P StmtIn U} (hEq : tr = tr')
    (h : trΔ.IsSubsetOfQueryLog tr) (h' : trΔ.IsSubsetOfQueryLog tr')
    (s : CanonicalSpongeState U) (d : ℕ) :
    backTrackFwd (δ := δ) (pSpec := pSpec) tr trΔ h s d
      = backTrackFwd (δ := δ) (pSpec := pSpec) tr' trΔ h' s d := by
  subst hEq; rfl

/-- **Prefix stability, wrapper against StdTrace.** Under `¬E`, `BackTrack` at the query
`p(s) = y` over a table mirroring the prefix `pre` agrees with `BackTrack` over StdTrace's
forward-only table of the whole trace. -/
theorem backTrackFwd_stdTrace_eq_of_mirrorsQueryLog {s y : CanonicalSpongeState U}
    (hE : ¬ E (pre ++ (⟨dsPermQuery s, y⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) :: post))
    (hmir : trΔ₁.MirrorsQueryLog pre)
    {h₁ : trΔ₁.IsSubsetOfQueryLog pre}
    {h₂ : (TraceNabla.ofQueryLogForwardOnly (T_H := T_H) (T_P := T_P)
        (pre ++ (⟨dsPermQuery s, y⟩ :
          Sigma (duplexSpongeOracle StmtIn U)) :: post)).IsSubsetOfQueryLog
      (pre ++ (⟨dsPermQuery s, y⟩ : Sigma (duplexSpongeOracle StmtIn U)) :: post)}
    {d d' : ℕ} (hd : pre.length < d)
    (hd' : (pre ++ (⟨dsPermQuery s, y⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) :: post).length < d') :
    backTrackFwd (δ := δ) (pSpec := pSpec)
        (pre ++ (⟨dsPermQuery s, y⟩ : Sigma (duplexSpongeOracle StmtIn U)) :: post)
        (TraceNabla.ofQueryLogForwardOnly (T_H := T_H) (T_P := T_P)
          (pre ++ (⟨dsPermQuery s, y⟩ :
            Sigma (duplexSpongeOracle StmtIn U)) :: post)) h₂ s d'
      = backTrackFwd (δ := δ) (pSpec := pSpec) pre trΔ₁ h₁ s d :=
  backTrackFwd_prefix_stable hE (ForwardFirstCover.of_mirrorsQueryLog hmir)
    (forwardFirstCover_ofQueryLogForwardOnly _) hd hd'

end PrefixStable

end DuplexSpongeFS.Hyb0Hyb1

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.Hyb0Hyb1 DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS
open DuplexSpongeFS.DSTraceStorage

section ScanTransport

variable {StmtIn : Type} [DecidableEq StmtIn] {U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq U] {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- **Prefix stability for the reconstructed chain.** Under `¬E` on the grown trace, an honest
scan prefix over a cover of `tr` stays an honest scan prefix over a cover of `tr ++ post`. -/
theorem honestScanPrefix_mono_step
    {tr post : QueryLog (duplexSpongeOracle StmtIn U)}
    {trΔ trΔ' : TraceNabla T_H T_P StmtIn U}
    (hE : ¬ E (tr ++ post)) (hsub' : trΔ'.IsSubsetOfQueryLog (tr ++ post))
    (hc : DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover tr trΔ)
    (hc' : DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover (tr ++ post) trΔ')
    {stmt : StmtIn} {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {σ : CanonicalSpongeState U}
    (hchain : HonestScanPrefix (forwardIndexNabla tr trΔ) stmt rem σ) :
    HonestScanPrefix (forwardIndexNabla (tr ++ post) trΔ') stmt rem σ := by
  classical
  induction hchain with
  | @anchor cur hNoPred hHash =>
      have hHash' : hashAnchorStmts (T_P := T_P) trΔ cur.capacitySegment = [stmt] := hHash
      have hstmt : (⟨dsHashQuery stmt, cur.capacitySegment⟩ :
          Sigma (duplexSpongeOracle StmtIn U)) ∈ tr :=
        (mem_hashAnchorStmts_iff_cover hc _ stmt).mp (by rw [hHash']; simp)
      refine HonestScanPrefix.anchor ?_ ?_
      · refine List.eq_nil_iff_forall_not_mem.mpr fun pair hpair => ?_
        obtain ⟨hff, hcap⟩ :=
          (mem_predecessorEntries_forwardIndex_iff_cover hc' _ pair).mp hpair
        exact (answerCap_inj (tr ++ post) (not_E_dup_of_not_E _ hE)
          (mem_getBaseTrace_of_permutationForwardFirst hff)
          (hash_mem_getBaseTrace_of_mem (List.mem_append_left _ hstmt)) (by rintro ⟨⟩)) hcap
      · -- A member of a list of length at most one is the whole list.
        change hashAnchorStmts (T_P := T_P) trΔ' cur.capacitySegment = [stmt]
        refine (List.Sublist.eq_of_length_le (List.singleton_sublist.mpr ?_)
          (hashAnchorStmts_length_le_one_of_not_E _ trΔ' hE hsub' _)).symm
        exact (mem_hashAnchorStmts_iff_cover hc' _ stmt).mpr (List.mem_append_left _ hstmt)
  | @step cur s_in s_out rem hPred hNoLoop _ ih =>
      refine HonestScanPrefix.step ?_ hNoLoop ih
      obtain ⟨hff, hcap⟩ :=
        (mem_predecessorEntries_forwardIndex_iff_cover hc _ (s_in, s_out)).mp
          (by rw [hPred]; simp)
      refine (List.Sublist.eq_of_length_le (List.singleton_sublist.mpr ?_)
        (predecessorEntriesFwd_length_le_one_of_not_E _ trΔ' hE _)).symm
      exact (mem_predecessorEntries_forwardIndex_iff_cover hc' _ (s_in, s_out)).mpr
        ⟨hff.append post, hcap⟩

end ScanTransport

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
