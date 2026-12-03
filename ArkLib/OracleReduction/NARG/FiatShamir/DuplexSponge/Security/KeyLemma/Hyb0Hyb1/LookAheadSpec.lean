/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ScanMonotone
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.BlockPool

/-!
# `LookAhead`: forward chain, abort sites and value

The forward scan of `LookAhead` ([CO25, §5.3]) returns the maximal forward chain and, under
`¬E`, no fork. `lookAhead` keeps the realized output-rate blocks of that chain and samples the
remaining blocks uniformly.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.Hyb0Hyb1

open BadEventDS DSTraceStorage Lookahead

/-! ## The pure forward chain -/
section Chain

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  {T_P : Type} [LawfulTraceTable T_P (CanonicalSpongeState U) (CanonicalSpongeState U)]

/-- The pure list of query-answer pairs the `LookAhead` forward scan walks through: follow the
unique successor as long as there is exactly one and it is not a capacity self-loop. -/
def forwardChain (trΔp : T_P) :
    (fuel : ℕ) → (curState : CanonicalSpongeState U) →
      List (CanonicalSpongeState U × CanonicalSpongeState U)
  | 0, _ => []
  | fuel + 1, cur =>
      match successorCandidates (T_P := T_P) (U := U) trΔp cur with
      | [next] =>
          if cur.capacitySegment = next.capacitySegment then []
          else (cur, next) :: forwardChain trΔp fuel next
      | _ => []

omit [SpongeUnit U] in
@[simp] lemma forwardChain_zero (trΔp : T_P) (cur : CanonicalSpongeState U) :
    forwardChain (U := U) trΔp 0 cur = [] := rfl

omit [SpongeUnit U] in
lemma forwardChain_succ (trΔp : T_P) (fuel : ℕ) (cur : CanonicalSpongeState U) :
    forwardChain (U := U) trΔp (fuel + 1) cur
      = match successorCandidates (T_P := T_P) (U := U) trΔp cur with
        | [next] =>
            if cur.capacitySegment = next.capacitySegment then []
            else (cur, next) :: forwardChain trΔp fuel next
        | _ => [] := rfl

variable {trΔp : T_P} {fuel : ℕ} {cur next : CanonicalSpongeState U}

omit [SpongeUnit U] in
/-- No successor: the chain stops. -/
lemma forwardChain_succ_of_nil
    (hs : successorCandidates (T_P := T_P) (U := U) trΔp cur = []) :
    forwardChain (U := U) trΔp (fuel + 1) cur = [] := by rw [forwardChain_succ, hs]

omit [SpongeUnit U] in
/-- A unique successor: the chain stops at a capacity self-loop and extends otherwise. -/
lemma forwardChain_succ_of_single
    (hs : successorCandidates (T_P := T_P) (U := U) trΔp cur = [next]) :
    forwardChain (U := U) trΔp (fuel + 1) cur
      = if cur.capacitySegment = next.capacitySegment then []
        else (cur, next) :: forwardChain (U := U) trΔp fuel next := by
  rw [forwardChain_succ, hs]

omit [SpongeUnit U] in
/-- Two or more successors: the scan forks, and the chain is empty. -/
lemma forwardChain_succ_of_multi {a b : CanonicalSpongeState U}
    {t : List (CanonicalSpongeState U)}
    (hs : successorCandidates (T_P := T_P) (U := U) trΔp cur = a :: b :: t) :
    forwardChain (U := U) trΔp (fuel + 1) cur = [] := by rw [forwardChain_succ, hs]

omit [SpongeUnit U] in
private theorem admissibleChain_prefix_forwardChain (trΔp : T_P)
    (hSuccUnique : ∀ s, (successorCandidates (U := U) trΔp s).length ≤ 1)
    (fuel : ℕ) (s : CanonicalSpongeState U)
    (pairs : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (hLen : pairs.length ≤ fuel)
    (hh : ∀ p, pairs.head? = some p → p.1 = s)
    (hm : ∀ p ∈ pairs, p ∈ TraceTableOps.entries trΔp)
    (hc : List.IsChain (fun a b => a.2 = b.1) pairs)
    (hn : ∀ p ∈ pairs, p.1.capacitySegment ≠ p.2.capacitySegment) :
    pairs.IsPrefix (forwardChain trΔp fuel s) := by
  induction fuel generalizing s pairs with
  | zero =>
    have : pairs = [] := by simpa using hLen
    subst pairs
    exact List.nil_prefix
  | succ fuel ih =>
    cases pairs with
    | nil => exact List.nil_prefix
    | cons p ps =>
      have hp : p.1 = s := hh p rfl
      have hmem : p.2 ∈ successorCandidates (U := U) trΔp s := by
        rw [mem_successorCandidates_iff_mem_entries]
        have heq : p = (s, p.2) := Prod.ext hp rfl
        simpa only [← heq] using hm p (by simp)
      have hs : successorCandidates (U := U) trΔp s = [p.2] := by
        cases he : successorCandidates (U := U) trΔp s with
        | nil => simp [he] at hmem
        | cons a rest =>
          have hr : rest = [] := by have := hSuccUnique s; simpa [he] using this
          subst rest
          have ha : p.2 = a := by simpa [he] using hmem
          simp [ha]
      have hloop : s.capacitySegment ≠ p.2.capacitySegment := by
        simpa [hp] using hn p (by simp)
      rw [forwardChain_succ_of_single hs, ite_eq_right hloop]
      have ht := ih p.2 ps (by simpa using Nat.le_of_succ_le_succ hLen) (by
        intro q hq
        cases ps with
        | nil => simp at hq
        | cons a rest =>
          have : a = q := by simpa using hq
          subst q
          exact (List.isChain_cons_cons.mp hc).1.symm)
        (by intro q hq; exact hm q (by simp [hq]))
        (List.IsChain.tail hc)
        (by intro q hq; exact hn q (by simp [hq]))
      have heq : p = (s, p.2) := Prod.ext hp rfl
      rw [heq]
      rcases ht with ⟨rest, hr⟩
      exact ⟨rest, by simp [hr]⟩

omit [SpongeUnit U] in
/-- **[CO25, Claim 5.20, chain comparison]** When each input has at most one recorded successor,
every admissible chain within the fuel bound is a prefix of the chain computed by the scan. -/
theorem lookaheadSequence_prefix_forwardChain (trΔp : T_P)
    (hSuccUnique : ∀ s, (successorCandidates (U := U) trΔp s).length ≤ 1)
    {fuel : ℕ} {state : CanonicalSpongeState U}
    (seq : LookaheadSequence trΔp state) (hLen : seq.pairs.length ≤ fuel) :
    seq.pairs.IsPrefix (forwardChain trΔp fuel state) := by
  apply admissibleChain_prefix_forwardChain trΔp hSuccUnique fuel state seq.pairs hLen
  · intro p hp
    have hh := seq.first_inputState_eq_state
    simpa [hp] using hh
  · exact seq.inputOutput_mem_entries
  · exact seq.outputState_eq_next_inputState
  · exact seq.capacitySegment_inputState_ne_outputState

end Chain

/-! ## The scan computes the chain -/
section ScanValue

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  {T_P : Type} [LawfulTraceTable T_P (CanonicalSpongeState U) (CanonicalSpongeState U)]
  {trΔp : T_P} {fuel : ℕ} {cur next : CanonicalSpongeState U}

/-! ### Branch equations of `Lookahead.linearScanForwards` -/

omit [SpongeUnit U] in
lemma linearScanForwards_succ_of_nil
    (hs : successorCandidates (T_P := T_P) (U := U) trΔp cur = []) :
    linearScanForwards (T_P := T_P) (U := U) trΔp (fuel + 1) cur = .done none := by
  rw [linearScanForwards]
  split <;> simp_all

omit [SpongeUnit U] in
lemma linearScanForwards_succ_of_loop
    (hs : successorCandidates (T_P := T_P) (U := U) trΔp cur = [next])
    (hloop : cur.capacitySegment = next.capacitySegment) :
    linearScanForwards (T_P := T_P) (U := U) trΔp (fuel + 1) cur = .done none := by
  rw [linearScanForwards]
  split
  · next h => exact absurd (hs.symm.trans h) (by simp)
  · next next' h =>
      rw [hs] at h
      have hnext : next' = next := by simpa using h.symm
      subst hnext
      rw [dite_eq_left hloop]
  · next a b t h => exact absurd (hs.symm.trans h) (by simp)

omit [SpongeUnit U] in
lemma linearScanForwards_succ_of_multi {a b : CanonicalSpongeState U}
    {t : List (CanonicalSpongeState U)}
    (hs : successorCandidates (T_P := T_P) (U := U) trΔp cur = a :: b :: t) :
    linearScanForwards (T_P := T_P) (U := U) trΔp (fuel + 1) cur = .forkErr := by
  rw [linearScanForwards]
  split <;> simp_all

omit [SpongeUnit U] in
/-- The recursive branch: a unique successor that is not a capacity self-loop. -/
lemma linearScanForwards_succ_of_single
    (hs : successorCandidates (T_P := T_P) (U := U) trΔp cur = [next])
    (hloop : cur.capacitySegment ≠ next.capacitySegment) :
    linearScanForwards (T_P := T_P) (U := U) trΔp (fuel + 1) cur
      = match linearScanForwards (T_P := T_P) (U := U) trΔp fuel next with
        | .forkErr => .forkErr
        | .done none =>
            .done (some (singletonLookaheadSequence (T_P := T_P) (U := U) trΔp cur next
              (successor_singleton_mem_entries trΔp cur next hs) hloop))
        | .done (some tailSeq) =>
            .done (some (prependLookaheadSequence (T_P := T_P) (U := U) trΔp cur next
              (successor_singleton_mem_entries trΔp cur next hs) hloop tailSeq)) := by
  rw [linearScanForwards]
  split
  · next h => exact absurd (hs.symm.trans h) (by simp)
  · next next' h =>
      rw [hs] at h
      have hnext : next' = next := by simpa using h.symm
      subst hnext
      rw [dite_eq_right hloop]
      rfl
  · next a b t h => exact absurd (hs.symm.trans h) (by simp)

omit [SpongeUnit U] in
/-- One forward-scan fold identifies its realized chain or an actual table fork. -/
lemma linearScanForwards_summary (trΔp : T_P) :
    ∀ fuel cur, (forwardChain (U := U) trΔp fuel cur).length ≤ fuel ∧
      match linearScanForwards (U := U) trΔp fuel cur with
      | .forkErr => ∃ state, 1 < (successorCandidates (U := U) trΔp state).length
      | .done none => forwardChain (U := U) trΔp fuel cur = []
      | .done (some seq) => seq.pairs = forwardChain (U := U) trΔp fuel cur := by
  intro fuel
  induction fuel with
  | zero => intro cur; exact ⟨Nat.le_refl 0, rfl⟩
  | succ fuel ih =>
    intro cur
    match hs : successorCandidates (U := U) trΔp cur with
    | [] =>
      rw [linearScanForwards_succ_of_nil hs, forwardChain_succ_of_nil hs]
      exact ⟨Nat.zero_le _, rfl⟩
    | [next] =>
      by_cases hloop : cur.capacitySegment = next.capacitySegment
      · rw [linearScanForwards_succ_of_loop hs hloop,
          forwardChain_succ_of_single hs, ite_eq_left hloop]
        exact ⟨Nat.zero_le _, rfl⟩
      · rw [linearScanForwards_succ_of_single hs hloop,
          forwardChain_succ_of_single hs, ite_eq_right hloop]
        have tail := ih next
        refine ⟨by simpa only [List.length_cons] using Nat.succ_le_succ tail.1, ?_⟩
        replace tail := tail.2
        cases hrec : linearScanForwards (U := U) trΔp fuel next with
        | forkErr => simpa only [hrec] using tail
        | done result =>
          cases result with
          | none =>
            simp only [hrec] at tail ⊢
            rw [tail]
            rfl
          | some seq =>
            simp only [hrec] at tail ⊢
            rw [← tail]
            rfl
    | _ :: _ :: _ =>
      rw [linearScanForwards_succ_of_multi hs, forwardChain_succ_of_multi hs]
      exact ⟨Nat.zero_le _, cur, by simp [hs]⟩

omit [SpongeUnit U] in
/-- The chain the scan finds is at most as long as the fuel it was given — at fuel `L_V(i)`
this is the family length bound `m₁ ≤ L_V(i)` of [CO25, §5.3 Step 2(c)]. -/
lemma forwardChain_length_le (trΔp : T_P) (fuel : ℕ) (cur : CanonicalSpongeState U) :
    (forwardChain (U := U) trΔp fuel cur).length ≤ fuel := by
  exact (linearScanForwards_summary trΔp fuel cur).1

omit [SpongeUnit U] in
/-- **No `.done none` at the scan level.** With positive fuel and a unique successor that is not a
capacity self-loop, the scan does not return `.done none`. -/
theorem linearScanForwards_ne_done_none (hfuel : 0 < fuel)
    (hs : successorCandidates (T_P := T_P) (U := U) trΔp cur = [next])
    (hloop : cur.capacitySegment ≠ next.capacitySegment) :
    linearScanForwards (T_P := T_P) (U := U) trΔp fuel cur ≠ .done none := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  rw [linearScanForwards_succ_of_single hs hloop]
  match hrec : linearScanForwards (T_P := T_P) (U := U) trΔp k next with
  | .forkErr => simp
  | .done none => simp
  | .done (some _) => simp

omit [SpongeUnit U] in
/-- **[CO25, Claim 5.20, maximal-chain characterization]** With at most one recorded successor per
input, the scan returns `.done none` and no admissible chain fits the fuel, or it returns
`forwardChain trΔp fuel cur`, which extends every admissible chain within the fuel. -/
theorem linearScanForwards_eq_none_or_maximalChain (trΔp : T_P)
    (hSuccUnique : ∀ s, (successorCandidates (U := U) trΔp s).length ≤ 1)
    (fuel : ℕ) (cur : CanonicalSpongeState U) :
    (linearScanForwards trΔp fuel cur = .done none ∧
      forwardChain trΔp fuel cur = [] ∧
      ∀ seq : LookaheadSequence trΔp cur, ¬ seq.pairs.length ≤ fuel) ∨
    ∃ seq : LookaheadSequence trΔp cur,
      linearScanForwards trΔp fuel cur = .done (some seq) ∧
      seq.pairs.length ≤ fuel ∧
      (∀ other : LookaheadSequence trΔp cur, other.pairs.length ≤ fuel →
        other.pairs.IsPrefix seq.pairs) ∧
      seq.pairs = forwardChain trΔp fuel cur := by
  have summary := linearScanForwards_summary trΔp fuel cur
  cases hscan : linearScanForwards trΔp fuel cur with
  | forkErr =>
    obtain ⟨state, hstate⟩ : ∃ state, 1 < (successorCandidates trΔp state).length := by
      simpa only [hscan] using summary.2
    exact (not_lt_of_ge (hSuccUnique state) hstate).elim
  | done result =>
    cases result with
    | none =>
      have hempty : forwardChain trΔp fuel cur = [] := by
        simpa only [hscan] using summary.2
      refine Or.inl ⟨rfl, hempty, ?_⟩
      intro seq hLen
      have hp := lookaheadSequence_prefix_forwardChain trΔp hSuccUnique seq hLen
      rw [hempty] at hp
      exact seq.nonempty (List.prefix_nil.mp hp)
    | some seq =>
      have hpairs : seq.pairs = forwardChain trΔp fuel cur := by
        simpa only [hscan] using summary.2
      refine Or.inr ⟨seq, rfl, hpairs ▸ summary.1, ?_, hpairs⟩
      intro other hLen
      rw [hpairs]
      exact lookaheadSequence_prefix_forwardChain trΔp hSuccUnique other hLen

end ScanValue

/-! ## `LookAhead`'s three dispatch branches -/
section Dispatch

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U] [HasVerifierMessageSize pSpec]
  {T_P : Type} [LawfulTraceTable T_P (CanonicalSpongeState U) (CanonicalSpongeState U)]
  {trΔp : T_P} {state : CanonicalSpongeState U} {i : pSpec.ChallengeIdx}

omit [SpongeUnit U] in
/-- Step 2(a): a scan-time fork is paper-`err`. -/
lemma lookAhead_of_forkErr
    (h : linearScanForwards (T_P := T_P) (U := U) trΔp (pSpec.Lᵥᵢ (U := U) i) state = .forkErr) :
    lookAhead (pSpec := pSpec) (U := U) trΔp state i = pure ExperimentOutput.err := by
  rw [lookAhead, linearLookAhead]
  split <;> simp_all

omit [SpongeUnit U] in
/-- Step 2(b): an empty family is paper-`⊥`. -/
lemma lookAhead_of_done_none
    (h : linearScanForwards (T_P := T_P) (U := U) trΔp (pSpec.Lᵥᵢ (U := U) i) state = .done none) :
    lookAhead (pSpec := pSpec) (U := U) trΔp state i = pure ExperimentOutput.noResult := by
  rw [lookAhead, linearLookAhead]
  split <;> simp_all

omit [SpongeUnit U] in
/-- Step 2(c): a single maximal chain is completed with fresh rate blocks. -/
lemma lookAhead_of_done_some {seq : LookaheadSequence (T_P := T_P) (U := U) trΔp state}
    (h : linearScanForwards (T_P := T_P) (U := U) trΔp (pSpec.Lᵥᵢ (U := U) i) state = .done
      (some seq))
    (hLen : seq.inputState.length ≤ pSpec.Lᵥᵢ (U := U) i) :
    lookAhead (pSpec := pSpec) (U := U) trΔp state i
      = (do
          let rhoHat ← sampleVerifierMessageFromSequence (T_P := T_P) (U := U) (pSpec := pSpec)
            (seq := seq) (i := i) (hInputLenLe := hLen)
          pure (ExperimentOutput.some rhoHat)) := by
  rw [lookAhead, linearLookAhead]
  split <;> simp_all

/-- **`LookAhead` never errs.** `LookAhead` never returns paper-`err` when its successor lookups are
subsingletons: the only `.forkErr` producer is the two-successor branch. -/
theorem lookAhead_ne_err_of_subsingleton
    (hSuccUnique : ∀ s : CanonicalSpongeState U,
      (successorCandidates (T_P := T_P) (U := U) trΔp s).length ≤ 1) :
    ExperimentOutput.err ∉ support (lookAhead (pSpec := pSpec) (U := U) trΔp state i) := by
  rcases linearScanForwards_eq_none_or_maximalChain trΔp hSuccUnique (pSpec.Lᵥᵢ
    (U := U) i) state with
    ⟨hempty, _, _⟩ | ⟨seq, hscan, hLen, _, _⟩
  · rw [lookAhead_of_done_none hempty]; simp
  · rw [lookAhead_of_done_some hscan
      (by simpa only [inputState_length_eq_pairs_length] using hLen)]
    simp

/-- **`LookAhead` never returns `⊥`.** `LookAhead` never returns paper-`⊥` when the query state has
a unique recorded successor that is not a capacity self-loop and the round has at least one
permutation call. -/
theorem lookAhead_ne_noResult_of_single
    (hfuel : 0 < pSpec.Lᵥᵢ (U := U) i) {next : CanonicalSpongeState U}
    (hs : successorCandidates (T_P := T_P) (U := U) trΔp state = [next])
    (hloop : state.capacitySegment ≠ next.capacitySegment) :
    ExperimentOutput.noResult ∉ support (lookAhead (pSpec := pSpec) (U := U) trΔp state i) := by
  match hscan : linearScanForwards (T_P := T_P) (U := U) trΔp (pSpec.Lᵥᵢ (U := U) i) state with
  | .forkErr => rw [lookAhead_of_forkErr hscan]; simp
  | .done none => exact absurd hscan (linearScanForwards_ne_done_none hfuel hs hloop)
  | .done (some seq) =>
      rw [lookAhead_of_done_some hscan
        (by rw [inputState_length_eq_pairs_length]
            exact linearScanForwards_seq_length_le trΔp _ state hscan)]
      simp

/-! ### The value of a successful `LookAhead` -/

/-- **`sampleVerifierMessageFromSequence` in closed form** ([CO25, §5.3 Step 2(c)]): keep the `m₁`
realized output-rate blocks of the chain, sample the `L_V(i) − m₁` missing ones uniformly, and
read the first `ℓ_V(i)` units off the concatenation. -/
theorem sampleVerifierMessageFromSequence_eq
    (seq : LookaheadSequence (T_P := T_P) (U := U) trΔp state)
    (hLen : seq.inputState.length ≤ pSpec.Lᵥᵢ (U := U) i) :
    sampleVerifierMessageFromSequence (T_P := T_P) (U := U) (pSpec := pSpec) seq i hLen
      = (do
          let fresh ← sampleRateVectorsExact (U := U)
            (pSpec.Lᵥᵢ (U := U) i - (seq.outputState.map CanonicalSpongeState.rateSegment).length)
          pure (KeyLemma.Hyb0Hyb1.BlockPool.blocksToVerifierMessage (U := U) i
            (seq.outputState.map CanonicalSpongeState.rateSegment ++ fresh.1))) := by
  unfold sampleVerifierMessageFromSequence
  refine bind_congr fun fresh => congrArg pure ?_
  exact (KeyLemma.Hyb0Hyb1.BlockPool.blocksToVerifierMessage_eq_takeVector (U := U) i _ _).symm

/-- **The value of `LookAhead` on a chain.** If the successor lookups are subsingletons and the
forward chain out of `state` at fuel `L_V(i)` is nonempty, `LookAhead` keeps the chain's realized
output-rate blocks, samples the remaining ones uniformly, and keeps the first `ℓ_V(i)` units. -/
theorem lookAhead_eq_of_chain
    (hSuccUnique : ∀ s : CanonicalSpongeState U,
      (successorCandidates (T_P := T_P) (U := U) trΔp s).length ≤ 1)
    (hne : forwardChain (U := U) trΔp (pSpec.Lᵥᵢ (U := U) i) state ≠ []) :
    lookAhead (pSpec := pSpec) (U := U) trΔp state i
      = (do
          let fresh ← sampleRateVectorsExact (U := U)
            (pSpec.Lᵥᵢ (U := U) i -
              ((forwardChain (U := U) trΔp (pSpec.Lᵥᵢ (U := U) i) state).map
                (fun q => q.2.rateSegment)).length)
          pure (ExperimentOutput.some
            (KeyLemma.Hyb0Hyb1.BlockPool.blocksToVerifierMessage (U := U) i
              ((forwardChain (U := U) trΔp (pSpec.Lᵥᵢ (U := U) i) state).map
                (fun q => q.2.rateSegment) ++ fresh.1)))) := by
  obtain ⟨seq, hscan, hLen, _, hpairs⟩ :=
    (linearScanForwards_eq_none_or_maximalChain trΔp hSuccUnique (pSpec.Lᵥᵢ
      (U := U) i) state).resolve_left
      (fun h => hne h.2.1)
  rw [lookAhead_of_done_some hscan
      (by simpa only [inputState_length_eq_pairs_length] using hLen),
    sampleVerifierMessageFromSequence_eq]
  have hrates : seq.outputState.map CanonicalSpongeState.rateSegment
      = (forwardChain (U := U) trΔp (pSpec.Lᵥᵢ (U := U) i) state).map
          (fun q => q.2.rateSegment) := by
    rw [LookaheadSequence.outputState, hpairs, List.map_map]
    rfl
  rw [hrates]
  simp only [bind_assoc, pure_bind]

end Dispatch

/-! ## Instantiation at `¬E` -/
section NotE

variable {StmtIn : Type} [DecidableEq StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U] [HasVerifierMessageSize pSpec]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  (tr : QueryLog (duplexSpongeOracle StmtIn U))
  (trΔ : TraceNabla T_H T_P StmtIn U)

omit [DecidableEq StmtIn] [DecidableEq U] [LawfulTraceNablaImpl T_H T_P StmtIn U] in
omit [SpongeUnit U] in
/-- `L_V(i) ≥ 1` for every verifier message round of positive size, so `LookAhead`'s forward scan
runs with positive fuel. -/
lemma Lvi_pos_of_verifierMessageSize_pos {i : pSpec.ChallengeIdx}
    (h : 0 < verifierMessageSize (pSpec := pSpec) i) :
    0 < pSpec.Lᵥᵢ (U := U) i := by
  by_contra hcon
  have hz : pSpec.Lᵥᵢ (U := U) i = 0 := by omega
  have hle := verifierMessageSize_le_Lvi_mul_R (pSpec := pSpec) (U := U) i
  rw [hz, Nat.zero_mul] at hle
  omega

/-- Under `¬E`, a recorded pair `(s, next)` of `tr_∇.p` is the *only* successor candidate at `s`:
membership gives one candidate and successor uniqueness forbids a second. -/
lemma successorCandidates_eq_singleton_of_mem_entries (h : ¬ E tr)
    (hTraceSubset : trΔ.IsSubsetOfQueryLog tr) {s next : CanonicalSpongeState U}
    (hmem : (s, next) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p) :
    successorCandidates (T_P := T_P) (U := U) trΔ.p s = [next] :=
  (Lookahead.successorCandidates_eq_singleton_iff_inlu trΔ.p s next).mpr
    (inlu_p_eq_some_of_not_E tr trΔ h hTraceSubset hmem)

/-- **[CO25, Claim 5.20]** Core form. Under `¬E`, `LookAhead` never returns paper-`err`: its single
`.forkErr` producer is a two-successor lookup, excluded by successor uniqueness. -/
theorem lookAhead_ne_err_of_not_E (h : ¬ E tr) (hTraceSubset : trΔ.IsSubsetOfQueryLog tr)
    (state : CanonicalSpongeState U) (i : pSpec.ChallengeIdx) :
    ExperimentOutput.err ∉ support (lookAhead (pSpec := pSpec) (U := U) trΔ.p state i) :=
  lookAhead_ne_err_of_subsingleton
    -- Successor uniqueness follows from ¬E and table inclusion.
    (fun s => successorCandidates_subsingleton_of_not_E tr trΔ h hTraceSubset s)

/-- **`LookAhead` never returns `⊥`, table form.** Under `¬E`, `LookAhead` never returns paper-`⊥`
at a state that already has a recorded forward occurrence in `tr_∇.p`, provided the round has at
least one permutation call. -/
theorem lookAhead_ne_noResult_of_mem_entries (h : ¬ E tr) (hTraceSubset : trΔ.IsSubsetOfQueryLog tr)
    {state next : CanonicalSpongeState U} {i : pSpec.ChallengeIdx}
    (hmem : (state, next) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p)
    (hfuel : 0 < pSpec.Lᵥᵢ (U := U) i) :
    ExperimentOutput.noResult ∉ support (lookAhead (pSpec := pSpec) (U := U) trΔ.p state i) :=
  lookAhead_ne_noResult_of_single hfuel
    (successorCandidates_eq_singleton_of_mem_entries tr trΔ h hTraceSubset hmem)
    (no_self_loop_of_not_E tr h (hasPermEdge_of_mem_entries_p tr trΔ hTraceSubset hmem))

end NotE

/-! ## The forward-only table records every forward occurrence -/
section ForwardOnly

variable {StmtIn : Type} [DecidableEq StmtIn]
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- **Completeness of the forward-only index.**  Every forward-`p` occurrence of the log is a
recorded pair of `TraceNabla.ofQueryLogForwardOnly`'s permutation table. -/
theorem mem_entries_p_ofQueryLogForwardOnly
    (log : QueryLog (duplexSpongeOracle StmtIn U))
    {sIn sOut : CanonicalSpongeState U}
    (hmem : (⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ log) :
    (sIn, sOut) ∈ TraceTableOps.entries (V := CanonicalSpongeState U)
      (TraceNabla.ofQueryLogForwardOnly (T_H := T_H) (T_P := T_P) log).p :=
  (TraceNabla.mem_entries_ofQueryLogForwardOnly log).2 sIn sOut |>.mpr hmem

end ForwardOnly

end DuplexSpongeFS.Hyb0Hyb1
