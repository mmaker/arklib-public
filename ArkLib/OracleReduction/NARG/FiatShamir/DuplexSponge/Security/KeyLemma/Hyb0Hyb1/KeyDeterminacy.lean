/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.BacktrackCorrect
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ScanBasics
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.MessageCoverage

/-!
# `BackTrack` key determinacy

Under `¬E` and a functional hash log, two states at which `BackTrack` returns the same output are
equal whenever the extraction checks pin every rate unit of the chain (`ExtractionPinsBlocks`,
which follows from `SchedulePinsChain`): the scan fixes the capacity and the checks fix the rate.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.Hyb0Hyb1

open DuplexSpongeFS.Backtrack DSTraceStorage BadEventDS

section KeyDeterminacy

variable {StmtIn : Type} [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec]
  {δ : Nat}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {tr : QueryLog (duplexSpongeOracle StmtIn U)}
  {trΔ : TraceNabla T_H T_P StmtIn U}

/-! ## 1. Permutation states are their rate and capacity segments -/

omit [DecidableEq U] [SpongeUnit U] in
/-- A canonical permutation state is determined by its rate and capacity segments. -/
theorem canonicalState_ext {v w : CanonicalSpongeState U}
    (hRate : v.rateSegment = w.rateSegment)
    (hCap : v.capacitySegment = w.capacitySegment) : v = w := by
  exact CanonicalSpongeState.rate_capacity_injective (Prod.ext hRate hCap)

omit [DecidableEq StmtIn] [SpongeUnit U] [SpongeSize U] [DecidableEq U] in
/-- A successful `getElem?` is an in-range index. -/
theorem lt_length_of_getElem?_eq_some {α : Type*} {l : List α} {b : ℕ} {v : α}
    (h : l[b]? = some v) : b < l.length := by
  obtain ⟨hb, -⟩ := List.getElem?_eq_some_iff.mp h
  exact hb

/-! ## 2. Reading the chain off an `HonestScanPrefix`

`inputStates rem cur = [s₀, …, s_{m-1}, cur]` and `outputStates rem = [t₀, …, t_{m-1}]`, in paper
order. -/

/-- Membership in a `predecessorEntries` list means membership in `tr_∇.p` at the given output
capacity. -/
theorem mem_entries_of_mem_predecessorEntries
    {cap : Vector U (SpongeSize.C U)} {p : CanonicalSpongeState U × CanonicalSpongeState U}
    (h : p ∈ predecessorEntries trΔ cap) :
    p ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p ∧
      p.2.capacitySegment = cap := by
  simpa [predecessorEntries] using h

/-- Membership in a `hashAnchorStmts` list means membership in `tr_∇.h` at the given capacity. -/
theorem mem_entries_of_mem_hashAnchorStmts
    {cap : Vector U (SpongeSize.C U)} {stmt : StmtIn} (h : stmt ∈ hashAnchorStmts trΔ cap) :
    (stmt, cap) ∈ TraceTableOps.entries (V := Vector U (SpongeSize.C U)) trΔ.h := by
  simpa [hashAnchorStmts] using h

omit [DecidableEq U] [SpongeUnit U] in
/-- `inputStates` grows at the end: prepending a scan step to `rem` appends the queried state. -/
theorem inputStates_cons' (a b : CanonicalSpongeState U)
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (cur : CanonicalSpongeState U) :
    HonestScanPrefix.inputStates ((a, b) :: rem) cur
      = HonestScanPrefix.inputStates rem a ++ [cur] := by
  simp [HonestScanPrefix.inputStates]

omit [DecidableEq U] [SpongeUnit U] in
/-- `outputStates` grows at the end likewise. -/
theorem outputStates_cons' (a b : CanonicalSpongeState U)
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U)) :
    HonestScanPrefix.outputStates (U := U) ((a, b) :: rem)
      = HonestScanPrefix.outputStates rem ++ [b] := by
  simp [HonestScanPrefix.outputStates]

omit [DecidableEq U] [SpongeUnit U] in
/-- The queried state is the last input state of its own chain. -/
theorem inputStates_getElem?_length
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (cur : CanonicalSpongeState U) :
    (HonestScanPrefix.inputStates rem cur)[rem.length]? = some cur := by
  simp [HonestScanPrefix.inputStates]

omit [DecidableEq U] [SpongeUnit U] in
/-- Below the last block, prepending a scan step does not move the input states. -/
theorem inputStates_getElem?_le {a b cur : CanonicalSpongeState U}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)} {k : ℕ} (hk : k ≤ rem.length) :
    (HonestScanPrefix.inputStates ((a, b) :: rem) cur)[k]?
      = (HonestScanPrefix.inputStates rem a)[k]? := by
  rw [inputStates_cons']
  exact List.getElem?_append_left (by simp; omega)

omit [DecidableEq U] [SpongeUnit U] in
/-- …and the queried state lands one block past the end. -/
theorem inputStates_getElem?_succ_length {a b cur : CanonicalSpongeState U}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)} :
    (HonestScanPrefix.inputStates ((a, b) :: rem) cur)[rem.length + 1]? = some cur := by
  rw [inputStates_cons', List.getElem?_append_right (by simp)]
  simp

omit [DecidableEq U] [SpongeUnit U] in
/-- Below the last block, prepending a scan step does not move the output states. -/
theorem outputStates_getElem?_lt {a b : CanonicalSpongeState U}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)} {k : ℕ} (hk : k < rem.length) :
    (HonestScanPrefix.outputStates (U := U) ((a, b) :: rem))[k]?
      = (HonestScanPrefix.outputStates rem)[k]? := by
  rw [outputStates_cons']
  exact List.getElem?_append_left (by simp; omega)

omit [DecidableEq U] [SpongeUnit U] in
/-- …and the new step's output state lands at the end. -/
theorem outputStates_getElem?_length {a b : CanonicalSpongeState U}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)} :
    (HonestScanPrefix.outputStates (U := U) ((a, b) :: rem))[rem.length]? = some b := by
  rw [outputStates_cons', List.getElem?_append_right (by simp)]
  simp

omit [DecidableEq U] [SpongeUnit U] in
/-- Past the end there is no output state. -/
theorem outputStates_getElem?_gt {a b : CanonicalSpongeState U}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)} {k : ℕ}
    (hk : rem.length < k) :
    (HonestScanPrefix.outputStates (U := U) ((a, b) :: rem))[k]? = none := by
  rw [outputStates_cons']
  exact List.getElem?_eq_none (by simp; omega)

/-- **The chain's `b`-th permutation step is recorded in `tr_∇.p`.** -/
theorem honestScanPrefix_perm_edge {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {cur : CanonicalSpongeState U} (h : HonestScanPrefix trΔ stmt rem cur) (b : ℕ) :
    ∀ sIn ∈ (HonestScanPrefix.inputStates rem cur)[b]?,
      ∀ sOut ∈ (HonestScanPrefix.outputStates (U := U) rem)[b]?,
        (sIn, sOut) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p := by
  induction h with
  | anchor => simp [HonestScanPrefix.outputStates]
  | @step cur s_in s_out rem hPred hNoLoop hRest ih =>
      intro sIn hIn sOut hOut
      rcases lt_trichotomy b rem.length with hb | hb | hb
      · rw [outputStates_getElem?_lt hb] at hOut
        rw [inputStates_getElem?_le (le_of_lt hb)] at hIn
        exact ih sIn hIn sOut hOut
      · subst hb
        rw [outputStates_getElem?_length] at hOut
        rw [inputStates_getElem?_le (le_refl _), inputStates_getElem?_length] at hIn
        simp only [Option.mem_def, Option.some.injEq] at hIn hOut
        subst hIn
        subst hOut
        exact (mem_entries_of_mem_predecessorEntries
          (by rw [hPred]; exact List.mem_singleton_self _)).1
      · rw [outputStates_getElem?_gt hb] at hOut
        simp at hOut

/-- **Consecutive chain blocks share a capacity segment**: the output of step `b` is the input of
step `b + 1`, up to the rate. -/
theorem honestScanPrefix_cap_link {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {cur : CanonicalSpongeState U} (h : HonestScanPrefix trΔ stmt rem cur) (b : ℕ) :
    ∀ sOut ∈ (HonestScanPrefix.outputStates (U := U) rem)[b]?,
      ∀ sNext ∈ (HonestScanPrefix.inputStates rem cur)[b + 1]?,
        sOut.capacitySegment = sNext.capacitySegment := by
  induction h with
  | anchor => simp [HonestScanPrefix.outputStates]
  | @step cur s_in s_out rem hPred hNoLoop hRest ih =>
      intro sOut hOut sNext hNext
      rcases lt_trichotomy b rem.length with hb | hb | hb
      · rw [outputStates_getElem?_lt hb] at hOut
        rw [inputStates_getElem?_le (by omega)] at hNext
        exact ih sOut hOut sNext hNext
      · subst hb
        rw [outputStates_getElem?_length] at hOut
        rw [inputStates_getElem?_succ_length] at hNext
        simp only [Option.mem_def, Option.some.injEq] at hOut hNext
        subst hOut
        subst hNext
        exact (mem_entries_of_mem_predecessorEntries
          (by rw [hPred]; exact List.mem_singleton_self _)).2
      · rw [outputStates_getElem?_gt hb] at hOut
        simp at hOut

/-- **The chain's first block is the hash anchor.** -/
theorem honestScanPrefix_anchor_hash {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {cur : CanonicalSpongeState U} (h : HonestScanPrefix trΔ stmt rem cur) :
    ∀ s₀ ∈ (HonestScanPrefix.inputStates rem cur)[0]?,
      hashAnchorStmts trΔ s₀.capacitySegment = [stmt] := by
  induction h with
  | anchor hNoPred hHash =>
      intro s₀ hs
      simp only [HonestScanPrefix.inputStates, List.map_nil, List.reverse_nil, List.nil_append,
        List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at hs
      subst hs
      exact hHash
  | @step cur s_in s_out rem hPred hNoLoop hRest ih =>
      intro s₀ hs
      rw [inputStates_getElem?_le (Nat.zero_le _)] at hs
      exact ih s₀ hs

/-! ## 3. The forward walk

From the anchor forward, each block's capacity comes from the previous permutation output and its
rate from the pinning hypothesis. -/

/-- **The hash oracle of `tr` is a function**, as it is in every game execution. `¬E` does not
imply it: Definition 5.7 charges only answer capacities. -/
def HashLogFunctional (tr : QueryLog (duplexSpongeOracle StmtIn U)) : Prop :=
  ∀ (stmt : StmtIn) (cap cap' : Vector U (SpongeSize.C U)),
    (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ tr →
    (⟨dsHashQuery stmt, cap'⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ tr → cap = cap'

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- Appending one oracle answer preserves hash functionality when every prior answer to
that hash query agrees with the new answer. Permutation entries impose no condition. -/
lemma HashLogFunctional.append_singleton
    (h : HashLogFunctional tr) (entry : Sigma (duplexSpongeOracle StmtIn U))
    (hagree : ∀ stmt cap cap',
      (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ tr →
      entry = ⟨dsHashQuery stmt, cap'⟩ → cap = cap') :
    HashLogFunctional (tr ++ [entry]) := by
  intro stmt cap cap' hmem hmem'
  simp only [List.mem_append, List.mem_singleton] at hmem hmem'
  rcases hmem with hmem | heq <;> rcases hmem' with hmem' | heq'
  · exact h stmt cap cap' hmem hmem'
  · exact hagree stmt cap cap' hmem heq'.symm
  · exact (hagree stmt cap' cap hmem' heq.symm).symm
  · simpa using heq.trans heq'.symm

/-- **Block `b` of the two chains is pinned**: their rates agree on an absolute prefix `[0, c)`,
and beyond `c` each chain's block repeats its own previous permutation output. -/
def BlockPinned (inputs₁ outputs₁ inputs₂ outputs₂ : List (CanonicalSpongeState U)) (b : ℕ) :
    Prop :=
  ∃ c : ℕ,
    (inputs₁[b]?.map fun s => s.rateSegment.toList.take c)
        = (inputs₂[b]?.map fun s => s.rateSegment.toList.take c) ∧
      ((SpongeSize.R U) ≤ c ∨
        (0 < b ∧
          (∀ s ∈ inputs₁[b]?, ∀ t ∈ outputs₁[b - 1]?,
            s.rateSegment.toList.drop c = t.rateSegment.toList.drop c) ∧
          (∀ s ∈ inputs₂[b]?, ∀ t ∈ outputs₂[b - 1]?,
            s.rateSegment.toList.drop c = t.rateSegment.toList.drop c)))

/-- **The coverage induction.** Under `¬E` and a functional hash log, two chains anchored at
the same statement, of the same length, all of whose blocks are pinned, have equal input and output
states. -/
theorem chain_eq_of_blockPinned
    (hE : ¬ E tr) (hsub : trΔ.IsSubsetOfQueryLog tr) (hh : HashLogFunctional tr)
    {stmt : StmtIn} {rem₁ rem₂ : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {s₁ s₂ : CanonicalSpongeState U}
    (h₁ : HonestScanPrefix trΔ stmt rem₁ s₁) (h₂ : HonestScanPrefix trΔ stmt rem₂ s₂)
    (hlen : rem₁.length = rem₂.length)
    (hpin : ∀ b : ℕ, BlockPinned (HonestScanPrefix.inputStates rem₁ s₁)
      (HonestScanPrefix.outputStates (U := U) rem₁) (HonestScanPrefix.inputStates rem₂ s₂)
      (HonestScanPrefix.outputStates (U := U) rem₂) b) :
    HonestScanPrefix.inputStates rem₁ s₁ = HonestScanPrefix.inputStates rem₂ s₂ ∧
      HonestScanPrefix.outputStates (U := U) rem₁ = HonestScanPrefix.outputStates rem₂ := by
  set I₁ := HonestScanPrefix.inputStates rem₁ s₁ with hI₁
  set I₂ := HonestScanPrefix.inputStates rem₂ s₂ with hI₂
  set O₁ := HonestScanPrefix.outputStates (U := U) rem₁ with hO₁
  set O₂ := HonestScanPrefix.outputStates (U := U) rem₂ with hO₂
  have hIlen₁ : I₁.length = rem₁.length + 1 := by rw [hI₁]; simp
  have hIlen₂ : I₂.length = rem₂.length + 1 := by rw [hI₂]; simp
  have hOlen₁ : O₁.length = rem₁.length := by rw [hO₁]; simp
  have hOlen₂ : O₂.length = rem₂.length := by rw [hO₂]; simp
  -- The rate of block `b` is forced once the two chains agree below `b`.
  have hrate : ∀ b : ℕ, (0 < b → ∀ t₁ ∈ O₁[b - 1]?, ∀ t₂ ∈ O₂[b - 1]?, t₁ = t₂) →
      ∀ v ∈ I₁[b]?, ∀ w ∈ I₂[b]?, v.rateSegment = w.rateSegment := by
    intro b hprev v hv w hw
    obtain ⟨c, htake, hrest⟩ := hpin b
    rw [hv, hw] at htake
    simp only [Option.map_some, Option.some.injEq] at htake
    refine Vector.toList_inj.mp ?_
    rcases hrest with hc | ⟨hb, hd₁, hd₂⟩
    · have hlen₁ : v.rateSegment.toList.length ≤ c := by simp [hc]
      have hlen₂ : w.rateSegment.toList.length ≤ c := by simp [hc]
      rw [List.take_of_length_le hlen₁, List.take_of_length_le hlen₂] at htake
      exact htake
    · rcases hprevO : O₁[b - 1]? with _ | t₁
      · exfalso
        have hbnd : b - 1 < O₁.length := by
          have : b < I₁.length := lt_length_of_getElem?_eq_some hv
          omega
        rw [List.getElem?_eq_none_iff] at hprevO
        omega
      · rcases hprevO₂ : O₂[b - 1]? with _ | t₂
        · exfalso
          have hbnd : b - 1 < O₂.length := by
            have : b < I₂.length := lt_length_of_getElem?_eq_some hw
            omega
          rw [List.getElem?_eq_none_iff] at hprevO₂
          omega
        · have ht : t₁ = t₂ := hprev hb t₁ hprevO t₂ hprevO₂
          have e₁ := hd₁ v hv t₁ hprevO
          have e₂ := hd₂ w hw t₂ hprevO₂
          calc v.rateSegment.toList
              = v.rateSegment.toList.take c ++ v.rateSegment.toList.drop c :=
                (List.take_append_drop _ _).symm
            _ = w.rateSegment.toList.take c ++ w.rateSegment.toList.drop c := by
                rw [htake, e₁, e₂, ht]
            _ = w.rateSegment.toList := List.take_append_drop _ _
  -- The outputs at `b` agree as soon as the inputs at `b` do: the recorded edges are functional.
  have hout : ∀ b : ℕ, (∀ v ∈ I₁[b]?, ∀ w ∈ I₂[b]?, v = w) →
      ∀ t₁ ∈ O₁[b]?, ∀ t₂ ∈ O₂[b]?, t₁ = t₂ := by
    intro b hin t₁ ht₁ t₂ ht₂
    have hb₁ : b < O₁.length := lt_length_of_getElem?_eq_some ht₁
    have hb₂ : b < O₂.length := lt_length_of_getElem?_eq_some ht₂
    rcases hv : I₁[b]? with _ | v
    · exfalso; rw [List.getElem?_eq_none_iff] at hv; omega
    · rcases hw : I₂[b]? with _ | w
      · exfalso; rw [List.getElem?_eq_none_iff] at hw; omega
      · have hvw : v = w := hin v hv w hw
        have e₁ := honestScanPrefix_perm_edge h₁ b v hv t₁ ht₁
        have e₂ := honestScanPrefix_perm_edge h₂ b w hw t₂ ht₂
        rw [hvw] at e₁
        exact entries_p_output_unique_of_not_E tr trΔ hE hsub e₁ e₂
  -- Walk the two chains forward from the anchor.
  have key : ∀ b : ℕ, ∀ v ∈ I₁[b]?, ∀ w ∈ I₂[b]?, v = w := by
    intro b
    induction b with
    | zero =>
        intro v hv w hw
        have hcap : v.capacitySegment = w.capacitySegment := by
          have hv' : hashAnchorStmts trΔ v.capacitySegment = [stmt] :=
            honestScanPrefix_anchor_hash h₁ v hv
          have hw' : hashAnchorStmts trΔ w.capacitySegment = [stmt] :=
            honestScanPrefix_anchor_hash h₂ w hw
          have hmv := mem_entries_of_mem_hashAnchorStmts
            (cap := v.capacitySegment) (stmt := stmt) (by rw [hv']; exact List.mem_singleton_self _)
          have hmw := mem_entries_of_mem_hashAnchorStmts
            (cap := w.capacitySegment) (stmt := stmt) (by rw [hw']; exact List.mem_singleton_self _)
          exact hh stmt _ _ (hsub.1 _ _ hmv) (hsub.1 _ _ hmw)
        exact canonicalState_ext
          (hrate 0 (fun hcon => absurd hcon (by omega)) v hv w hw) hcap
    | succ b ih =>
        intro v hv w hw
        have hob := hout b ih
        have hcap : v.capacitySegment = w.capacitySegment := by
          have hb₁ : b + 1 < I₁.length := lt_length_of_getElem?_eq_some hv
          have hb₂ : b + 1 < I₂.length := lt_length_of_getElem?_eq_some hw
          rcases ht₁ : O₁[b]? with _ | t₁
          · exfalso; rw [List.getElem?_eq_none_iff] at ht₁; omega
          · rcases ht₂ : O₂[b]? with _ | t₂
            · exfalso; rw [List.getElem?_eq_none_iff] at ht₂; omega
            · have hteq := hob t₁ ht₁ t₂ ht₂
              rw [← honestScanPrefix_cap_link h₁ b t₁ ht₁ v hv,
                ← honestScanPrefix_cap_link h₂ b t₂ ht₂ w hw, hteq]
        refine canonicalState_ext (hrate (b + 1) ?_ v hv w hw) hcap
        intro _ t₁ ht₁ t₂ ht₂
        exact hob t₁ (by simpa using ht₁) t₂ (by simpa using ht₂)
  constructor
  · exact List.ext_getElem (by omega) fun b hb₁ hb₂ =>
      key b _ (List.getElem?_eq_getElem hb₁) _ (List.getElem?_eq_getElem hb₂)
  · exact List.ext_getElem (by omega) fun b hb₁ hb₂ =>
      hout b (key b) _ (List.getElem?_eq_getElem hb₁) _ (List.getElem?_eq_getElem hb₂)

/-- **State form.**  Two pinned chains of the same length end at the same state. -/
theorem state_eq_of_blockPinned
    (hE : ¬ E tr) (hsub : trΔ.IsSubsetOfQueryLog tr) (hh : HashLogFunctional tr)
    {stmt : StmtIn} {rem₁ rem₂ : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {s₁ s₂ : CanonicalSpongeState U}
    (h₁ : HonestScanPrefix trΔ stmt rem₁ s₁) (h₂ : HonestScanPrefix trΔ stmt rem₂ s₂)
    (hlen : rem₁.length = rem₂.length)
    (hpin : ∀ b : ℕ, BlockPinned (HonestScanPrefix.inputStates rem₁ s₁)
      (HonestScanPrefix.outputStates (U := U) rem₁) (HonestScanPrefix.inputStates rem₂ s₂)
      (HonestScanPrefix.outputStates (U := U) rem₂) b) :
    s₁ = s₂ := by
  obtain ⟨hin, -⟩ := chain_eq_of_blockPinned hE hsub hh h₁ h₂ hlen hpin
  have h : (HonestScanPrefix.inputStates rem₁ s₁)[rem₁.length]?
      = (HonestScanPrefix.inputStates rem₂ s₂)[rem₁.length]? := by rw [hin]
  rw [inputStates_getElem?_length, hlen, inputStates_getElem?_length] at h
  exact Option.some.inj h

/-! ## 4. Key determinacy

Two chains certified with the same output share their anchor statement and length, so pinned
blocks make them equal. -/

/-- Two chains that `BackTrack` certifies with the same output have every block pinned in the
sense of `BlockPinned`. -/
def ExtractionPinsBlocks (tr : QueryLog (duplexSpongeOracle StmtIn U))
    (trΔ : TraceNabla T_H T_P StmtIn U) (h_trΔ : trΔ.IsSubsetOfQueryLog tr)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) : Prop :=
  ∀ (s₁ s₂ : CanonicalSpongeState U) (d₁ d₂ : ℕ)
    (rem₁ rem₂ : List (CanonicalSpongeState U × CanonicalSpongeState U)),
    backTrack (δ := δ) (pSpec := pSpec) tr trΔ h_trΔ s₁ d₁ = .some out →
    backTrack (δ := δ) (pSpec := pSpec) tr trΔ h_trΔ s₂ d₂ = .some out →
    HonestScanPrefix trΔ out.stmt rem₁ s₁ → HonestScanPrefix trΔ out.stmt rem₂ s₂ →
    ∀ b : ℕ, BlockPinned (HonestScanPrefix.inputStates rem₁ s₁)
      (HonestScanPrefix.outputStates (U := U) rem₁) (HonestScanPrefix.inputStates rem₂ s₂)
      (HonestScanPrefix.outputStates (U := U) rem₂) b

/-- **KEY DETERMINACY.**  `BackTrack` is injective on its `.some` fibre: two
permutation queries that receive the same `BacktrackOutput` — hence the same `gᵢ`-query key — are
queries at the *same* permutation state. -/
theorem backTrack_some_state_unique
    (hE : ¬ E tr) (hh : HashLogFunctional tr)
    {h_trΔ : trΔ.IsSubsetOfQueryLog tr} {s₁ s₂ : CanonicalSpongeState U} {d₁ d₂ : ℕ}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (hpin : ExtractionPinsBlocks (δ := δ) (pSpec := pSpec) tr trΔ h_trΔ out)
    (h₁ : backTrack (δ := δ) (pSpec := pSpec) tr trΔ h_trΔ s₁ d₁ = .some out)
    (h₂ : backTrack (δ := δ) (pSpec := pSpec) tr trΔ h_trΔ s₂ d₂ = .some out) :
    s₁ = s₂ := by
  obtain ⟨rem₁, -, -, hchain₁, -, -, -, hfit₁, -, -, -, -⟩ :=
    Backtrack.backTrack_some_certificate h₁
  obtain ⟨rem₂, -, -, hchain₂, -, -, -, hfit₂, -, -, -, -⟩ :=
    Backtrack.backTrack_some_certificate h₂
  have hlen : rem₁.length = rem₂.length := by omega
  exact state_eq_of_blockPinned hE h_trΔ hh hchain₁ hchain₂ hlen
    (hpin s₁ s₂ d₁ d₂ rem₁ rem₂ h₁ h₂ hchain₁ hchain₂)

/-! ## 5. Chain positions

Positions of the chain's rate-unit list, read block by block. -/

section ChainPositions

omit [DecidableEq U] [SpongeUnit U] in
/-- Dropping `b` chain blocks drops `b · r` chain units. -/
theorem chainRateUnits_drop :
    ∀ (inputs : List (CanonicalSpongeState U)) (b : ℕ),
      chainRateUnits (inputs.drop b) = (chainRateUnits inputs).drop (b * (SpongeSize.R U)) := by
  intro inputs b
  induction b generalizing inputs with
  | zero => simp
  | succ b ih =>
      cases inputs with
      | nil => simp [chainRateUnits]
      | cons a rest =>
          simpa [chainRateUnits, Nat.succ_mul, Nat.add_comm, ← List.drop_drop] using
            ih rest

omit [DecidableEq U] [SpongeUnit U] in
/-- Block `b`'s rate segment is the `[b·r, (b+1)·r)` window of the chain's unit list. -/
theorem chainRateUnits_block :
    ∀ (inputs : List (CanonicalSpongeState U)) (b : ℕ) (s : CanonicalSpongeState U),
      inputs[b]? = some s →
      ((chainRateUnits inputs).drop (b * (SpongeSize.R U))).take (SpongeSize.R U)
        = s.rateSegment.toList := by
  intro inputs b s hs
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp hs
  rw [← chainRateUnits_drop, List.drop_eq_getElem_cons hb]
  simp only [chainRateUnits, List.flatMap_cons]
  exact List.take_left' (by simp)

omit [DecidableEq U] [SpongeUnit U] in
/-- Unit `u` of block `b` is unit `b · r + u` of the chain. -/
theorem chainRateUnits_getElem?_block (inputs : List (CanonicalSpongeState U)) (b u : ℕ)
    {s : CanonicalSpongeState U} (hs : inputs[b]? = some s) (hu : u < (SpongeSize.R U)) :
    (chainRateUnits inputs)[b * (SpongeSize.R U) + u]? = (s.rateSegment.toList)[u]? := by
  have h' := congrArg (fun l => l[u]?) (chainRateUnits_block inputs b s hs)
  simp only [List.getElem?_take, ite_eq_left hu, List.getElem?_drop] at h'
  exact h'

omit [DecidableEq U] [SpongeUnit U] in
/-- The round-`x` message window is the `[b·r + cA, b·r + cA + ℓ)` window of the chain's unit
list. -/
theorem chainProverMessageWindowUnits_eq (inputs : List (CanonicalSpongeState U)) (b cA len : ℕ) :
    chainProverMessageWindowUnits inputs b cA len
      = ((chainRateUnits inputs).drop (b * (SpongeSize.R U) + cA)).take len := by
  rw [chainProverMessageWindowUnits, chainUnitsFrom, chainRateUnits_drop, List.drop_drop]

omit [DecidableEq U] [SpongeUnit U] [SpongeSize U] in
/-- Two lists that agree on a window agree at each of its positions. -/
theorem getElem?_eq_of_window_eq {l₁ l₂ : List U} {start len u : ℕ}
    (h : (l₁.drop start).take len = (l₂.drop start).take len)
    (hu₁ : start ≤ u) (hu₂ : u < start + len) : l₁[u]? = l₂[u]? := by
  have h' := congrArg (fun l => l[u - start]?) h
  simp only [List.getElem?_take, ite_eq_left (show u - start < len by omega),
    List.getElem?_drop] at h'
  have hidx : start + (u - start) = u := by omega
  rwa [hidx] at h'

omit [DecidableEq U] [SpongeUnit U] [SpongeSize U] in
/-- …and, in particular, on a common prefix. -/
theorem getElem?_eq_of_take_eq {l₁ l₂ : List U} {len u : ℕ}
    (h : l₁.take len = l₂.take len) (hu : u < len) : l₁[u]? = l₂[u]? := by
  have h' := congrArg (fun l => l[u]?) h
  simp only [List.getElem?_take, ite_eq_left hu] at h'
  exact h'

omit [DecidableEq U] [SpongeUnit U] in
/-- Block-level agreement from position-level agreement. -/
theorem block_take_eq_of_getElem?_eq {inputs₁ inputs₂ : List (CanonicalSpongeState U)}
    {b c : ℕ} {s₁ s₂ : CanonicalSpongeState U}
    (h₁ : inputs₁[b]? = some s₁) (h₂ : inputs₂[b]? = some s₂) (hc : c ≤ (SpongeSize.R U))
    (hpos : ∀ u < c, (chainRateUnits inputs₁)[b * (SpongeSize.R U) + u]?
      = (chainRateUnits inputs₂)[b * (SpongeSize.R U) + u]?) :
    s₁.rateSegment.toList.take c = s₂.rateSegment.toList.take c := by
  refine List.ext_getElem? fun u => ?_
  by_cases hu : u < c
  · rw [List.getElem?_take, List.getElem?_take, ite_eq_left hu, ite_eq_left hu,
      ← chainRateUnits_getElem?_block inputs₁ b u h₁ (by omega),
      ← chainRateUnits_getElem?_block inputs₂ b u h₂ (by omega)]
    exact hpos u hu
  · rw [List.getElem?_take, List.getElem?_take, ite_eq_right hu, ite_eq_right hu]

end ChainPositions

/-! ## 6. One chain's certificate -/

section ChainCertificate

/-- Everything `backTrack … = .some out` says about the chain it reconstructed: exact-fit length,
salt, message windows, and the round checks. -/
theorem chain_certificate (hnd : NondegenerateRounds pSpec)
    {h_trΔ : trΔ.IsSubsetOfQueryLog tr} {s : CanonicalSpongeState U} {d : ℕ}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    (hbt : backTrack (δ := δ) (pSpec := pSpec) tr trΔ h_trΔ s d = .some out)
    (hchain : HonestScanPrefix trΔ out.stmt rem s) :
    rem.length + 1 = exactFitBlocks (U := U) (δ := δ) out.roundIdx ∧
    out.salt.toList = (chainRateUnits (HonestScanPrefix.inputStates rem s)).take δ ∧
    (∀ x : pSpec.ChallengeIdx, (x.1 : ℕ) ≤ (out.roundIdx.1 : ℕ) → ∀ j : pSpec.MessageIdx,
      lastProverMessageBefore? (pSpec := pSpec) x = some j →
        ∀ hlt : (j.1 : ℕ) < (out.roundIdx.1 : ℕ),
        (out.encodedProverMessages ⟨j, hlt⟩).toList
          = chainProverMessageWindowUnits (HonestScanPrefix.inputStates rem s)
              (blockOffset (U := U) (δ := δ) x) (roundProverMessageCursor (U := U) (δ := δ) x)
              (proverMessageSize j)) ∧
    (∀ x : pSpec.ChallengeIdx, (x.1 : ℕ) < (out.roundIdx.1 : ℕ) →
      RoundPassesThrough (δ := δ) (HonestScanPrefix.inputStates rem s)
        (HonestScanPrefix.outputStates (U := U) rem) x) ∧
    RoundExactFit (δ := δ) (HonestScanPrefix.inputStates rem s)
      (HonestScanPrefix.outputStates (U := U) rem) out.roundIdx := by
  obtain ⟨rem', pre, post, hchain', hfuel, hFresh, hNodup, hfit, hsalt, hsplit, hpre, hexact⟩ :=
    Backtrack.backTrack_some_certificate hbt
  obtain ⟨hrem, -⟩ := hchain'.unique hchain
  rw [hrem] at hfuel hFresh hNodup hfit hsalt hpre hexact
  -- Step 3's length side condition, read off the salt clause
  have hsaltLen : δ ≤ (rem.length + 1) * (SpongeSize.R U) := by
    have hlen : (out.salt.toList).length = δ := by simp
    rw [hsalt] at hlen
    simp only [List.length_take, chainRateUnits_length,
      HonestScanPrefix.inputStates_length] at hlen
    omega
  -- The coverage hypothesis, from strict alternation
  have hcover : ∀ j : pSpec.ProverMessageIdxBefore out.roundIdx.1.castSucc,
      ∃ x ∈ pre ++ [out.roundIdx], lastProverMessageBefore? (pSpec := pSpec) x = some j.1 := by
    intro j
    obtain ⟨x, hx, hjx⟩ :=
      proverMessagesCovered_of_nondegenerate hnd out.roundIdx j.1 (by simpa using j.2)
    exact ⟨x, KeyLemma.mem_pre_append_of_le hsplit hx, hjx⟩
  obtain ⟨out', hbt', hround', -, -, hmsg⟩ :=
    Backtrack.backTrack_eq_some_of_honestScanPrefix' h_trΔ hchain hfuel hFresh hNodup hsaltLen
      hsplit hcover hpre hexact
  have hout : out' = out := by
    rw [hbt] at hbt'
    exact (ExperimentOutput.some.injEq _ _ ▸ hbt').symm
  subst hout
  refine ⟨hfit.symm, hsalt, ?_, ?_, hexact⟩
  · intro x hx j hj hlt
    exact hmsg x (KeyLemma.mem_pre_append_of_le hsplit hx) j hj (by rw [hround']; exact hlt)
  · intro x hx
    refine hpre x ?_
    rcases List.mem_append.mp (KeyLemma.mem_pre_append_of_le hsplit (le_of_lt hx)) with h | h
    · exact h
    · simp only [List.mem_singleton] at h
      subst h
      omega

end ChainCertificate

/-! ## 7. Pinning as schedule arithmetic

`ExtractionPinsBlocks` follows from the fact, about `δ` and the protocol schedule alone, that the
extraction's checks tile the chain. -/

section Tiling

/-- Chain unit position `u` is pinned **absolutely**: it is a salt or reconstructed message-window
position ([CO25, §5.2 Steps 3 and 4(a)iii.A]), or a position of the chain's first block that the
zero-remainder check fixes to `0` ([CO25, §5.2 Step 4(a)iii.C] with `b = 0`). -/
def AbsolutePosition (δ : ℕ) (pSpec : ProtocolSpec n) [HasProverMessageSize pSpec]
    [HasVerifierMessageSize pSpec] (i : pSpec.ChallengeIdx) (u : ℕ) : Prop :=
  u < δ
  ∨ (∃ x : pSpec.ChallengeIdx, (x.1 : ℕ) ≤ (i.1 : ℕ) ∧ ∃ j : pSpec.MessageIdx,
      lastProverMessageBefore? (pSpec := pSpec) x = some j ∧ (j.1 : ℕ) < (i.1 : ℕ) ∧
      blockOffset (U := U) (δ := δ) x * (SpongeSize.R U) + roundProverMessageCursor (U := U)
        (δ := δ) x ≤ u ∧
      u < blockOffset (U := U) (δ := δ) x * (SpongeSize.R U) + roundProverMessageCursor (U := U)
        (δ := δ) x
          + proverMessageSize j)
  ∨ (∃ x : pSpec.ChallengeIdx, (x.1 : ℕ) ≤ (i.1 : ℕ) ∧
      roundHasAbsorbBoundary (pSpec := pSpec) x ∧ roundEndCursor (U := U) (δ := δ) x ≠
        (SpongeSize.R U) ∧
      roundEndBlock (U := U) (δ := δ) x = 0 ∧ roundEndCursor (U := U) (δ := δ) x ≤ u ∧ u <
        (SpongeSize.R U))

/-- Block `b`'s rate from position `c` on is **inherited** from the previous permutation output:
either as the Step 4(a).iii.B/C absorb remainder of a round ending in block `b`, or — with `c = 0`
— because block `b` sits strictly inside a verifier message squeeze (Step 4(a).iii.E). -/
def InheritedTail (δ : ℕ) (pSpec : ProtocolSpec n) [HasProverMessageSize pSpec]
    [HasVerifierMessageSize pSpec] (i : pSpec.ChallengeIdx) (b c : ℕ) : Prop :=
  (∃ x : pSpec.ChallengeIdx, (x.1 : ℕ) ≤ (i.1 : ℕ) ∧
      roundHasAbsorbBoundary (pSpec := pSpec) x ∧ roundEndCursor (U := U) (δ := δ) x ≠
        (SpongeSize.R U) ∧
      b = roundEndBlock (U := U) (δ := δ) x ∧ c = roundEndCursor (U := U) (δ := δ) x)
  ∨ (c = 0 ∧ ∃ x : pSpec.ChallengeIdx, (x.1 : ℕ) < (i.1 : ℕ) ∧
      ∃ k, k < roundSqueezeInnerCalls (U := U) (δ := δ) x ∧ b = roundEndBlock (U := U)
        (δ := δ) x + 1 + k)

/-- **The schedule tiles the chain.** Every block of an exact-fit chain for round `i` splits at
some `c ≤ r`: its rate positions below `c` are pinned absolutely, and from `c` on it repeats the
previous permutation output. -/
def SchedulePinsChain (δ : ℕ) (pSpec : ProtocolSpec n) [HasProverMessageSize pSpec]
    [HasVerifierMessageSize pSpec] (i : pSpec.ChallengeIdx) : Prop :=
  ∀ b < exactFitBlocks (U := U) (δ := δ) i, ∃ c ≤ (SpongeSize.R U),
    (∀ u, b * (SpongeSize.R U) ≤ u → u < b * (SpongeSize.R U) + c → AbsolutePosition
      (U := U) δ pSpec i u) ∧
    (c = (SpongeSize.R U) ∨ (0 < b ∧ InheritedTail (U := U) δ pSpec i b c))

omit [DecidableEq U] [SpongeUnit U] [SpongeSize U] in
/-- Two lists that agree from `start` on agree at each position from `start` on. -/
theorem getElem?_eq_of_drop_eq {l₁ l₂ : List U} {start u : ℕ}
    (h : l₁.drop start = l₂.drop start) (hu : start ≤ u) : l₁[u]? = l₂[u]? := by
  have h' := congrArg (fun l => l[u - start]?) h
  simp only [List.getElem?_drop] at h'
  have hidx : start + (u - start) = u := by omega
  rwa [hidx] at h'

/-- Under `NondegenerateRounds`, the schedule-tiling fact gives `ExtractionPinsBlocks`. -/
theorem extractionPinsBlocks_of_schedulePinsChain (hnd : NondegenerateRounds pSpec)
    (h_trΔ : trΔ.IsSubsetOfQueryLog tr)
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (hsched : SchedulePinsChain (U := U) δ pSpec out.roundIdx) :
    ExtractionPinsBlocks (δ := δ) (pSpec := pSpec) tr trΔ h_trΔ out := by
  intro s₁ s₂ d₁ d₂ rem₁ rem₂ hbt₁ hbt₂ hchain₁ hchain₂ b
  obtain ⟨hlen₁, hsalt₁, hmsg₁, hpre₁, hfit₁⟩ := chain_certificate hnd hbt₁ hchain₁
  obtain ⟨hlen₂, hsalt₂, hmsg₂, hpre₂, hfit₂⟩ := chain_certificate hnd hbt₂ hchain₂
  have hIlen₁ : (HonestScanPrefix.inputStates rem₁ s₁).length
      = exactFitBlocks (U := U) (δ := δ) out.roundIdx := by
    rw [HonestScanPrefix.inputStates_length]; omega
  have hIlen₂ : (HonestScanPrefix.inputStates rem₂ s₂).length
      = exactFitBlocks (U := U) (δ := δ) out.roundIdx := by
    rw [HonestScanPrefix.inputStates_length]; omega
  have hOlen₁ : (HonestScanPrefix.outputStates (U := U) rem₁).length + 1
      = exactFitBlocks (U := U) (δ := δ) out.roundIdx := by
    rw [HonestScanPrefix.outputStates_length]; omega
  have hOlen₂ : (HonestScanPrefix.outputStates (U := U) rem₂).length + 1
      = exactFitBlocks (U := U) (δ := δ) out.roundIdx := by
    rw [HonestScanPrefix.outputStates_length]; omega
  -- Absolutely pinned positions agree between the two chains.
  have habs : ∀ u, AbsolutePosition (U := U) δ pSpec out.roundIdx u →
      (chainRateUnits (HonestScanPrefix.inputStates rem₁ s₁))[u]?
        = (chainRateUnits (HonestScanPrefix.inputStates rem₂ s₂))[u]? := by
    intro u hu
    rcases hu with hu | ⟨x, hx, j, hj, hjlt, hu₁, hu₂⟩ | ⟨x, hx, hboundary, hcur, hb0, hu₁, hu₂⟩
    · exact getElem?_eq_of_take_eq (by rw [← hsalt₁, ← hsalt₂]) hu
    · have e₁ := hmsg₁ x hx j hj hjlt
      have e₂ := hmsg₂ x hx j hj hjlt
      rw [chainProverMessageWindowUnits_eq] at e₁ e₂
      exact getElem?_eq_of_window_eq (by rw [← e₁, ← e₂]) hu₁ hu₂
    · -- the zero-remainder tail of block `0`
      have hzero : ∀ (rem : List (CanonicalSpongeState U × CanonicalSpongeState U))
          (s : CanonicalSpongeState U),
          (∀ y : pSpec.ChallengeIdx, (y.1 : ℕ) < (out.roundIdx.1 : ℕ) →
            RoundPassesThrough (δ := δ) (HonestScanPrefix.inputStates rem s)
              (HonestScanPrefix.outputStates (U := U) rem) y) →
          RoundExactFit (δ := δ) (HonestScanPrefix.inputStates rem s)
            (HonestScanPrefix.outputStates (U := U) rem) out.roundIdx →
          ((HonestScanPrefix.inputStates rem s)[0]'(by simp)).rateSegment.toList.drop
              (roundEndCursor (U := U) (δ := δ) x)
            = List.replicate ((SpongeSize.R U) - roundEndCursor (U := U) (δ := δ) x) (0 : U) := by
        intro rem s hpre hfit
        have hgate : roundHasAbsorbBoundary (pSpec := pSpec) x ∧
            roundEndCursor (U := U) (δ := δ) x ≠ (SpongeSize.R U) := ⟨hboundary, hcur⟩
        rcases lt_or_eq_of_le hx with hlt | heq
        · rcases (hpre x hlt).zeroRemainder with hcon | h
          · exact absurd hgate hcon
          · exact h ⟨hb0, by simp⟩
        · have hxi : x = out.roundIdx := Subtype.ext (Fin.ext heq)
          subst hxi
          rcases hfit.zeroRemainder with hcon | h
          · exact absurd hgate hcon
          · exact h ⟨hb0, by simp⟩
      have z₁ := hzero rem₁ s₁ hpre₁ hfit₁
      have z₂ := hzero rem₂ s₂ hpre₂ hfit₂
      have hg₁ : (HonestScanPrefix.inputStates rem₁ s₁)[0]?
          = some ((HonestScanPrefix.inputStates rem₁ s₁)[0]'(by simp)) :=
        List.getElem?_eq_getElem (by simp)
      have hg₂ : (HonestScanPrefix.inputStates rem₂ s₂)[0]?
          = some ((HonestScanPrefix.inputStates rem₂ s₂)[0]'(by simp)) :=
        List.getElem?_eq_getElem (by simp)
      have hblock : (0 : ℕ) * (SpongeSize.R U) + u = u := by omega
      rw [← hblock, chainRateUnits_getElem?_block _ 0 u hg₁ hu₂,
        chainRateUnits_getElem?_block _ 0 u hg₂ hu₂]
      exact getElem?_eq_of_drop_eq (by rw [z₁, z₂]) hu₁
  -- The inherited tail of a block, for one chain.
  have hinh : ∀ (rem : List (CanonicalSpongeState U × CanonicalSpongeState U))
      (s : CanonicalSpongeState U) (c : ℕ),
      (HonestScanPrefix.inputStates rem s).length = exactFitBlocks (U := U) (δ := δ) out.roundIdx →
      (HonestScanPrefix.outputStates (U := U) rem).length + 1
        = exactFitBlocks (U := U) (δ := δ) out.roundIdx →
      (∀ y : pSpec.ChallengeIdx, (y.1 : ℕ) < (out.roundIdx.1 : ℕ) →
        RoundPassesThrough (δ := δ) (HonestScanPrefix.inputStates rem s)
          (HonestScanPrefix.outputStates (U := U) rem) y) →
      RoundExactFit (δ := δ) (HonestScanPrefix.inputStates rem s)
        (HonestScanPrefix.outputStates (U := U) rem) out.roundIdx →
      b < exactFitBlocks (U := U) (δ := δ) out.roundIdx → 0 < b →
      InheritedTail (U := U) δ pSpec out.roundIdx b c →
      ∀ sb ∈ (HonestScanPrefix.inputStates rem s)[b]?,
        ∀ tb ∈ (HonestScanPrefix.outputStates (U := U) rem)[b - 1]?,
          sb.rateSegment.toList.drop c = tb.rateSegment.toList.drop c := by
    intro rem s c hIlen hOlen hpre hfit hb hb0 hinh sb hsb tb htb
    have hbI : b < (HonestScanPrefix.inputStates rem s).length := by omega
    have hbO : b - 1 < (HonestScanPrefix.outputStates (U := U) rem).length := by omega
    have hsb' : sb = (HonestScanPrefix.inputStates rem s)[b]'hbI := by
      rw [List.getElem?_eq_getElem hbI] at hsb
      exact (Option.some.inj hsb).symm
    have htb' : tb = (HonestScanPrefix.outputStates (U := U) rem)[b - 1]'hbO := by
      rw [List.getElem?_eq_getElem hbO] at htb
      exact (Option.some.inj htb).symm
    subst hsb'
    subst htb'
    rcases hinh with ⟨x, hx, hboundary, hcur, hbx, hcx⟩ | ⟨hc0, x, hx, k, hk, hbx⟩
    · have hgate : roundHasAbsorbBoundary (pSpec := pSpec) x ∧
          roundEndCursor (U := U) (δ := δ) x ≠ (SpongeSize.R U) := ⟨hboundary, hcur⟩
      subst hbx
      subst hcx
      rcases lt_or_eq_of_le hx with hlt | heq
      · rcases (hpre x hlt).remainder with hcon | h
        · exact absurd hgate hcon
        · exact h hb0 hbI hbO
      · have hxi : x = out.roundIdx := Subtype.ext (Fin.ext heq)
        subst hxi
        rcases hfit.remainder with hcon | h
        · exact absurd hgate hcon
        · exact h hbI hbO
    · subst hc0
      obtain ⟨sOut, sIn, hOut, hIn, hrate⟩ := (hpre x hx).squeezeAgrees k hk
      have hidx₁ : roundEndBlock (U := U) (δ := δ) x + k = b - 1 := by omega
      have hidx₂ : roundEndBlock (U := U) (δ := δ) x + 1 + k = b := by omega
      rw [hidx₁, List.getElem?_eq_getElem hbO] at hOut
      rw [hidx₂, List.getElem?_eq_getElem hbI] at hIn
      rw [Option.some.inj hIn, Option.some.inj hOut, hrate]
  -- Assemble.
  by_cases hb : b < exactFitBlocks (U := U) (δ := δ) out.roundIdx
  · obtain ⟨c, hcR, habsc, hrest⟩ := hsched b hb
    have hs₁b : (HonestScanPrefix.inputStates rem₁ s₁)[b]?
        = some ((HonestScanPrefix.inputStates rem₁ s₁)[b]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    have hs₂b : (HonestScanPrefix.inputStates rem₂ s₂)[b]?
        = some ((HonestScanPrefix.inputStates rem₂ s₂)[b]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    refine ⟨c, ?_, ?_⟩
    · rw [hs₁b, hs₂b]
      simp only [Option.map_some, Option.some.injEq]
      refine block_take_eq_of_getElem?_eq hs₁b hs₂b hcR fun u hu => ?_
      exact habs _ (habsc (b * (SpongeSize.R U) + u) (by omega) (by omega))
    · rcases hrest with hcR' | ⟨hb0, hit⟩
      · exact Or.inl (le_of_eq hcR'.symm)
      · exact Or.inr ⟨hb0,
          hinh rem₁ s₁ c hIlen₁ hOlen₁ hpre₁ hfit₁ hb hb0 hit,
          hinh rem₂ s₂ c hIlen₂ hOlen₂ hpre₂ hfit₂ hb hb0 hit⟩
  · refine ⟨(SpongeSize.R U), ?_, Or.inl (le_refl _)⟩
    have h₁ : (HonestScanPrefix.inputStates rem₁ s₁)[b]? = none := by
      rw [List.getElem?_eq_none_iff]; omega
    have h₂ : (HonestScanPrefix.inputStates rem₂ s₂)[b]? = none := by
      rw [List.getElem?_eq_none_iff]; omega
    rw [h₁, h₂]

/-- **KEY DETERMINACY from schedule arithmetic.**  Under `NondegenerateRounds`, `¬E`, a functional
hash log, and the schedule-tiling fact, `BackTrack` is injective on its `.some` fibre. -/
theorem backTrack_some_state_unique_of_schedulePinsChain
    (hnd : NondegenerateRounds pSpec) (hE : ¬ E tr) (hh : HashLogFunctional tr)
    {h_trΔ : trΔ.IsSubsetOfQueryLog tr} {s₁ s₂ : CanonicalSpongeState U} {d₁ d₂ : ℕ}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (hsched : SchedulePinsChain (U := U) δ pSpec out.roundIdx)
    (h₁ : backTrack (δ := δ) (pSpec := pSpec) tr trΔ h_trΔ s₁ d₁ = .some out)
    (h₂ : backTrack (δ := δ) (pSpec := pSpec) tr trΔ h_trΔ s₂ d₂ = .some out) :
    s₁ = s₂ :=
  backTrack_some_state_unique hE hh
    (extractionPinsBlocks_of_schedulePinsChain hnd h_trΔ hsched) h₁ h₂

/-- **KEY DETERMINACY for the forward-first scan**, from schedule arithmetic. -/
theorem backTrackFwd_some_state_unique_of_schedulePinsChain
    (hnd : NondegenerateRounds pSpec) (hE : ¬ E tr) (hh : HashLogFunctional tr)
    {h_trΔ : trΔ.IsSubsetOfQueryLog tr} {s₁ s₂ : CanonicalSpongeState U} {d₁ d₂ : ℕ}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (hsched : SchedulePinsChain (U := U) δ pSpec out.roundIdx)
    (h₁ : backTrackFwd (δ := δ) (pSpec := pSpec) tr trΔ h_trΔ s₁ d₁ = .some out)
    (h₂ : backTrackFwd (δ := δ) (pSpec := pSpec) tr trΔ h_trΔ s₂ d₂ = .some out) :
    s₁ = s₂ := by
  rw [backTrackFwd] at h₁ h₂
  exact backTrack_some_state_unique_of_schedulePinsChain hnd hE hh hsched h₁ h₂

end Tiling

end KeyDeterminacy

end DuplexSpongeFS.Hyb0Hyb1
