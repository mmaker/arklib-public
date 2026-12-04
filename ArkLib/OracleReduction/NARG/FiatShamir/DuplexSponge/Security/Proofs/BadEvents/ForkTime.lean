/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.Core

/-!
# Fork and timing bad events [CO25, Lemmas 5.14 and 5.16]

[CO25, Definitions 5.13 and 5.15] (`E_fork`, `E_time` and their subcases) and proofs that
the fork and time events vanish whenever the trace-only event `E`
does not hold (`not_E_fork_of_not_E`, `not_E_time_of_not_E`).
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS

namespace BadEventDS
open DuplexSpongeFS.DSTraceStorage

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U]

variable (trace : QueryLog (duplexSpongeOracle StmtIn U)) (state : CanonicalSpongeState U)

/-! ## Fork-event definitions -/
section ForkEvent

/-- **[CO25, Definition 5.13, Eq. (41)]** `E_{fork,h}(tr, s)`: collision of two outputs of `h`.
Two backtrack sequences in `𝒮_BT(tr, s)` have distinct input statements `𝕩^{(1)} ≠ 𝕩^{(2)}` but
their first input states share the same capacity segment `s_{C,in,0}^{(1)} = s_{C,in,0}^{(2)}`. -/
def E_fork_h (S_BT : Backtrack.S_BT trace state) : Prop :=
  ∃ S₁ ∈ S_BT.seqFamily, ∃ S₂ ∈ S_BT.seqFamily,
    S₁.stmt ≠ S₂.stmt ∧
    (S₁.inputState[0]'(by
      have := S₁.inputState_length_eq_outputState_length_succ; omega)).capacitySegment =
    (S₂.inputState[0]'(by
      have := S₂.inputState_length_eq_outputState_length_succ; omega)).capacitySegment

/-- **[CO25, Definition 5.13, Eq. (42)]** `E_{fork,p}(tr, s)`: capacity-segment collision of two
outputs of `p`.  There exist `S^{(1)}, S^{(2)} ∈ 𝒮_BT(tr, s)` and indices
`ι_1 ∈ [0, m_1 - 1]`, `ι_2 ∈ [0, m_2 - 1]` with `s_{in,ι_1}^{(1)} ≠ s_{in,ι_2}^{(2)}` (full input
states differ) and `s_{C,out,ι_1}^{(1)} = s_{C,out,ι_2}^{(2)}` (output capacity segments
coincide). -/
def E_fork_p (S_BT : Backtrack.S_BT trace state) : Prop :=
  ∃ S₁ ∈ S_BT.seqFamily, ∃ S₂ ∈ S_BT.seqFamily,
  ∃ ι₁ : Fin S₁.outputState.length, ∃ ι₂ : Fin S₂.outputState.length,
    S₁.inputState[ι₁.val]'(by have := S₁.inputState_length_eq_outputState_length_succ; omega) ≠
    S₂.inputState[ι₂.val]'(by have := S₂.inputState_length_eq_outputState_length_succ; omega) ∧
    S₁.outputState[ι₁].capacitySegment = S₂.outputState[ι₂].capacitySegment

/-- **[CO25, Definition 5.13, Eq. (43)]** `E_{fork,h,p}(tr, s)`: collision of `h` with the output
capacity segment of a query to `p`.  There exist `S^{(1)}, S^{(2)} ∈ 𝒮_BT(tr, s)` and
`ι ∈ [m_2 - 1]` (paper notation: `{1, …, m₂ - 1}`) with
`s_{C,in,0}^{(1)} = s_{C,out,ι}^{(2)}`.

Note: `ι ≥ 1` is required by the paper — the `ι = 0` case cannot arise in the
exhaustiveness proof (Claim 5.19) because it would be handled by `E_fork_h` instead. -/
def E_fork_h_p (S_BT : Backtrack.S_BT trace state) : Prop :=
  ∃ S₁ ∈ S_BT.seqFamily, ∃ S₂ ∈ S_BT.seqFamily,
  ∃ ι : Fin S₂.outputState.length,
    0 < ι.val ∧ (S₁.inputState[0]'(by
      have := S₁.inputState_length_eq_outputState_length_succ; omega)).capacitySegment =
    S₂.outputState[ι].capacitySegment

/-- **[CO25, Definition 5.13]** `E_fork(tr, s)`: the backtrack family has multiple sequences.
`E_fork_h`, `E_fork_p`, and `E_fork_h_p` are the paper's unconsumed special cases
(Eqs. (41)–(43)); their exhaustiveness is not formalized here. -/
def E_fork (S_BT : Backtrack.S_BT trace state) : Prop :=
  S_BT.seqFamily.card > 1

omit [SpongeUnit U] in
/-- Equal indices select equal capacity segments. -/
private lemma inputCap_congr {l : List (CanonicalSpongeState U)} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i = j) :
    l[i].capacitySegment = l[j].capacitySegment := by
  subst hij; rfl

omit [SpongeUnit U] in
/-- Backward determinism (Lemma 5.14, Step 1): two backtrack sequences ending at the same state
agree on their input states counting from the end, as long as `¬ capacitySegmentDup`.  All steps
are forward (Lemma 5.12), so equal next-input forces equal output capacities (chain), hence equal
base representatives (B1), hence equal full predecessor states. -/
private lemma bt_seq_eq_of_le (h : ¬ E trace)
    {A B : Backtrack.BacktrackSequence trace state}
    (hmle : A.outputState.length ≤ B.outputState.length) : A = B := by
  classical
  let singletonFamily (seq : Backtrack.BacktrackSequence trace state) :
      Backtrack.S_BT trace state :=
    { seqFamily := {seq}
      maximality := by
        intro s hs s' hs' hne
        simp only [Finset.mem_singleton] at hs hs'
        exact (hne (hs.trans hs'.symm)).elim }
  have hdup : ¬ capacitySegmentDup trace := not_E_dup_of_not_E trace h
  have hAlen : A.inputState.length = A.outputState.length + 1 :=
    A.inputState_length_eq_outputState_length_succ
  have hBlen : B.inputState.length = B.outputState.length + 1 :=
    B.inputState_length_eq_outputState_length_succ
  -- Step 1: backward determinism on input states.
  have bdet : ∀ d, d ≤ A.outputState.length →
      A.inputState.get ⟨A.outputState.length - d, by omega⟩
        = B.inputState.get ⟨B.outputState.length - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      have hA0 : A.inputState.get ⟨A.outputState.length - 0, by omega⟩ = state := by
        have e1 : (⟨A.outputState.length - 0, by omega⟩ : Fin A.inputState.length)
                = ⟨A.inputState.length - 1, by omega⟩ := by rw [Fin.mk.injEq]; omega
        rw [e1, List.get_eq_getElem]
        exact A.last_inputState_eq_state
      have hB0 : B.inputState.get ⟨B.outputState.length - 0, by omega⟩ = state := by
        have e1 : (⟨B.outputState.length - 0, by omega⟩ : Fin B.inputState.length)
                = ⟨B.inputState.length - 1, by omega⟩ := by rw [Fin.mk.injEq]; omega
        rw [e1, List.get_eq_getElem]
        exact B.last_inputState_eq_state
      rw [hA0, hB0]
    | succ d ih =>
      intro hd
      have hIH := ih (by omega)
      rw [List.get_eq_getElem, List.get_eq_getElem] at hIH
      have hkA : A.outputState.length - (d + 1) < A.outputState.length := by omega
      have hkAi : A.outputState.length - (d + 1) < A.inputState.length := by omega
      have hkB : B.outputState.length - (d + 1) < B.outputState.length := by omega
      have hkBi : B.outputState.length - (d + 1) < B.inputState.length := by omega
      have hmemA := fwdStep_mem (trace := trace) (state := state) h
        (singletonFamily A) (Finset.mem_singleton_self A)
        (A.outputState.length - (d + 1)) hkA hkAi
      have hmemB := fwdStep_mem (trace := trace) (state := state) h
        (singletonFamily B) (Finset.mem_singleton_self B)
        (B.outputState.length - (d + 1)) hkB hkBi
      have chA : A.outputState[A.outputState.length - (d + 1)].capacitySegment
          = A.inputState[A.outputState.length - (d + 1) + 1].capacitySegment :=
        A.capacitySegment_output_eq_input ⟨A.outputState.length - (d + 1), hkA⟩
      have chB : B.outputState[B.outputState.length - (d + 1)].capacitySegment
          = B.inputState[B.outputState.length - (d + 1) + 1].capacitySegment :=
        B.capacitySegment_output_eq_input ⟨B.outputState.length - (d + 1), hkB⟩
      have hidxA : A.inputState[A.outputState.length - (d + 1) + 1].capacitySegment
          = A.inputState[A.outputState.length - d].capacitySegment :=
        inputCap_congr (by omega) (by omega) (by omega)
      have hidxB : B.inputState[B.outputState.length - (d + 1) + 1].capacitySegment
          = B.inputState[B.outputState.length - d].capacitySegment :=
        inputCap_congr (by omega) (by omega) (by omega)
      have hcapeq : answerCap (⟨.inr (.inl A.inputState[A.outputState.length - (d + 1)]),
            A.outputState[A.outputState.length - (d + 1)]⟩ :
            Sigma (duplexSpongeOracle StmtIn U))
          = answerCap (⟨.inr (.inl B.inputState[B.outputState.length - (d + 1)]),
            B.outputState[B.outputState.length - (d + 1)]⟩ :
            Sigma (duplexSpongeOracle StmtIn U)) := by
        change A.outputState[A.outputState.length - (d + 1)].capacitySegment
          = B.outputState[B.outputState.length - (d + 1)].capacitySegment
        rw [chA, chB, hidxA, hidxB]
        exact congrArg _ hIH
      have he := eq_of_answerCap_eq trace hdup hmemA hmemB hcapeq
      rw [List.get_eq_getElem, List.get_eq_getElem]
      exact (fwdEntry_inj he).1
  -- Step 2: equal lengths.
  have hmeq : A.outputState.length = B.outputState.length := by
    rcases eq_or_lt_of_le hmle with heq | hlt
    · exact heq
    · exfalso
      have hb := bdet A.outputState.length (le_refl _)
      rw [List.get_eq_getElem, List.get_eq_getElem] at hb
      have hposA : 0 < A.inputState.length := by omega
      have hmemH := hashAnchor_mem (trace := trace) (state := state) A hposA
      have hkB' : B.outputState.length - A.outputState.length - 1 < B.outputState.length := by omega
      have hkB'i : B.outputState.length - A.outputState.length - 1 < B.inputState.length := by omega
      have hmemS := fwdStep_mem (trace := trace) (state := state) h
        (singletonFamily B) (Finset.mem_singleton_self B)
        (B.outputState.length - A.outputState.length - 1) hkB' hkB'i
      have chB : B.outputState[B.outputState.length - A.outputState.length - 1].capacitySegment
          = B.inputState[B.outputState.length - A.outputState.length - 1 + 1].capacitySegment :=
        B.capacitySegment_output_eq_input ⟨_, hkB'⟩
      have hidxB : B.inputState[B.outputState.length - A.outputState.length - 1 + 1].capacitySegment
          = B.inputState[B.outputState.length - A.outputState.length].capacitySegment :=
        inputCap_congr (by omega) (by omega) (by omega)
      have hb0 : A.inputState[0]
          = B.inputState[B.outputState.length - A.outputState.length] := by
        simpa only [Nat.sub_self] using hb
      have hcapeq : answerCap (⟨.inl A.stmt, Vector.drop (A.inputState[0]'hposA) (SpongeSize.R U)⟩ :
            Sigma (duplexSpongeOracle StmtIn U))
          = answerCap (⟨.inr (.inl B.inputState[B.outputState.length - A.outputState.length - 1]),
            B.outputState[B.outputState.length - A.outputState.length - 1]⟩ :
            Sigma (duplexSpongeOracle StmtIn U)) := by
        change A.inputState[0].capacitySegment
          = B.outputState[B.outputState.length - A.outputState.length - 1].capacitySegment
        exact (congrArg (fun x => x.capacitySegment) hb0).trans
          (hidxB.symm.trans chB.symm)
      have he := eq_of_answerCap_eq trace hdup hmemH hmemS hcapeq
      have htag := congrArg Sigma.fst he
      simp at htag
  -- Step 3: input states coincide.
  have hin : A.inputState = B.inputState := by
    apply List.ext_getElem
    · rw [hAlen, hBlen, hmeq]
    · intro i h1 h2
      have hbd := bdet (A.outputState.length - i) (by omega)
      rw [List.get_eq_getElem, List.get_eq_getElem] at hbd
      calc A.inputState[i]
          = A.inputState[A.outputState.length - (A.outputState.length - i)] :=
            getElem_congr (c := A.inputState) rfl (by omega) h1
        _ = B.inputState[B.outputState.length - (A.outputState.length - i)] := hbd
        _ = B.inputState[i] := getElem_congr (c := B.inputState) rfl (by omega) (by omega)
  -- Step 4: statements coincide.
  have hstmt : A.stmt = B.stmt := by
    by_contra hne
    have hposA : 0 < A.inputState.length := by omega
    have hposB : 0 < B.inputState.length := by omega
    have hmemA := hashAnchor_mem (trace := trace) (state := state) A hposA
    have hmemB := hashAnchor_mem (trace := trace) (state := state) B hposB
    have hin0 : A.inputState[0]'hposA = B.inputState[0]'hposB :=
      List.getElem_of_eq hin hposA
    have hcapeq : answerCap (⟨.inl A.stmt, Vector.drop (A.inputState[0]'hposA) (SpongeSize.R U)⟩ :
          Sigma (duplexSpongeOracle StmtIn U))
        = answerCap ⟨.inl B.stmt, Vector.drop (B.inputState[0]'hposB) (SpongeSize.R U)⟩ := by
      change Vector.drop (A.inputState[0]'hposA) (SpongeSize.R U)
        = Vector.drop (B.inputState[0]'hposB) (SpongeSize.R U)
      exact congrArg (fun x => Vector.drop x (SpongeSize.R U)) hin0
    have he := eq_of_answerCap_eq trace hdup hmemA hmemB hcapeq
    have hquery := congrArg Sigma.fst he
    exact hne (Sum.inl.inj hquery)
  -- Step 5: output states coincide.
  have hout : A.outputState = B.outputState := by
    apply List.ext_getElem
    · rw [hmeq]
    · intro i h1 h2
      have hiAi : i < A.inputState.length := by omega
      have hiB : i < B.outputState.length := by omega
      have hiBi : i < B.inputState.length := by omega
      have hmemA := fwdStep_mem (trace := trace) (state := state) h
        (singletonFamily A) (Finset.mem_singleton_self A) i h1 hiAi
      have hmemB := fwdStep_mem (trace := trace) (state := state) h
        (singletonFamily B) (Finset.mem_singleton_self B) i hiB hiBi
      have chA : A.outputState[i].capacitySegment = A.inputState[i + 1].capacitySegment :=
        A.capacitySegment_output_eq_input ⟨i, h1⟩
      have chB : B.outputState[i].capacitySegment = B.inputState[i + 1].capacitySegment :=
        B.capacitySegment_output_eq_input ⟨i, hiB⟩
      have hcapeq : answerCap (⟨.inr (.inl A.inputState[i]), A.outputState[i]⟩ :
            Sigma (duplexSpongeOracle StmtIn U))
          = answerCap (⟨.inr (.inl B.inputState[i]), B.outputState[i]⟩ :
            Sigma (duplexSpongeOracle StmtIn U)) := by
        change A.outputState[i].capacitySegment = B.outputState[i].capacitySegment
        rw [chA, chB]
        exact congrArg (fun x => x.capacitySegment)
          (List.getElem_of_eq hin (i := i + 1) (by omega))
      have he := eq_of_answerCap_eq trace hdup hmemA hmemB hcapeq
      exact (fwdEntry_inj he).2
  exact Backtrack.BacktrackSequence.ext hstmt hin hout

omit [SpongeUnit U] in
/-- **[CO25, Lemma 5.14, chain uniqueness]** On a good trace, any two completed chains
ending at the same state coincide. The proof does not require a supplied maximal family:
its forward-edge arguments apply to each chain's singleton family. -/
lemma backtrackSequence_eq_of_not_E (h : ¬ E trace)
    (A B : Backtrack.BacktrackSequence trace state) : A = B := by
  rcases le_total A.outputState.length B.outputState.length with hle | hle
  · exact bt_seq_eq_of_le trace state h hle
  · exact (bt_seq_eq_of_le trace state h hle).symm

omit [SpongeUnit U] in
/-- **[CO25, Lemma 5.14]** If `E(tr) = 0` then `E_fork(tr, s) = 0`. -/
lemma not_E_fork_of_not_E (h : ¬ E trace)
    (S_BT : Backtrack.S_BT trace state) :
    ¬ E_fork trace state S_BT := by
  rw [E_fork, not_lt, Finset.card_le_one]
  intro A _ B _
  exact backtrackSequence_eq_of_not_E trace state h A B

end ForkEvent

/-! ## Lemma 5.16 -/
section TimeEvent

/-- **[CO25, Definition 5.15, Eq. (44)]** `E_{time,h}(tr, s)`: the query to `h` is out of order.
There exists `J^{(k)} = (j_h^{(k)}, j_0^{(k)}, …, j_{m_k}^{(k)}) ∈ 𝒥_BT(tr, s)` with
`j_h^{(k)} > j_0^{(k)}`. -/
def E_time_h (S_BT : Backtrack.S_BT trace state) : Prop :=
  ∃ p ∈ Backtrack.J_BT S_BT,
    p.2.1.val > (p.2.2 ⟨0, by
      have := p.1.inputState_length_eq_outputState_length_succ; omega⟩).val

/-- **[CO25, Definition 5.15, Eq. (45)]** `E_{time,p}(tr, s)`: a query to `p` is out of order.
There exists `J^{(k)} ∈ 𝒥_BT(tr, s)` and `ι ∈ [m_k - 1]` (paper notation: `{1, …, m_k - 1}`)
with `j_{ι-1}^{(k)} > j_ι^{(k)}`, i.e. some consecutive pair of permutation-step `j`-indices is
out of order.  In 0-based indexing this checks `j_ι > j_{ι+1}` for `ι ∈ {0, …, m_k - 2}`. -/
def E_time_p (S_BT : Backtrack.S_BT trace state) : Prop :=
  ∃ p ∈ Backtrack.J_BT S_BT,
  ∃ ι : Fin p.1.outputState.length,
    ι.val + 1 < p.1.outputState.length ∧
    (p.2.2 ⟨ι.val, by
      have := p.1.inputState_length_eq_outputState_length_succ
      have := ι.isLt; omega⟩).val >
    (p.2.2 ⟨ι.val + 1, by
      have := p.1.inputState_length_eq_outputState_length_succ
      have := ι.isLt; omega⟩).val

/-- **[CO25, Definition 5.15]** `E_time(tr, s)` -/
def E_time (S_BT : Backtrack.S_BT trace state) : Prop :=
  E_time_h trace state S_BT ∨ E_time_p trace state S_BT

omit [SpongeUnit U] in
/-- Absence of the time event orders adjacent permutation occurrences in each supplied chain.
This exposes the chronological consequence independently of the proof that `¬ E` implies it. -/
private lemma permutationIndex_le_of_not_E_time
    (family : Backtrack.S_BT trace state) (htime : ¬ E_time trace state family)
    (seq : Backtrack.BacktrackSequence trace state) (hseq : seq ∈ family.seqFamily)
    (i : Fin seq.outputState.length) (hi : i.val + 1 < seq.outputState.length) :
    ((Backtrack.BacktrackSequence.Index trace state seq).2
      ⟨i.val, by have := seq.inputState_length_eq_outputState_length_succ; omega⟩).val ≤
    ((Backtrack.BacktrackSequence.Index trace state seq).2
      ⟨i.val + 1, by have := seq.inputState_length_eq_outputState_length_succ; omega⟩).val := by
  classical
  apply Nat.le_of_not_gt
  intro hgt
  apply htime
  right
  refine ⟨⟨seq, Backtrack.BacktrackSequence.Index trace state seq⟩, ?_, i, hi, hgt⟩
  exact Finset.mem_image.mpr ⟨seq, hseq, rfl⟩

omit [SpongeUnit U] in
/-- Every earlier permutation occurrence precedes every later one when the time event is absent.
The terminal sentinel is excluded: it denotes the whole trace length, not a recorded query. -/
private lemma permutationIndices_monotone_of_not_E_time
    (family : Backtrack.S_BT trace state) (htime : ¬ E_time trace state family)
    (seq : Backtrack.BacktrackSequence trace state) (hseq : seq ∈ family.seqFamily) :
    Monotone (fun i : Fin seq.outputState.length =>
      ((Backtrack.BacktrackSequence.Index trace state seq).2
        ⟨i.val, by have := seq.inputState_length_eq_outputState_length_succ; omega⟩).val) := by
  intro i j hij
  have step (k : ℕ) (hik : i.val ≤ k) (hk : k < seq.outputState.length) :
      ((Backtrack.BacktrackSequence.Index trace state seq).2
        ⟨i.val, by have := seq.inputState_length_eq_outputState_length_succ; omega⟩).val ≤
      ((Backtrack.BacktrackSequence.Index trace state seq).2
        ⟨k, by have := seq.inputState_length_eq_outputState_length_succ; omega⟩).val := by
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ k hik ih =>
      exact (ih (by omega)).trans
        (permutationIndex_le_of_not_E_time trace state family htime seq hseq ⟨k, by omega⟩ hk)
  exact step j.val hij j.isLt

omit [SpongeUnit U] in
/-- The hash anchor precedes the first recorded permutation occurrence (or the terminal
sentinel for an empty chain) whenever the time event is absent. -/
private lemma hashIndex_le_of_not_E_time
    (family : Backtrack.S_BT trace state) (htime : ¬ E_time trace state family)
    (seq : Backtrack.BacktrackSequence trace state) (hseq : seq ∈ family.seqFamily) :
    (Backtrack.BacktrackSequence.Index trace state seq).1.val ≤
    ((Backtrack.BacktrackSequence.Index trace state seq).2
      ⟨0, by have := seq.inputState_length_eq_outputState_length_succ; omega⟩).val := by
  classical
  apply Nat.le_of_not_gt
  intro hgt
  apply htime
  left
  refine ⟨⟨seq, Backtrack.BacktrackSequence.Index trace state seq⟩, ?_, hgt⟩
  exact Finset.mem_image.mpr ⟨seq, hseq, rfl⟩

omit [SpongeUnit U] in
/-- A nonempty chain is confined to a prefix once its last recorded permutation occurrence
is in that prefix and the time event is absent. The bound concerns recorded occurrences;
the terminal sentinel is deliberately not included. -/
private lemma indices_lt_of_not_E_time
    (family : Backtrack.S_BT trace state) (htime : ¬ E_time trace state family)
    (seq : Backtrack.BacktrackSequence trace state) (hseq : seq ∈ family.seqFamily)
    (hne : 0 < seq.outputState.length) {boundary : ℕ}
    (hlast : ((Backtrack.BacktrackSequence.Index trace state seq).2
      ⟨seq.outputState.length - 1, by
        have := seq.inputState_length_eq_outputState_length_succ; omega⟩).val < boundary) :
    (Backtrack.BacktrackSequence.Index trace state seq).1.val < boundary ∧
    ∀ i : Fin seq.outputState.length,
      ((Backtrack.BacktrackSequence.Index trace state seq).2
        ⟨i.val, by have := seq.inputState_length_eq_outputState_length_succ; omega⟩).val
          < boundary := by
  have hsteps (i : Fin seq.outputState.length) :
      ((Backtrack.BacktrackSequence.Index trace state seq).2
        ⟨i.val, by have := seq.inputState_length_eq_outputState_length_succ; omega⟩).val
          < boundary :=
    lt_of_le_of_lt
      (permutationIndices_monotone_of_not_E_time trace state family htime seq hseq
        (show i ≤ (⟨seq.outputState.length - 1, by omega⟩ : Fin seq.outputState.length) from
          by simp only [Fin.le_iff_val_le_val]; omega)) hlast
  exact ⟨lt_of_le_of_lt (hashIndex_le_of_not_E_time trace state family htime seq hseq)
    (hsteps ⟨0, hne⟩), hsteps⟩

omit [SpongeUnit U] in
/-- A nonempty chain whose last occurrence precedes the boundary already has all its
oracle entries in that prefix. This is the chain-level confinement used by the paper's timing
argument; a bound on the last occurrence is still required. -/
private lemma entries_mem_take_of_not_E_time
    (family : Backtrack.S_BT trace state) (htime : ¬ E_time trace state family)
    (seq : Backtrack.BacktrackSequence trace state) (hseq : seq ∈ family.seqFamily)
    (hne : 0 < seq.outputState.length) {boundary : ℕ}
    (hlast : ((Backtrack.BacktrackSequence.Index trace state seq).2
      ⟨seq.outputState.length - 1, by
        have := seq.inputState_length_eq_outputState_length_succ; omega⟩).val < boundary) :
    (⟨.inl seq.stmt, Vector.drop (seq.inputState[0]'(by
        have := seq.inputState_length_eq_outputState_length_succ; omega)) (SpongeSize.R U)⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ trace.take boundary ∧
    ∀ i : Fin seq.outputState.length,
      (⟨.inr (.inl (seq.inputState[i.val]'(by
          have := seq.inputState_length_eq_outputState_length_succ; omega))),
        seq.outputState[i.val]⟩ :
        Sigma (duplexSpongeOracle StmtIn U)) ∈ trace.take boundary ∨
      (⟨.inr (.inr seq.outputState[i.val]), (seq.inputState[i.val]'(by
          have := seq.inputState_length_eq_outputState_length_succ; omega))⟩ :
        Sigma (duplexSpongeOracle StmtIn U)) ∈ trace.take boundary := by
  obtain ⟨hhash, hsteps⟩ := indices_lt_of_not_E_time trace state family htime seq hseq hne hlast
  constructor
  · apply List.mem_of_getElem?
    rw [List.getElem?_take_of_lt hhash]
    rw [List.getElem?_eq_getElem (Backtrack.BacktrackSequence.Index trace state seq).1.isLt]
    exact congrArg some (seq.Index_fst_get (by
      have := seq.inputState_length_eq_outputState_length_succ; omega))
  · intro i
    have hi : i.val < seq.inputState.length := by
      have := seq.inputState_length_eq_outputState_length_succ; omega
    rcases seq.Index_snd_getElem? i hi with h | h
    · exact Or.inl (List.mem_of_getElem? ((List.getElem?_take_of_lt (hsteps i)).trans h))
    · exact Or.inr (List.mem_of_getElem? ((List.getElem?_take_of_lt (hsteps i)).trans h))

omit [SpongeUnit U] in
/-- **[CO25, Lemma 5.16]** If `E(tr) = 0` then `E_time(tr, s) = 0`.

Patch §5.4: by Lemma 5.12 every step is forward (`p`), so each index points at a base `p` entry and
the hash index at a base `h` entry, in trace order = base order.  An out-of-order pair would make a
*later* base entry's answer capacity equal an *earlier* base entry's query capacity (via the chain
condition / hash anchor), contradicting (B2). -/
lemma not_E_time_of_not_E (h : ¬ E trace)
    (S_BT : Backtrack.S_BT trace state) :
    ¬ E_time trace state S_BT := by
  classical
  have hdup : ¬ capacitySegmentDup trace := not_E_dup_of_not_E trace h
  rintro (htime | htime)
  · -- `E_time_h`: the hash query `j_h` is later than the step-0 query `j_0`.
    obtain ⟨p, hp, hgt⟩ := htime
    obtain ⟨seq, hseq, rfl⟩ := Finset.mem_image.mp hp
    have hpos : 0 < seq.inputState.length := by
      have := seq.inputState_length_eq_outputState_length_succ; omega
    by_cases h0 : 0 < seq.outputState.length
    · -- Step 0 exists; collide its query capacity with the hash anchor's answer capacity.
      obtain ⟨i0, hi0val, hi0eq⟩ :=
        fwdStep_base (trace := trace) (state := state) h S_BT hseq 0 h0 hpos
      obtain ⟨iH, hiHval, hiHeq⟩ := hashAnchor_base (trace := trace) (state := state) seq hpos
      have hij : i0 ≤ iH := by
        have h1 : i0.val ≤ iH.val := by
          rw [hi0val, hiHval]; exact getBaseTrace_take_length_mono trace (le_of_lt hgt)
        exact h1
      refine answerCap_ne_queryCap_le trace hdup hij
        (c := seq.inputState[0].capacitySegment) ?_ ?_
      · rw [hi0eq]; rfl
      · rw [hiHeq]
        rfl
    · -- No steps: `j_0 = |trace|`, but `j_h < |trace|`, so `j_h > j_0` is impossible.
      exfalso
      rw [Backtrack.BacktrackSequence.Index_snd_eq_length seq (by omega) hpos] at hgt
      exact absurd hgt
        (by have := (Backtrack.BacktrackSequence.Index trace state seq).1.isLt; omega)
  · -- `E_time_p`: step `ι` query is later than step `ι+1` query.
    obtain ⟨p, hp, ι, hι1, hgt⟩ := htime
    obtain ⟨seq, hseq, rfl⟩ := Finset.mem_image.mp hp
    have hlen : seq.inputState.length = seq.outputState.length + 1 :=
      seq.inputState_length_eq_outputState_length_succ
    have hιlt : ι.val < seq.outputState.length := ι.isLt
    have hι1' : ι.val + 1 < seq.outputState.length := hι1
    have hkiι : ι.val < seq.inputState.length := by omega
    have hkiι1 : ι.val + 1 < seq.inputState.length := by omega
    obtain ⟨iIdx, hival, hieq⟩ :=
      fwdStep_base (trace := trace) (state := state) h S_BT hseq (ι.val + 1) hι1' hkiι1
    obtain ⟨jIdx, hjval, hjeq⟩ :=
      fwdStep_base (trace := trace) (state := state) h S_BT hseq ι.val hιlt hkiι
    have hij : iIdx ≤ jIdx := by
      have h1 : iIdx.val ≤ jIdx.val := by
        rw [hival, hjval]; exact getBaseTrace_take_length_mono trace (le_of_lt hgt)
      exact h1
    refine answerCap_ne_queryCap_le trace hdup hij
      (c := seq.inputState[ι.val + 1].capacitySegment) ?_ ?_
    · rw [hieq]; rfl
    · rw [hjeq]; simp only [answerCap]
      exact seq.capacitySegment_output_eq_input ⟨ι.val, hιlt⟩

omit [SpongeUnit U] in
/-- A nonempty backtracking chain under the global good event restricts to any prefix containing
its last permutation occurrence. Its statement and state lists are unchanged. A singleton
family suffices to apply the paper's timing lemma; no exhaustive family is assumed. -/
lemma exists_prefix_sequence_of_not_E (hgood : ¬ E trace)
    (seq : Backtrack.BacktrackSequence trace state)
    (hne : 0 < seq.outputState.length) {boundary : ℕ}
    (hlast : ((Backtrack.BacktrackSequence.Index trace state seq).2
      ⟨seq.outputState.length - 1, by
        have := seq.inputState_length_eq_outputState_length_succ; omega⟩).val < boundary) :
    ∃ prefixSeq : Backtrack.BacktrackSequence (trace.take boundary) state,
      prefixSeq.stmt = seq.stmt ∧ prefixSeq.inputState = seq.inputState ∧
      prefixSeq.outputState = seq.outputState := by
  classical
  let family : Backtrack.S_BT trace state :=
    { seqFamily := {seq}
      maximality := by
        intro s hs s' hs' hne
        simp only [Finset.mem_singleton] at hs hs'
        exact (hne (hs.trans hs'.symm)).elim }
  have hmem : seq ∈ family.seqFamily := Finset.mem_singleton_self seq
  obtain ⟨hh, hp⟩ := entries_mem_take_of_not_E_time trace state family
    (not_E_time_of_not_E trace state hgood family) seq hmem hne hlast
  exact ⟨{ seq with hash_in_trace := hh, permute_or_inv_in_trace := hp }, rfl, rfl, rfl⟩

end TimeEvent

end BadEventDS

end DuplexSpongeFS
