/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.SaltForest
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.SaltAbsorption
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Permutation.Conditioning

/-!
# Capacity invariants for the normal/programming schedule

After a fresh answer, the current sponge capacity is absent from all recorded input capacities.
It is not absent from all endpoints: it is the capacity of the latest recorded output.
Capacity-preserving overwrites and cursor changes preserve this input-capacity invariant.
Each next answer whose capacity avoids old endpoints and its own input re-establishes it.
This suffices for both the normal and programming guards of the dual-table construction.

Before the first programming call, normal queries can replay the original prefix. Either all
such queries remain in that prefix, or the first fresh normal answer establishes the invariant
above. Consequently, first-program-input avoidance of the original prefix suffices in both cases.
Capacity freshness is a sufficient condition for full-state freshness, not an equivalence.

The operation-level theorems concern honest absorption and squeezing. Arbitrary adversarial
queries need not preserve the sponge capacity chain; their continuation is a separate obligation.
-/

@[expose] public section

namespace DuplexSpongeFS.ZeroKnowledge.ProgrammingFreshness

open OracleComp OracleSpec
open SaltForest CapacityExposure PermutationConditioning DualTable

variable {S C : Type}

/-- The current capacity has not yet been used as an input capacity. It may equal an already
exposed output capacity, as it normally does immediately after a permutation call. -/
def InputCapacityFresh (trace : List (S × S)) (capacity : S → C) (current : S) : Prop :=
  ∀ edge ∈ trace, capacity current ≠ capacity edge.1

/-- Capacity-only changes of representation preserve input freshness. -/
theorem InputCapacityFresh.of_capacity_eq
    {trace : List (S × S)} {capacity : S → C} {current next : S}
    (h : InputCapacityFresh trace capacity current) (hCap : capacity next = capacity current) :
    InputCapacityFresh trace capacity next := by
  intro edge hMem
  rw [hCap]
  exact h edge hMem

/-- Capacity freshness implies the exact full-state unused-input condition. -/
theorem InputCapacityFresh.unusedInputs
    {trace : List (S × S)} {capacity : S → C} {current : S}
    (h : InputCapacityFresh trace capacity current) :
    ∀ edge ∈ trace, current ≠ edge.1 := by
  intro edge hMem hEq
  exact h edge hMem (congrArg capacity hEq)

/-- A new answer capacity is a fresh input capacity even after recording its edge. The new
trace may reorder old entries, so this applies to either of the two table-update orders. -/
theorem inputCapacityFresh_after_insert
    {trace newTrace : List (S × S)} {capacity : S → C} {input output : S}
    (hSubset : newTrace ⊆ (input, output) :: trace)
    (hNe : capacity input ≠ capacity output)
    (hFresh : CapacityFresh trace capacity (capacity output)) :
    InputCapacityFresh newTrace capacity output := by
  intro edge hMem
  rcases List.mem_cons.mp (hSubset hMem) with rfl | hOld
  · exact hNe.symm
  · exact (hFresh edge hOld).1.symm

/-- The established invariant after the first fresh answer or programming call. -/
structure Invariant (original programmed : List (S × S)) (capacity : S → C) (current : S) :
    Prop where
  freshProgram : FreshProgram original programmed
  inputFresh : InputCapacityFresh (original ++ programmed) capacity current

/-- In particular, rate overwrites between calls do not affect the established invariant. -/
theorem Invariant.of_capacity_eq
    {original programmed : List (S × S)} {capacity : S → C} {current next : S}
    (h : Invariant original programmed capacity current)
    (hCap : capacity next = capacity current) : Invariant original programmed capacity next :=
  ⟨h.freshProgram, h.inputFresh.of_capacity_eq hCap⟩

/-- The two full-state guard conditions follow from a fresh current input capacity and a
fresh answer capacity. This permits cross-side equalities with old outputs. -/
theorem normalSafe_of_capacity_fresh
    {trace : List (S × S)} {capacity : S → C} {input output : S}
    (hInput : InputCapacityFresh trace capacity input)
    (hOutput : CapacityFresh trace capacity (capacity output)) :
    NormalSafe trace (input, output) := by
  refine ⟨hInput.unusedInputs, ?_⟩
  intro edge hMem hEq
  exact (hOutput edge hMem).2 (congrArg capacity hEq.symm)

section FreshSteps

variable [DecidableEq C]

/-- A normal absorption call is safe for the programming table, and its fresh answer
preserves the invariant for the next permutation state. -/
theorem Invariant.record_normal
    {original programmed : List (S × S)} {capacity : S → C} {input output : S}
    (h : Invariant original programmed capacity input)
    (hOutput : capacity output ∉ forbiddenCapacities (original ++ programmed) capacity input) :
    NormalSafe programmed (input, output) ∧
      Invariant (original ++ [(input, output)]) programmed capacity output := by
  obtain ⟨hNe, hFresh⟩ := notMem_forbiddenCapacities_iff.mp hOutput
  have hSafeAll := normalSafe_of_capacity_fresh h.inputFresh hFresh
  have hSafe : NormalSafe programmed (input, output) :=
    ⟨fun edge hMem => hSafeAll.1 edge (List.mem_append_right _ hMem),
      fun edge hMem => hSafeAll.2 edge (List.mem_append_right _ hMem)⟩
  refine ⟨hSafe, fresh_program_record_normal _ _ _ h.freshProgram hSafe, ?_⟩
  apply inputCapacityFresh_after_insert (trace := original ++ programmed) _ hNe hFresh
  intro edge hMem
  simp only [List.mem_append, List.mem_cons] at hMem ⊢
  aesop

/-- A special squeezing call has a fresh source and target for the combined table, and
recording it preserves the invariant. This is the stronger guard used by killed programming. -/
theorem Invariant.record_special
    {original programmed : List (S × S)} {capacity : S → C} {input output : S}
    (h : Invariant original programmed capacity input)
    (hOutput : capacity output ∉ forbiddenCapacities (original ++ programmed) capacity input) :
    NormalSafe (original ++ programmed) (input, output) ∧
      Invariant original (programmed ++ [(input, output)]) capacity output := by
  obtain ⟨hNe, hFresh⟩ := notMem_forbiddenCapacities_iff.mp hOutput
  have hSafe := normalSafe_of_capacity_fresh h.inputFresh hFresh
  refine ⟨hSafe, fresh_program_append original programmed h.freshProgram
    ⟨input, hSafe.1⟩ ⟨output, hSafe.2⟩, ?_⟩
  apply inputCapacityFresh_after_insert (trace := original ++ programmed) _ hNe hFresh
  intro edge hMem
  simp only [List.mem_append, List.mem_cons] at hMem ⊢
  aesop

end FreshSteps

/-- Before the first special call, either only original-prefix entries have been replayed,
or a fresh normal answer has already established input-capacity freshness. -/
def WarmupInvariant (prefixTrace original : List (S × S)) (capacity : S → C) (current : S) : Prop :=
  original ⊆ prefixTrace ∨ InputCapacityFresh original capacity current

/-- Salt absorption starts in the replay branch, regardless of its hash-root capacity. -/
theorem warmup_initial (prefixTrace : List (S × S)) (capacity : S → C) (current : S) :
    WarmupInvariant prefixTrace prefixTrace capacity current := Or.inl (fun _ h => h)

/-- Arbitrary capacity-preserving edits also preserve the warmup dichotomy. -/
theorem WarmupInvariant.of_capacity_eq
    {prefixTrace original : List (S × S)} {capacity : S → C} {current next : S}
    (h : WarmupInvariant prefixTrace original capacity current)
    (hCap : capacity next = capacity current) :
    WarmupInvariant prefixTrace original capacity next :=
  h.imp id (fun hFresh => hFresh.of_capacity_eq hCap)

/-- Replaying a recorded normal answer is allowed before programming starts. If the fresh
input branch had already been reached, such a replay would be impossible. -/
theorem WarmupInvariant.record_known
    {prefixTrace original : List (S × S)} {capacity : S → C} {input output : S}
    (h : WarmupInvariant prefixTrace original capacity input)
    (hKnown : (input, output) ∈ original) :
    WarmupInvariant prefixTrace (original ++ [(input, output)]) capacity output := by
  rcases h with hPrefix | hFresh
  · left
    simpa [List.append_subset] using
      And.intro hPrefix (hPrefix hKnown)
  · exact (hFresh (input, output) hKnown rfl).elim

section FirstSpecial

variable [DecidableEq C]

/-- The first fresh normal answer exits the prefix-replay phase. No capacity restriction is
placed on the preceding state, which may still lie within the adversarial prefix. -/
theorem WarmupInvariant.record_fresh
    {prefixTrace original : List (S × S)} {capacity : S → C} {input output : S}
    (hOutput : capacity output ∉ forbiddenCapacities original capacity input) :
    WarmupInvariant prefixTrace (original ++ [(input, output)]) capacity output := by
  obtain ⟨hNe, hFresh⟩ := notMem_forbiddenCapacities_iff.mp hOutput
  right
  apply inputCapacityFresh_after_insert (trace := original) _ hNe hFresh
  intro edge hMem
  simpa [or_comm] using hMem

/-- Exhaustive warmup branch rule: an original-permutation query either replays a recorded
edge or exposes an answer satisfying the fresh-capacity condition. -/
theorem WarmupInvariant.record_normal
    {prefixTrace original : List (S × S)} {capacity : S → C} {input output : S}
    (h : WarmupInvariant prefixTrace original capacity input)
    (hAnswer : (input, output) ∈ original ∨
      capacity output ∉ forbiddenCapacities original capacity input) :
    WarmupInvariant prefixTrace (original ++ [(input, output)]) capacity output :=
  hAnswer.elim h.record_known WarmupInvariant.record_fresh

omit [DecidableEq C] in
/-- Avoidance of the original prefix at the first special input implies avoidance of the
enlarged original table. Repeated prefix traversal does not require a stronger salt event. -/
theorem WarmupInvariant.first_input_unused
    {prefixTrace original : List (S × S)} {capacity : S → C} {input : S}
    (h : WarmupInvariant prefixTrace original capacity input)
    (hAvoid : ∀ edge ∈ prefixTrace, input ≠ edge.1) : ∀ edge ∈ original, input ≠ edge.1 := by
  rcases h with hPrefix | hFresh
  · exact fun edge hMem => hAvoid edge (hPrefix hMem)
  · exact hFresh.unusedInputs

/-- The first programming call establishes `FreshProgram` and the permanent input-capacity
invariant from the salt-avoidance event and a fresh answer capacity. -/
theorem WarmupInvariant.first_special
    {prefixTrace original : List (S × S)} {capacity : S → C} {input output : S}
    (h : WarmupInvariant prefixTrace original capacity input)
    (hAvoid : ∀ edge ∈ prefixTrace, input ≠ edge.1)
    (hOutput : capacity output ∉ forbiddenCapacities original capacity input) :
    NormalSafe original (input, output) ∧ Invariant original [(input, output)] capacity output := by
  obtain ⟨hNe, hFresh⟩ := notMem_forbiddenCapacities_iff.mp hOutput
  have hInput := h.first_input_unused hAvoid
  have hOut : ∀ edge ∈ original, output ≠ edge.2 := by
    intro edge hMem hEq
    exact (hFresh edge hMem).2 (congrArg capacity hEq.symm)
  have hEmpty : FreshProgram original [] := ⟨by simp, by simp, by simp, by simp⟩
  refine ⟨⟨hInput, hOut⟩, ?_, ?_⟩
  · simpa only [List.append_nil, List.nil_append] using
      fresh_program_append original [] hEmpty ⟨input, by simpa using hInput⟩
        ⟨output, by simpa using hOut⟩
  · apply inputCapacityFresh_after_insert (trace := original) _ hNe hFresh
    intro edge hMem
    simpa [or_comm] using hMem

end FirstSpecial

end DuplexSpongeFS.ZeroKnowledge.ProgrammingFreshness
