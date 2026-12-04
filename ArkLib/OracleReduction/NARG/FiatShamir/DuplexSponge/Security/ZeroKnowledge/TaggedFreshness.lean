/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.SaltAvoidance
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.MixedCapacityBounds
public import ArkLib.Security.PermutationProgramming.KilledProgramming
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedGame

/-!
# Honest sponge execution under the actual mixed capacity monitor

The monitor is passive: these lemmas reason about support of its unchanged hybrid execution.
In particular, known normal edges are not charged as bad capacity answers. Once the sponge
input-capacity invariant holds, such a replay is impossible for an honest forward query.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec

namespace DuplexSpongeFS.ZeroKnowledge.TaggedFreshness

open PermutationConditioning MixedCapacityBounds ProgrammingFreshness
open OracleComp.PermutationProgramming.KilledProgramming
open CapacityExposure SaltForest CanonicalSpongeState

variable {S C : Type} [Fintype S] [DecidableEq S] [SampleableType S] [DecidableEq C]

/-- Restrict the actual mixed monitor to one honest forward tag. -/
def forwardMonitor (capacity : S → C) (special : Bool) :
    QueryImpl (forwardPermutationOracle S) (StateT (Tables S × Bool) (OptionT ProbComp)) :=
  ⟨fun input => if special then monitoredImpl capacity (.inr input)
    else monitoredImpl capacity (.inl (.inl input))⟩

omit [DecidableEq C] in
/-- A false final flag implies a false incoming flag, for every adaptive forward computation.
No assumption about forest structure or fresh programming is needed. -/
theorem forwardMonitor_false_of_final {A : Type} (capacity : S → C) (special : Bool)
    (oa : OracleComp (forwardPermutationOracle S) A) (t : Tables S) (b : Bool)
    (z : A × Tables S × Bool)
    (hRun : z ∈ support ((simulateQ (forwardMonitor capacity special) oa).run (t, b)))
    (hFalse : z.2.2 = false) : b = false := by
  refine simulateQ_run_preservesInv (forwardMonitor capacity special)
    (fun s => s.2 = false → b = false) ?_ oa (t, b) id _ hRun hFalse
  intro q s hs y hy hfalse
  apply hs
  cases special
  · exact (monitoredImpl_support_not_bad capacity s.1 s.2 (.inl (.inl q))
      y hy hfalse).1
  · exact (monitoredImpl_support_not_bad capacity s.1 s.2 (.inr q) y hy hfalse).1

omit [DecidableEq C] in
/-- A supported no-hit forward answer retains the exact chronological update and original
compatibility. Its capacity is fresh unless the normal tag replayed an original edge. -/
theorem monitored_forward_step (capacity : S → C) (special : Bool) (t : Tables S)
    (ht : Nonempty (Extensions t.original)) (input : S) (b : Bool)
    (z : S × Tables S × Bool)
    (hRun : z ∈ support ((forwardMonitor capacity special input).run (t, b)))
    (hFalse : z.2.2 = false) :
    Nonempty (Extensions z.2.1.original) ∧
      z.2.1 = (if special then t.recordProgram input z.1 else t.recordNormal (.inl input) z.1) ∧
      ((special = false ∧ (input, z.1) ∈ t.original) ∨
        (capacity input ≠ capacity z.1 ∧ CapacityFresh t.combined capacity (capacity z.1))) := by
  classical
  cases special with
  | false =>
    obtain ⟨_, hNotBad, hBase⟩ :=
      monitoredImpl_support_not_bad capacity t b (.inl (.inl input)) z hRun hFalse
    refine ⟨(hybridImpl_support_invariants t ht (.inl (.inl input)) _ hBase).1,
      hybridNormal_support_state t ht (.inl input) _ hBase, ?_⟩
    by_cases hKnown : (input, z.1) ∈ t.original
    · exact Or.inl ⟨rfl, hKnown⟩
    · exact Or.inr (not_not.mp (fun hHit => hNotBad ⟨hKnown, hHit⟩))
  | true =>
    obtain ⟨_, hNotBad, hBase⟩ :=
      monitoredImpl_support_not_bad capacity t b (.inr input) z hRun hFalse
    exact ⟨(hybridImpl_support_invariants t ht (.inr input) _ hBase).1,
      hybridProgram_support_state t input _ hBase, Or.inr (not_not.mp hNotBad)⟩

omit [DecidableEq C] in
/-- The actual monitored normal forward call preserves the sponge/program invariant.
Its replay exemption cannot apply at an input whose capacity is fresh. -/
theorem monitored_normal_preserves (capacity : S → C) (t : Tables S)
    (ht : Nonempty (Extensions t.original)) (input : S)
    (hInv : Invariant t.original t.programmed capacity input)
    (b : Bool) (z : S × Tables S × Bool)
    (hRun : z ∈ support ((forwardMonitor capacity false input).run (t, b)))
    (hFalse : z.2.2 = false) :
    OracleComp.PermutationProgramming.KilledMass.Good z.2.1 ∧
      Invariant z.2.1.original z.2.1.programmed capacity z.1 := by
  classical
  obtain ⟨hCompat, hState, hCapacity⟩ :=
    monitored_forward_step capacity false t ht input b z hRun hFalse
  have hFresh := hCapacity.resolve_left (by
    rintro ⟨_, hKnown⟩
    exact hInv.inputFresh (input, z.1) (List.mem_append_left _ hKnown) rfl)
  have hFinal : Invariant z.2.1.original z.2.1.programmed capacity z.1 := by
    rw [hState]
    exact (hInv.record_normal (notMem_forbiddenCapacities_iff.mpr hFresh)).2
  exact ⟨⟨hCompat, hFinal.freshProgram⟩, hFinal⟩

omit [DecidableEq C] in
/-- The actual monitored special call preserves the invariant and hence `Good` tables. -/
theorem monitored_special_preserves (capacity : S → C) (t : Tables S)
    (ht : Nonempty (Extensions t.original)) (input : S)
    (hInv : Invariant t.original t.programmed capacity input)
    (b : Bool) (z : S × Tables S × Bool)
    (hRun : z ∈ support ((forwardMonitor capacity true input).run (t, b)))
    (hFalse : z.2.2 = false) :
    OracleComp.PermutationProgramming.KilledMass.Good z.2.1 ∧
      Invariant z.2.1.original z.2.1.programmed capacity z.1 := by
  classical
  obtain ⟨hCompat, hState, hCapacity⟩ :=
    monitored_forward_step capacity true t ht input b z hRun hFalse
  have hFresh := hCapacity.resolve_left (by simp)
  have hFinal : Invariant z.2.1.original z.2.1.programmed capacity z.1 := by
    rw [hState]
    exact (hInv.record_special (notMem_forbiddenCapacities_iff.mpr hFresh)).2
  exact ⟨⟨hCompat, hFinal.freshProgram⟩, hFinal⟩

omit [DecidableEq C] in
/-- Before programming starts, a no-hit normal call preserves the warmup dichotomy, including
arbitrarily many traversals of previously exposed prefix edges. -/
theorem monitored_normal_preserves_warmup (capacity : S → C)
    (prefixTrace : List (S × S)) (t : Tables S)
    (ht : Nonempty (Extensions t.original)) (hEmpty : t.programmed = []) (input : S)
    (hWarmup : WarmupInvariant prefixTrace t.original capacity input)
    (b : Bool) (z : S × Tables S × Bool)
    (hRun : z ∈ support ((forwardMonitor capacity false input).run (t, b)))
    (hFalse : z.2.2 = false) :
    z.2.1.programmed = [] ∧ Nonempty (Extensions z.2.1.original) ∧
      WarmupInvariant prefixTrace z.2.1.original capacity z.1 := by
  classical
  obtain ⟨hCompat, hState, hCapacity⟩ :=
    monitored_forward_step capacity false t ht input b z hRun hFalse
  refine ⟨by rw [hState]; exact hEmpty, hCompat, ?_⟩
  rw [hState]
  apply hWarmup.record_normal
  exact hCapacity.imp And.right (fun hFresh => notMem_forbiddenCapacities_iff.mpr
    (by simpa only [Tables.combined, hEmpty, List.append_nil] using hFresh))

section Sponge

variable {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]

/-- `VCVCompatible` no longer exposes `SampleableType` by instance search; supply it locally, as
in `ProgrammedSqueeze`. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

/-- Any table/state predicate stable under rate overwrites and supported no-hit normal calls
is preserved by actual absorption. The induction retains the same complete monitored run. -/
theorem monitored_absorb_invariant
    (P : Tables (CanonicalSpongeState U) → CanonicalSpongeState U → Prop)
    (hCapacity : ∀ t current next, capacitySegment next = capacitySegment current →
      P t current → P t next)
    (hStep : ∀ t input b z, P t input →
      z ∈ support ((forwardMonitor capacitySegment false input).run (t, b)) →
      z.2.2 = false → P z.2.1 z.1)
    (sponge : CanonicalDuplexSponge U) (units : List U)
    (t : Tables (CanonicalSpongeState U)) (hInv : P t sponge.state) (b : Bool)
    (z : CanonicalDuplexSponge U × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (forwardMonitor capacitySegment false)
      (sponge.absorb units)).run (t, b))) (hFalse : z.2.2 = false) :
    P z.2.1 z.1.state := by
  induction units generalizing sponge t b with
  | nil =>
    simp only [DuplexSponge.absorb, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at hRun
    cases hRun
    exact hInv
  | cons x xs ih =>
    simp only [DuplexSponge.absorb] at hRun
    split at hRun
    · simp only [simulateQ_bind, HasQuery.instOfMonadLift_query, simulateQ_spec_query,
        StateT.run_bind, mem_support_bind_iff] at hRun
      obtain ⟨mid, hMid, hRest⟩ := hRun
      have hMidFalse := forwardMonitor_false_of_final capacitySegment false _
        mid.2.1 mid.2.2 z hRest hFalse
      apply ih _ _ _ _ hRest
      exact hCapacity _ _ _ (SaltAbsorption.capacitySegment_modify_set mid.1 0
        (SpongeSize.R_pos U) x) (hStep t sponge.state b mid hInv hMid hMidFalse)
    · rename_i hNotFull
      have hlt : sponge.absorbPos.val < (SpongeSize.R U) := by
        have := sponge.absorbPos.isLt
        omega
      apply ih _ t _ b hRun
      exact hCapacity _ _ _
        (SaltAbsorption.capacitySegment_modify_set sponge.state _ hlt x) hInv

/-- Actual unit-by-unit absorption preserves the post-programming invariant under the passive
monitor, including empty messages and arbitrary partial initial absorption positions. -/
theorem monitored_absorb_preserves (sponge : CanonicalDuplexSponge U) (units : List U)
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (hInv : Invariant t.original t.programmed capacitySegment sponge.state)
    (b : Bool) (z : CanonicalDuplexSponge U × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (forwardMonitor capacitySegment false)
      (sponge.absorb units)).run (t, b))) (hFalse : z.2.2 = false) :
    OracleComp.PermutationProgramming.KilledMass.Good z.2.1 ∧
      Invariant z.2.1.original z.2.1.programmed capacitySegment z.1.state := by
  exact monitored_absorb_invariant
    (fun t current => OracleComp.PermutationProgramming.KilledMass.Good t ∧
      Invariant t.original t.programmed capacitySegment current)
    (fun _ _ _ hCapacity h => ⟨h.1, h.2.of_capacity_eq hCapacity⟩)
    (fun t input b z h hRun hFalse =>
      monitored_normal_preserves capacitySegment t h.1.1 input h.2 b z hRun hFalse)
    sponge units t ⟨⟨ht, hInv.freshProgram⟩, hInv⟩ b z hRun hFalse

/-- Actual squeezing preserves the invariant under the passive monitor, including partial
blocks reused by consecutive verifier rounds and zero-length verifier messages. -/
theorem monitored_squeeze_preserves (sponge : CanonicalDuplexSponge U) (len : Nat)
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (hInv : Invariant t.original t.programmed capacitySegment sponge.state)
    (b : Bool)
    (z : (Vector U len × CanonicalDuplexSponge U) × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (forwardMonitor capacitySegment true)
      (sponge.squeeze len)).run (t, b))) (hFalse : z.2.2 = false) :
    OracleComp.PermutationProgramming.KilledMass.Good z.2.1 ∧
      Invariant z.2.1.original z.2.1.programmed capacitySegment z.1.2.state := by
  induction len generalizing sponge t b with
  | zero =>
    simp only [DuplexSponge.squeeze, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at hRun
    cases hRun
    exact ⟨⟨ht, hInv.freshProgram⟩, hInv⟩
  | succ len ih =>
    simp only [DuplexSponge.squeeze] at hRun
    split at hRun
    · simp only [pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hRun
      obtain ⟨mid, hMid, rest, hRest, hResult⟩ := hRun
      cases hResult
      have hMidFalse := forwardMonitor_false_of_final capacitySegment true _
        mid.2.1 mid.2.2 rest hRest hFalse
      simp only [HasQuery.instOfMonadLift_query, simulateQ_spec_query] at hMid
      obtain ⟨hGood, hAnswer⟩ := monitored_special_preserves capacitySegment t ht
        sponge.state hInv b mid hMid hMidFalse
      exact ih _ _ hGood.1 hAnswer _ rest hRest hFalse
    · simp only [pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hRun
      obtain ⟨rest, hRest, hResult⟩ := hRun
      cases hResult
      exact ih { sponge with absorbPos := 0, squeezePos := sponge.squeezePos + 1 }
        t ht hInv b rest hRest hFalse

end Sponge

section Tagged

open ProtocolSpec

variable {n : Nat} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

/-- The very same passive monitor, in the actual honest argument prover's oracle layout. -/
def taggedMonitor (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp)) :
    QueryImpl (TaggedExecution.spec StmtIn U)
      (StateT (Tables (CanonicalSpongeState U) × Bool) (OptionT ProbComp)) where
  toFun
  | .inl q => StateT.mk fun t => (fun a => (a, t)) <$> aux (.inl q)
  | .inr (.inl (.inl q)) => StateT.mk fun t => (fun a => (a, t)) <$> aux (.inr q)
  | .inr (.inl (.inr q)) => monitoredImpl capacitySegment (.inl q)
  | .inr (.inr q) => monitoredImpl capacitySegment (.inr q)

/-- Exact reindexing to the monitored source used by `TaggedCapacity.monitoredCore`. -/
theorem simulateQ_reindex_monitor {A : Type}
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A) :
    simulateQ (monitoredWithAux capacitySegment aux) (simulateQ TaggedGame.reindex oa) =
      simulateQ (taggedMonitor aux) oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext
  intro q
  rcases q with q | ((q | q) | q)
  all_goals simp [QueryImpl.compose, TaggedGame.reindex, taggedMonitor, monitoredWithAux]

/-- Honest coin computations leave both tables and the passive flag unchanged. -/
theorem simulateQ_tagged_coins {A : Type}
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp)) (oa : ProbComp A) :
    simulateQ (taggedMonitor aux) (TaggedExecution.coins oa) =
      (StateT.mk fun t => (fun a => (a, t)) <$>
        simulateQ (spec := unifSpec) (r := OptionT ProbComp) ⟨fun q => aux (.inl q)⟩ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure value => simp [TaggedExecution.coins]
  | query_bind q next ih =>
    simp only [TaggedExecution.coins, simulateQ_bind, simulateQ_spec_query] at ih ⊢
    simp_rw [ih]
    funext t
    simp only [HasQuery.instOfMonadLift_query, add_apply_inl, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, taggedMonitor, id_map, map_bind]
    change (do
      let a ← ((fun a => (a, t)) <$> aux (.inl q))
      (fun b => (b, a.2)) <$>
        simulateQ (spec := unifSpec) (r := OptionT ProbComp) ⟨fun q => aux (.inl q)⟩
          (next a.1)) = _
    simp only [bind_map_left]
    rfl

omit [VCVCompatible U] [SpongeUnit U] in
/-- A supported auxiliary draw retains the complete incoming tables and monitor flag. -/
theorem auxiliary_state_of_mem_support {A : Type} (oa : OptionT ProbComp A)
    {state : Tables (CanonicalSpongeState U) × Bool}
    {z : A × Tables (CanonicalSpongeState U) × Bool}
    (hz : z ∈ support ((fun a => (a, state)) <$> oa)) : z.2 = state := by
  rw [support_map] at hz
  obtain ⟨a, _, rfl⟩ := hz
  rfl

/-- Honest absorption uses the original-permutation arm of the passive monitor. -/
theorem simulateQ_tagged_normal {A : Type}
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    simulateQ (taggedMonitor aux) (TaggedExecution.normal oa) =
      simulateQ (forwardMonitor capacitySegment false) oa := by
  simp only [TaggedExecution.normal, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext
  intro q
  simp [QueryImpl.compose, taggedMonitor, forwardMonitor]

/-- Honest squeezing uses the iid-special arm of the same passive monitor. -/
theorem simulateQ_tagged_special {A : Type}
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A) :
    simulateQ (taggedMonitor aux) (TaggedExecution.special oa) =
      simulateQ (forwardMonitor capacitySegment true) oa := by
  simp only [TaggedExecution.special, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext
  intro q
  simp [QueryImpl.compose, taggedMonitor, forwardMonitor]

/-- A false flag at the end of any tagged computation implies a false flag at its start.
This uses only the monitor's cumulative flag, not an honest-execution invariant. -/
theorem taggedMonitor_false_of_final {A : Type}
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A)
    (t : Tables (CanonicalSpongeState U)) (b : Bool)
    (z : A × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (taggedMonitor aux) oa).run (t, b)))
    (hFalse : z.2.2 = false) : b = false := by
  refine simulateQ_run_preservesInv (taggedMonitor aux)
    (fun s => s.2 = false → b = false) ?_ oa (t, b) id _ hRun hFalse
  intro q s hs y hy hfalse
  apply hs
  rcases q with q | ((q | q) | q)
  · simp only [taggedMonitor, StateT.run_mk, support_map] at hy
    obtain ⟨a, _, rfl⟩ := hy
    exact hfalse
  · simp only [taggedMonitor, StateT.run_mk, support_map] at hy
    obtain ⟨a, _, rfl⟩ := hy
    exact hfalse
  · exact (monitoredImpl_support_not_bad capacitySegment s.1 s.2 (.inl q)
      y hy hfalse).1
  · exact (monitoredImpl_support_not_bad capacitySegment s.1 s.2 (.inr q)
      y hy hfalse).1

/-- Every actual honest round preserves the post-first-special invariant on no-hit supported
runs. Messages and receive functions may depend arbitrarily on prior honest state and coins. -/
theorem monitored_round_preserves
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (i : Fin n) (state : TaggedExecution.RunState (U := U) P i.castSucc)
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (hInv : Invariant t.original t.programmed capacitySegment state.2.1.state)
    (b : Bool) (z : TaggedExecution.RunState (U := U) P i.succ ×
      Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (taggedMonitor aux)
      (TaggedExecution.round P i state)).run (t, b))) (hFalse : z.2.2 = false) :
    OracleComp.PermutationProgramming.KilledMass.Good z.2.1 ∧
      Invariant z.2.1.original z.2.1.programmed capacitySegment z.1.2.1.state := by
  unfold TaggedExecution.round at hRun
  split at hRun
  · simp only [simulateQ_bind, simulateQ_pure, simulateQ_tagged_coins,
      simulateQ_tagged_normal, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at hRun
    obtain ⟨message, hMessage, final, hAbsorb, hResult⟩ := hRun
    cases hResult
    have hSame : message.2 = (t, b) := auxiliary_state_of_mem_support _ hMessage
    rw [hSame] at hAbsorb
    exact monitored_absorb_preserves state.2.1 _ t ht hInv b final hAbsorb hFalse
  · simp only [simulateQ_bind, simulateQ_pure, simulateQ_tagged_coins,
      simulateQ_tagged_special, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at hRun
    obtain ⟨receive, hReceive, final, hSqueeze, hResult⟩ := hRun
    cases hResult
    have hSame : receive.2 = (t, b) := auxiliary_state_of_mem_support _ hReceive
    rw [hSame] at hSqueeze
    exact monitored_squeeze_preserves state.2.1 _ t ht hInv b final hSqueeze hFalse

end Tagged

end DuplexSpongeFS.ZeroKnowledge.TaggedFreshness

/-!
## The first actual programming call

A positive aligned squeeze establishes the permanent invariant if its input avoids the
original adversarial prefix and its monitored answer has a fresh capacity. The warmup
dichotomy accounts for all original-permutation calls made before this squeeze.
-/

noncomputable section

open OracleComp OracleSpec

namespace DuplexSpongeFS.ZeroKnowledge.TaggedFirstSqueeze

open PermutationConditioning MixedCapacityBounds ProgrammingFreshness
open OracleComp.PermutationProgramming.KilledProgramming
open CapacityExposure SaltForest CanonicalSpongeState TaggedFreshness

variable {S C : Type} [Fintype S] [DecidableEq S] [SampleableType S]

/-- A supported no-hit first special call establishes good tables and the permanent
input-capacity invariant. Only this input's full-state prefix avoidance is required. -/
theorem monitored_first_special (capacity : S → C)
    (prefixTrace : List (S × S)) (t : Tables S)
    (ht : Nonempty (Extensions t.original)) (hEmpty : t.programmed = []) (input : S)
    (hWarmup : WarmupInvariant prefixTrace t.original capacity input)
    (hAvoid : ∀ edge ∈ prefixTrace, input ≠ edge.1)
    (b : Bool) (z : S × Tables S × Bool)
    (hRun : z ∈ support ((forwardMonitor capacity true input).run (t, b)))
    (hFalse : z.2.2 = false) :
    OracleComp.PermutationProgramming.KilledMass.Good z.2.1 ∧
      Invariant z.2.1.original z.2.1.programmed capacity z.1 := by
  classical
  obtain ⟨hCompat, hState, hCapacity⟩ :=
    monitored_forward_step capacity true t ht input b z hRun hFalse
  have hFresh : capacity input ≠ capacity z.1 ∧
      CapacityFresh t.original capacity (capacity z.1) := by
    simpa only [Tables.combined, hEmpty, List.append_nil] using
      hCapacity.resolve_left (by simp)
  have hFinal : Invariant z.2.1.original z.2.1.programmed capacity z.1 := by
    rw [hState]
    simpa only [ite_true, Tables.recordProgram, hEmpty, List.nil_append] using
      (hWarmup.first_special hAvoid (notMem_forbiddenCapacities_iff.mpr hFresh)).2
  exact ⟨⟨hCompat, hFinal.freshProgram⟩, hFinal⟩

variable {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]

/-- `VCVCompatible` no longer exposes `SampleableType` by instance search; supply the same
canonical unit sampler as `ProgrammedSqueeze`. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

/-- The first positive aligned squeeze establishes the invariant for its entire output,
including all further special calls within that verifier message. -/
theorem monitored_first_squeeze (sponge : CanonicalDuplexSponge U) (len : ℕ)
    (hPos : 0 < len) (hAligned : sponge.squeezePos = Fin.last (SpongeSize.R U))
    (prefixTrace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (hEmpty : t.programmed = [])
    (hWarmup : WarmupInvariant prefixTrace t.original capacitySegment sponge.state)
    (hAvoid : ∀ edge ∈ prefixTrace, sponge.state ≠ edge.1)
    (b : Bool)
    (z : (Vector U len × CanonicalDuplexSponge U) × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (forwardMonitor capacitySegment true)
      (sponge.squeeze len)).run (t, b))) (hFalse : z.2.2 = false) :
    OracleComp.PermutationProgramming.KilledMass.Good z.2.1 ∧
      Invariant z.2.1.original z.2.1.programmed capacitySegment z.1.2.state := by
  cases len with
  | zero => omega
  | succ len =>
    simp only [DuplexSponge.squeeze, hAligned, Fin.val_last, ↓reduceIte, pure_bind,
      simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at hRun
    obtain ⟨mid, hMid, rest, hRest, hResult⟩ := hRun
    cases hResult
    have hMidFalse := forwardMonitor_false_of_final capacitySegment true _
      mid.2.1 mid.2.2 rest hRest hFalse
    simp only [HasQuery.instOfMonadLift_query, simulateQ_spec_query] at hMid
    obtain ⟨hGood, hInv⟩ := monitored_first_special capacitySegment prefixTrace t ht
      hEmpty sponge.state hWarmup hAvoid b mid hMid hMidFalse
    exact monitored_squeeze_preserves _ len _ hGood.1 hInv _ rest hRest hFalse

end DuplexSpongeFS.ZeroKnowledge.TaggedFirstSqueeze
