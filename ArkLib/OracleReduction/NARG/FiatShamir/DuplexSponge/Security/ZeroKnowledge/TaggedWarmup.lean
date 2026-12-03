/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedFreshness
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.SaltEventProbability
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.QueryBounds



/-!
# Actual honest warmup before the first positive verifier message

Supported normal calls retain the entire original table. If warmup ends inside the fixed
prefix table, all its actual forward answers belong to that prefix. This makes the full salt
and fixed prover-message word available to the forest counting lemma.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.TaggedWarmup

open PermutationConditioning MixedCapacityBounds ProgrammingFreshness
open CompletenessError.KilledProgramming
open TaggedFreshness SaltAvoidance CanonicalSpongeState SaltAbsorption

section NormalTrace

variable {S C : Type} [Fintype S] [DecidableEq S] [SampleableType S]

/-- Every supported normal-forward computation preserves compatibility and programming entries,
extends its original table, and admits a trace-restricted interpretation in any final supertable.
This conclusion is about actual monitor support and does not require a no-hit assumption. -/
theorem normal_run_restricted {A : Type} (capacity : S → C)
    (oa : OracleComp (forwardPermutationOracle S) A) (t : Tables S)
    (ht : Nonempty (Extensions t.original)) (b : Bool) (z : A × Tables S × Bool)
    (hRun : z ∈ support ((simulateQ (forwardMonitor capacity false) oa).run (t, b))) :
    Nonempty (Extensions z.2.1.original) ∧ t.original ⊆ z.2.1.original ∧
      z.2.1.programmed = t.programmed ∧
      ∀ trace : List (S × S), z.2.1.original ⊆ trace →
        z.1 ∈ support (simulateQ (traceForwardImpl trace) oa) := by
  induction oa using OracleComp.inductionOn generalizing t b with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hRun
    cases hRun
    exact ⟨ht, fun _ h => h, rfl, fun _ _ => by change value = value; rfl⟩
  | query_bind input next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hRun
    obtain ⟨mid, hMid, hRest⟩ := hRun
    have hBase := monitoredImpl_support_base capacity t b (.inl (.inl input)) mid hMid
    have hState := hybridNormal_support_state t ht (.inl input) (mid.1, mid.2.1) hBase
    change mid.2.1 = t.recordNormal (.inl input) mid.1 at hState
    have hMidCompat := (hybridImpl_support_invariants t ht (.inl (.inl input))
      (mid.1, mid.2.1) hBase).1
    obtain ⟨hFinalCompat, hSubset, hProgram, hRestricted⟩ :=
      ih mid.1 mid.2.1 hMidCompat mid.2.2 hRest
    refine ⟨hFinalCompat, ?_, ?_, ?_⟩
    · intro edge hEdge
      apply hSubset
      rw [hState]
      exact List.mem_append_left _ hEdge
    · rw [hProgram, hState]
      rfl
    · intro trace hTrace
      rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff]
      refine ⟨mid.1, ?_, hRestricted trace hTrace⟩
      change (input, mid.1) ∈ trace
      apply hTrace
      apply hSubset
      rw [hState]
      exact List.mem_append_right _ (List.mem_singleton_self _)

end NormalTrace

section Sponge

variable {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]

/-- `VCVCompatible` no longer exposes `SampleableType` by instance search; supply the same
canonical unit sampler as `ProgrammedSqueeze`. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

/-- Actual absorption preserves the pre-programming replay-or-fresh dichotomy. -/
theorem monitored_absorb_warmup
    (prefixTrace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (sponge : CanonicalDuplexSponge U) (units : List U)
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (hEmpty : t.programmed = [])
    (hWarmup : WarmupInvariant prefixTrace t.original capacitySegment sponge.state)
    (b : Bool) (z : CanonicalDuplexSponge U × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (forwardMonitor capacitySegment false)
      (sponge.absorb units)).run (t, b))) (hFalse : z.2.2 = false) :
    z.2.1.programmed = [] ∧ Nonempty (Extensions z.2.1.original) ∧
      WarmupInvariant prefixTrace z.2.1.original capacitySegment z.1.state := by
  exact monitored_absorb_invariant
    (fun t current => t.programmed = [] ∧ Nonempty (Extensions t.original) ∧
      WarmupInvariant prefixTrace t.original capacitySegment current)
    (fun _ _ _ hCapacity h => ⟨h.1, h.2.1, h.2.2.of_capacity_eq hCapacity⟩)
    (fun t input b z h hRun hFalse =>
      monitored_normal_preserves_warmup capacitySegment prefixTrace t h.2.1 h.1 input h.2.2
        b z hRun hFalse)
    sponge units t ⟨hEmpty, ht, hWarmup⟩ b z hRun hFalse

/-- The actual monitored absorb retains an already-armed cursor.

The caller supplies armedness, which the honest execution carries from
`DuplexSponge.start`. The upstream absorb operation also re-arms the cursor on empty input. -/
theorem monitored_absorb_squeezePos (sponge : CanonicalDuplexSponge U) (units : List U)
    (harmed : sponge.squeezePos = Fin.last (SpongeSize.R U))
    (t : Tables (CanonicalSpongeState U)) (b : Bool)
    (z : CanonicalDuplexSponge U × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (forwardMonitor capacitySegment false)
      (sponge.absorb units)).run (t, b))) : z.1.squeezePos = Fin.last (SpongeSize.R U) := by
  apply DuplexSponge.absorb_squeezePos_eq_of_mem_support_of_armed sponge units harmed
  exact mem_support_of_mem_support_simulateQ_run
    (forwardMonitor capacitySegment false) _ (t, b) hRun

/-- A zero-sized actual squeeze is state- and table-preserving. Stating the projection
avoids transports of the empty encoded verifier message across its length equality. -/
theorem monitored_squeeze_zero (sponge : CanonicalDuplexSponge U) (len : Nat) (hZero : len = 0)
    (t : Tables (CanonicalSpongeState U)) (b : Bool)
    (z : (Vector U len × CanonicalDuplexSponge U) × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (forwardMonitor capacitySegment true)
      (sponge.squeeze len)).run (t, b))) : z.1.2 = sponge ∧ z.2 = (t, b) := by
  subst len
  simp only [DuplexSponge.squeeze, simulateQ_pure, StateT.run_pure,
    mem_support_pure_iff] at hRun
  cases hRun
  exact ⟨rfl, rfl⟩

end Sponge

section Run

open SaltEventProbability TaggedMessagePrefix TaggedPrefix

variable {n : Nat} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/-- `VCVCompatible` no longer exposes `SampleableType` by instance search; supply the same
canonical unit sampler as `ProgrammedSqueeze`. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

/-- Before the first positive verifier message the actual honest execution has no program entries,
retains the reset squeeze cursor, and satisfies the warmup dichotomy. In its replay branch,
the actual final prover messages witness absorption of the complete salt-and-prover-message prefix
word. -/
theorem monitored_run_warmup
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (start : CanonicalDuplexSponge U) {δ : Nat} (salt : Vector U δ)
    (hArmed : start.squeezePos = Fin.last (SpongeSize.R U))
    (prv : P.PrvState 0) (i : Fin (n + 1))
    (hBefore : BeforeFirstPositive (pSpec := pSpec) (U := U) i)
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (hEmpty : t.programmed = []) (b : Bool)
    (z : TaggedExecution.RunState (U := U) P i × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (taggedMonitor aux)
      (TaggedExecution.run P (TaggedExecution.normal (start.absorb salt.toList)) prv i)).run
        (t, b))) (hFalse : z.2.2 = false) :
    z.2.1.programmed = [] ∧ Nonempty (Extensions z.2.1.original) ∧
      z.1.2.1.squeezePos = Fin.last (SpongeSize.R U) ∧
      WarmupInvariant t.original z.2.1.original capacitySegment z.1.2.1.state ∧
      ∀ messages : pSpec.Messages, z.1.1 = messages.take i →
        z.2.1.original ⊆ t.original →
        z.1.2.1 ∈ support (simulateQ (traceForwardImpl t.original)
          (start.absorb (salt.toList ++ proverMessagePrefix messages i))) := by
  induction i using Fin.induction with
  | zero =>
    simp only [TaggedExecution.run, Fin.induction_zero, simulateQ_bind, simulateQ_pure,
      simulateQ_tagged_normal, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at hRun
    obtain ⟨sponge, hSponge, hResult⟩ := hRun
    cases hResult
    obtain ⟨hProgram, hCompat, hWarmup⟩ := monitored_absorb_warmup t.original start salt.toList
      t ht hEmpty (warmup_initial t.original capacitySegment start.state) b sponge hSponge hFalse
    refine ⟨hProgram, hCompat,
      monitored_absorb_squeezePos start salt.toList hArmed t b sponge hSponge,
      hWarmup, ?_⟩
    intro messages _ hSubset
    have hRestricted := (normal_run_restricted capacitySegment (start.absorb salt.toList)
      t ht b sponge hSponge).2.2.2 t.original hSubset
    simpa only [proverMessagePrefix_zero, List.append_nil] using hRestricted
  | succ i ih =>
    have hEarlier : BeforeFirstPositive (pSpec := pSpec) (U := U) i.castSucc := by
      intro j hj
      apply hBefore j
      exact Nat.lt_trans hj (by simp)
    change z ∈ support ((simulateQ (taggedMonitor aux)
      (TaggedExecution.run P (TaggedExecution.normal (start.absorb salt.toList)) prv i.castSucc
        >>= TaggedExecution.round P i)).run (t, b)) at hRun
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hRun
    obtain ⟨previous, hPrevious, hRound⟩ := hRun
    have hPreviousFalse := taggedMonitor_false_of_final aux (TaggedExecution.round P i previous.1)
      previous.2.1 previous.2.2 z hRound hFalse
    obtain ⟨hProgram, hCompat, hCursor, hWarmup, hReplay⟩ :=
      ih hEarlier previous hPrevious hPreviousFalse
    unfold TaggedExecution.round at hRound
    split at hRound <;> rename_i hDir
    · simp only [simulateQ_bind, simulateQ_pure, simulateQ_tagged_coins,
        simulateQ_tagged_normal, StateT.run_bind, StateT.run_pure,
        mem_support_bind_iff, mem_support_pure_iff] at hRound
      obtain ⟨message, hMessage, final, hAbsorb, hResult⟩ := hRound
      cases hResult
      have hSame : message.2 = previous.2 := auxiliary_state_of_mem_support _ hMessage
      rw [hSame] at hAbsorb
      obtain ⟨hFinalProgram, hFinalCompat, hFinalWarmup⟩ :=
        monitored_absorb_warmup t.original previous.1.2.1 _ previous.2.1 hCompat hProgram
          hWarmup previous.2.2 final hAbsorb hFalse
      refine ⟨hFinalProgram, hFinalCompat,
        monitored_absorb_squeezePos previous.1.2.1 _ hCursor previous.2.1 previous.2.2 final
          hAbsorb,
        hFinalWarmup, ?_⟩
      intro messages hMessages hSubset
      obtain ⟨hEarlierMessages, hMessageValue⟩ :=
        concat_eq_take_data i hDir previous.1.1 message.1.1 messages hMessages
      obtain ⟨_, hPriorSubset, _, hRestricted⟩ := normal_run_restricted capacitySegment
        (previous.1.2.1.absorb (Codec.encode ⟨i, hDir⟩ message.1.1).toList)
        previous.2.1 hCompat previous.2.2 final hAbsorb
      have hPriorReplay := hReplay messages hEarlierMessages (fun _ h => hSubset (hPriorSubset h))
      rw [proverMessagePrefix_succ_proverMessage i hDir messages, ← List.append_assoc,
        DuplexSponge.absorb_append, simulateQ_bind, mem_support_bind_iff]
      refine ⟨previous.1.2.1, hPriorReplay, ?_⟩
      rw [← hMessageValue]
      exact hRestricted t.original hSubset
    · have hZero := hBefore ⟨i, hDir⟩ (by simp)
      simp only [simulateQ_bind, simulateQ_pure,
        simulateQ_tagged_coins, simulateQ_tagged_special, StateT.run_bind, StateT.run_pure,
        mem_support_bind_iff, mem_support_pure_iff] at hRound
      obtain ⟨receive, hReceive, final, hFinal, hResult⟩ := hRound
      have hSame : receive.2 = previous.2 := auxiliary_state_of_mem_support _ hReceive
      rw [hSame] at hFinal
      obtain ⟨hFinalSponge, hFinalState⟩ := monitored_squeeze_zero previous.1.2.1 _ hZero
        previous.2.1 previous.2.2 final hFinal
      cases hResult
      simp only [hFinalSponge, hFinalState]
      refine ⟨hProgram, hCompat, hCursor, hWarmup, ?_⟩
      intro messages hMessages hSubset
      rw [messagePrefix_succ_verifierMessage i hDir messages]
      exact hReplay messages (extend_eq_take_data i hDir previous.1.1 messages hMessages) hSubset

/-- The actual first positive verifier message establishes the permanent invariant unless its
salt-and-message word already reaches a prefix input. The replay witness is derived from
the actual preceding loop, not supplied as a separate semantic premise. -/
theorem monitored_first_positive
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (start : CanonicalDuplexSponge U) (hStart : start.absorbPos.val = 0)
    (hArmed : start.squeezePos = Fin.last (SpongeSize.R U))
    {δ : Nat} (salt : Vector U δ) (prv : P.PrvState 0)
    (j : pSpec.ChallengeIdx) (hFirst : FirstPositiveVerifierMessage (U := U) j)
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (hEmpty : t.programmed = []) (b : Bool)
    (z : TaggedExecution.RunState (U := U) P j.1.succ ×
      Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (taggedMonitor aux)
      (TaggedExecution.run P (TaggedExecution.normal (start.absorb salt.toList))
        prv j.1.succ)).run (t, b))) (hFalse : z.2.2 = false)
    (messages : pSpec.Messages) (hMessages : z.1.1 = messages.take j.1.succ)
    (hNoSalt : ¬OutputSaltHit (pSpec := pSpec) t.original (capacitySegment start.state) j.1.castSucc
      (salt, messages)) :
    CompletenessError.KilledMass.Good z.2.1 ∧
      Invariant z.2.1.original z.2.1.programmed capacitySegment z.1.2.1.state := by
  change z ∈ support ((simulateQ (taggedMonitor aux)
    (TaggedExecution.run P (TaggedExecution.normal (start.absorb salt.toList)) prv j.1.castSucc
      >>= TaggedExecution.round P j.1)).run (t, b)) at hRun
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hRun
  obtain ⟨previous, hPrevious, hRound⟩ := hRun
  have hPreviousFalse := taggedMonitor_false_of_final aux (TaggedExecution.round P j.1 previous.1)
    previous.2.1 previous.2.2 z hRound hFalse
  obtain ⟨hProgram, hCompat, hCursor, hWarmup, hReplay⟩ :=
    monitored_run_warmup aux P start salt hArmed
    prv j.1.castSucc hFirst.before t ht hEmpty b previous hPrevious hPreviousFalse
  unfold TaggedExecution.round at hRound
  split at hRound <;> rename_i hDir
  · cases hDir.symm.trans j.2
  · simp only [simulateQ_bind, simulateQ_pure, simulateQ_tagged_coins,
      simulateQ_tagged_special, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at hRound
    obtain ⟨receive, hReceive, final, hSqueeze, hResult⟩ := hRound
    cases hResult
    have hSame : receive.2 = previous.2 := auxiliary_state_of_mem_support _ hReceive
    rw [hSame] at hSqueeze
    have hEarlierMessages := extend_eq_take_data j.1 hDir previous.1.1 messages hMessages
    rcases hWarmup with hSubset | hFresh
    · have hAbsorb := hReplay messages hEarlierMessages hSubset
      have hTrace := absorbTrace_of_mem_restricted t.original start _ hAbsorb
      have hWord : SaltForest.AbsorbTrace t.original capacitySegment rateList
          (capacitySegment start.state) (salt.toList ++ proverMessagePrefix messages j.1.castSucc)
          previous.1.2.1.state := by
        simpa only [absorbedPrefix, hStart, List.take_zero, List.nil_append] using hTrace
      have hAvoid : ∀ edge ∈ t.original, previous.1.2.1.state ≠ edge.1 := by
        intro edge hEdge hEq
        apply hNoSalt
        refine ⟨previous.1.2.1.state, edge.2, ?_, hWord⟩
        simpa only [hEq, Prod.mk.eta] using hEdge
      exact TaggedFirstSqueeze.monitored_first_squeeze previous.1.2.1 _ hFirst.positive hCursor
        t.original previous.2.1 hCompat hProgram (Or.inl hSubset) hAvoid
        previous.2.2 final hSqueeze hFalse
    · have hInv : Invariant previous.2.1.original previous.2.1.programmed
          capacitySegment previous.1.2.1.state := by
        rw [hProgram]
        exact ⟨⟨by simp, by simp, by simp, by simp⟩, by simpa using hFresh⟩
      exact monitored_squeeze_preserves previous.1.2.1 _ previous.2.1 hCompat hInv
        previous.2.2 final hSqueeze hFalse

/-- Every actual prefix after the first positive verifier message has the permanent invariant.
The induction retains the complete supported oracle state. Earlier prover messages are read from
the same final prover-message tuple through the actual round's message-preservation certificate. -/
theorem monitored_run_after_first
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (start : CanonicalDuplexSponge U) (hStart : start.absorbPos.val = 0)
    (hArmed : start.squeezePos = Fin.last (SpongeSize.R U))
    {δ : ℕ} (salt : Vector U δ) (prv : P.PrvState 0)
    (j : pSpec.ChallengeIdx) (hFirst : SaltAvoidance.FirstPositiveVerifierMessage (U := U) j)
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (hEmpty : t.programmed = []) (b : Bool)
    (i : Fin (n + 1)) (hji : j.1.succ ≤ i)
    (z : TaggedExecution.RunState (U := U) P i × Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (taggedMonitor aux)
      (TaggedExecution.run P (TaggedExecution.normal (start.absorb salt.toList)) prv i)).run
      (t, b))) (hFalse : z.2.2 = false)
    (messages : pSpec.Messages) (hMessages : z.1.1 = messages.take i)
    (hNoSalt : ¬OutputSaltHit (pSpec := pSpec) t.original (capacitySegment start.state)
      j.1.castSucc (salt, messages)) :
    CompletenessError.KilledMass.Good z.2.1 ∧
      Invariant z.2.1.original z.2.1.programmed capacitySegment z.1.2.1.state := by
  induction i using Fin.induction with
  | zero =>
    have hle := hji
    simp only [Fin.le_def, Fin.val_zero, Fin.val_succ] at hle
    omega
  | succ i ih =>
    by_cases heq : i.succ = j.1.succ
    · obtain rfl : i = j.1 := Fin.ext (by
        have h := congrArg Fin.val heq
        simp only [Fin.val_succ] at h
        omega)
      exact monitored_first_positive aux P start hStart hArmed salt prv j hFirst t ht hEmpty b
        z hRun hFalse messages hMessages hNoSalt
    · have hprev : j.1.succ ≤ i.castSucc := by
        have hle : j.1.val + 1 ≤ i.val + 1 := hji
        have hne : i.val + 1 ≠ j.1.val + 1 := fun h => heq (Fin.ext h)
        change j.1.val + 1 ≤ i.val
        omega
      change z ∈ support ((simulateQ (taggedMonitor aux)
        (TaggedExecution.run P (TaggedExecution.normal (start.absorb salt.toList)) prv i.castSucc
          >>= TaggedExecution.round P i)).run (t, b)) at hRun
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hRun
      obtain ⟨mid, hPrefix, hRound⟩ := hRun
      have hMidFalse := taggedMonitor_false_of_final aux (TaggedExecution.round P i mid.1)
        mid.2.1 mid.2.2 z hRound hFalse
      have hEarlier : mid.1.1 = messages.take i.castSucc := by
        have h := round_proverMessages_of_support P (taggedMonitor aux) i mid.1 mid.2 z hRound
        rw [hMessages] at h
        exact h.symm
      obtain ⟨hGood, hInv⟩ := ih hprev mid hPrefix hMidFalse hEarlier
      exact monitored_round_preserves aux P i mid.1 mid.2.1 hGood.1 hInv
        mid.2.2 z hRound hFalse

/-- On the complete actual honest loop, a false capacity flag and avoidance of the fixed
first-positive salt event imply good final programming tables. -/
theorem monitored_run_good_of_no_salt
    (aux : QueryImpl (TaggedGame.auxiliary StmtIn U) (OptionT ProbComp))
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (start : CanonicalDuplexSponge U) (hStart : start.absorbPos.val = 0)
    (hArmed : start.squeezePos = Fin.last (SpongeSize.R U))
    {δ : Nat} (salt : Vector U δ) (prv : P.PrvState 0)
    (j : pSpec.ChallengeIdx) (hFirst : FirstPositiveVerifierMessage (U := U) j)
    (t : Tables (CanonicalSpongeState U)) (ht : Nonempty (Extensions t.original))
    (hEmpty : t.programmed = []) (b : Bool)
    (z : TaggedExecution.RunState (U := U) P (Fin.last n) ×
      Tables (CanonicalSpongeState U) × Bool)
    (hRun : z ∈ support ((simulateQ (taggedMonitor aux)
      (TaggedExecution.run P (TaggedExecution.normal (start.absorb salt.toList))
        prv (Fin.last n))).run (t, b))) (hFalse : z.2.2 = false)
    (hNoSalt : ¬OutputSaltHit (pSpec := pSpec) t.original (capacitySegment start.state) j.1.castSucc
      (salt, (z.1.1 : pSpec.Messages))) : CompletenessError.KilledMass.Good z.2.1 := by
  exact (monitored_run_after_first aux P start hStart hArmed salt prv j hFirst t ht hEmpty b
    (Fin.last n) (Fin.le_last j.1.succ) z hRun hFalse z.1.1 rfl hNoSalt).1

end Run

end DuplexSpongeFS.ZeroKnowledge.TaggedWarmup
