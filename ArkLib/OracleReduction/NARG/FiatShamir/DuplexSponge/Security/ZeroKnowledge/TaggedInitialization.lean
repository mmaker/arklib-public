/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedFreshness
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.ActualProgramming

/-!
# Exposing the actual tagged prover's initialization

With the hash table fixed, initialization starts at the corresponding canonical sponge. The
support extraction retains the actual returned salt, final messages, tables, and passive flag;
it assumes neither freshness nor absence of a monitored hit.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.TaggedInitialization

open TaggedFreshness CanonicalSpongeState
open OracleComp.PermutationProgramming.KilledProgramming

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

/-- The exact state returned by `DuplexSponge.start` when the hash answer is `root`. -/
def canonicalStart (root : Vector U (SpongeSize.C U)) : CanonicalDuplexSponge U where
  state := ((Vector.replicate (SpongeSize.R U) (0 : U)) ++ root).cast (by simp)
  absorbPos := 0
  squeezePos := Fin.last (SpongeSize.R U)

@[simp] theorem canonicalStart_absorbPos (root : Vector U (SpongeSize.C U)) :
    (canonicalStart root).absorbPos = 0 := rfl

@[simp] theorem canonicalStart_squeezePos (root : Vector U (SpongeSize.C U)) :
    (canonicalStart root).squeezePos = Fin.last (SpongeSize.R U) := rfl

@[simp] theorem canonicalStart_capacity (root : Vector U (SpongeSize.C U)) :
    capacitySegment (canonicalStart root).state = root := by
  exact capacitySegment_startState root (SpongeSize.R_plus_C_eq_N U)

/-- An initial oracle computation can be pulled in front of the entire actual tagged loop. -/
theorem run_bind_initial {A : Type}
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A)
    (next : A → OracleComp (TaggedExecution.spec StmtIn U) (CanonicalDuplexSponge U))
    (prv : P.PrvState 0) (i : Fin (n + 1)) :
    TaggedExecution.run P (oa >>= next) prv i = (do
      let a ← oa
      TaggedExecution.run P (next a) prv i) := by
  induction i using Fin.induction with
  | zero => simp [TaggedExecution.run]
  | succ i ih =>
    simp only [TaggedExecution.run, Fin.induction_succ] at ih ⊢
    rw [ih]
    simp only [bind_assoc]

variable [VCVCompatible U]

/-- `VCVCompatible` no longer exposes `SampleableType` by instance search; supply the same
canonical unit sampler as `ProgrammedSqueeze`. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

/-- A fixed hash answer returns the canonical start without altering either monitor component. -/
theorem simulateQ_hash_start
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (stmt : StmtIn) :
    simulateQ (taggedMonitor ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩)
      (TaggedExecution.hash (DuplexSponge.start stmt)) =
      pure (canonicalStart (hashTable stmt)) := by
  have hUpdate (state : CanonicalSpongeState U) :
      SpongeState.update (0 : CanonicalSpongeState U) state = state := rfl
  simp [TaggedExecution.hash, DuplexSponge.start, taggedMonitor,
    TaggedGame.auxiliaryImpl, canonicalStart, hUpdate]

/-- Pulling the fixed initial hash out of the loop preserves its complete monitored law. -/
theorem simulateQ_run_initializeSalt {δ : ℕ}
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (stmt : StmtIn) (salt : Vector U δ) (prv : P.PrvState 0) (i : Fin (n + 1)) :
    simulateQ (taggedMonitor ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩)
      (TaggedExecution.run P (TaggedExecution.initializeSalt stmt salt) prv i) =
    simulateQ (taggedMonitor ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩)
      (TaggedExecution.run P
        (TaggedExecution.normal ((canonicalStart (hashTable stmt)).absorb salt.toList))
        prv i) := by
  rw [TaggedExecution.initializeSalt, run_bind_initial, simulateQ_bind,
    simulateQ_hash_start, pure_bind]

/-- A supported actual salted NARG string comes from the canonical fixed-hash loop, with the same
salt, final messages, complete tables, and passive flag. No freshness premise is required. -/
theorem support_prover_fixed_hash (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (stmt : StmtIn) (wit : WitIn) (t : Tables (CanonicalSpongeState U)) (b : Bool)
    (z : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
      Tables (CanonicalSpongeState U) × Bool)
    (hz : z ∈ support ((simulateQ
      (taggedMonitor ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩)
      (TaggedExecution.prover δ P stmt wit)).run (t, b))) :
    ∃ final : TaggedExecution.RunState (U := U) P (Fin.last n) ×
        Tables (CanonicalSpongeState U) × Bool,
      final ∈ support ((simulateQ
        (taggedMonitor ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩)
        (TaggedExecution.run P
          (TaggedExecution.normal ((canonicalStart (hashTable stmt)).absorb z.1.1.toList))
          (P.input (stmt, wit)) (Fin.last n))).run (t, b)) ∧
      final.1.1 = z.1.2 ∧ final.2 = z.2 := by
  simp only [TaggedExecution.prover, simulateQ_bind, simulateQ_pure,
    simulateQ_tagged_coins, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨salt, hSalt, final, hRun, hResult⟩ := hz
  cases hResult
  have hSame : salt.2 = (t, b) := auxiliary_state_of_mem_support _ hSalt
  rw [hSame, simulateQ_run_initializeSalt] at hRun
  exact ⟨final, hRun, rfl, rfl⟩

end DuplexSpongeFS.ZeroKnowledge.TaggedInitialization
