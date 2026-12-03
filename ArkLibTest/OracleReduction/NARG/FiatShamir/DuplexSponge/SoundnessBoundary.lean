/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Soundness

/-!
# DSFS soundness boundary clients

The smallest alternating schedule and a query-free prover satisfy the nondegeneracy and
query-bound premises together. The numerical examples guard the lower-round boundary of the
historical four-hybrid arithmetic: its proposed polynomial comparison fails at one rate block.
-/

open OracleComp OracleSpec ProtocolSpec DuplexSpongeFS DuplexSpongeFS.KeyLemma

namespace DuplexSpongeFS.SoundnessBoundaryTest

local instance : SpongeUnit (Fin 2) where
  zero := 0

local instance : SpongeSize (Fin 2) where
  N := 2
  R := 1

def pSpec : ProtocolSpec 2 where
  dir := ![.P_to_V, .V_to_P]
  «Type» := fun _ => Vector (Fin 2) 1

local instance : Codec pSpec (Fin 2) where
  proverMessageSize := fun _ => 1
  verifierMessageSize := fun _ => 1
  encode := fun _ x => x
  encode_injective := fun _ => Function.injective_id
  decode := fun _ x => x
  decode_surjective := fun _ => Function.surjective_id

theorem pSpec_nondegenerate : NondegenerateRounds pSpec where
  hasProverMessage := ⟨⟨0, rfl⟩⟩
  hasVerifierMessage := ⟨⟨1, rfl⟩⟩
  proverMessagePos := fun _ => Nat.one_pos
  verifierMessagePos := fun _ => Nat.one_pos
  noAdjacentVerifierMessages := by decide
  noAdjacentProverMessages := by decide

def queryFreeProver : MaliciousProver []ₒ pSpec Unit (Fin 2) 1 :=
  pure ((), (#v[0], fun _ => #v[0]))

theorem queryFreeProver_queryBound : IsProverQueryBound queryFreeProver 0 0 0 := by
  delta IsProverQueryBound
  exact ⟨trivial, trivial, trivial⟩

example : IsProverQueryBound queryFreeProver 0 0 0 ∧ NondegenerateRounds pSpec :=
  ⟨queryFreeProver_queryBound, pSpec_nondegenerate⟩

def verifierStartingSpec : ProtocolSpec 2 where
  dir := ![.V_to_P, .P_to_V]
  «Type» := fun _ => Vector (Fin 2) 1

local instance : HasProverMessageSize verifierStartingSpec := ⟨fun _ => 1⟩
local instance : HasVerifierMessageSize verifierStartingSpec := ⟨fun _ => 1⟩

example : NondegenerateRounds verifierStartingSpec where
  hasProverMessage := ⟨⟨1, rfl⟩⟩
  hasVerifierMessage := ⟨⟨0, rfl⟩⟩
  proverMessagePos := fun _ => Nat.one_pos
  verifierMessagePos := fun _ => Nat.one_pos
  noAdjacentVerifierMessages := by decide
  noAdjacentProverMessages := by decide

-- An initial verifier challenge has no prior prover block, yet starts an absorb boundary.
example : Backtrack.roundProverMessageChars (pSpec := verifierStartingSpec) ⟨0, rfl⟩ = 0 ∧
    Backtrack.roundHasAbsorbBoundary (pSpec := verifierStartingSpec) ⟨0, rfl⟩ := by decide

example : Backtrack.walkPos (pSpec := verifierStartingSpec) (U := Fin 2) 0 1 = (1, 0, 1) := by
  decide

example : ¬ (2 * ((0 : ℝ) + 2) ^ 2 + 2 * ((0 : ℝ) ^ 2 + 2 * 2 * (2 * 0 + 2)) +
    2 * ((0 : ℝ) + 2) ^ 2 ≤ 7 * (0 : ℝ) ^ 2 + 28 * 2 * 0 + 14 * 2 ^ 2 - 3 * 0 - 13 * 2) := by
  norm_num

end DuplexSpongeFS.SoundnessBoundaryTest
