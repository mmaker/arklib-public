/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
import ArkLib.Data.Hash.DuplexSponge.Initialization
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.QueryBounds

/-! # Concrete Spongefish byte initialization -/

open OracleComp OracleSpec

namespace SpongefishKeccak

local instance : SpongeSize UInt8 where
  N := 200
  R := 136

def initializeSession (sid : Vector UInt8 32) :
    OracleComp (forwardPermutationOracle (CanonicalSpongeState UInt8))
      (CanonicalDuplexSponge UInt8) :=
  (DuplexSponge.zeroStart (U := UInt8)).absorb sid.toList

theorem initializeSession_query_bound (sid : Vector UInt8 32) :
    IsTotalQueryBound (initializeSession sid) 0 := by
  have h := DuplexSpongeFS.QueryBounds.isTotalQueryBound_absorb
    (DuplexSponge.zeroStart (U := UInt8)) sid.toList
  have hR : SpongeSize.R UInt8 = 136 := rfl
  simpa [initializeSession, Vector.length_toList,
    DuplexSpongeFS.QueryBounds.duplexOpQueryCount_eq_div, DuplexSponge.zeroStart,
    hR] using h

private def initializedTestSession : CanonicalDuplexSponge UInt8 :=
  Id.run (simulateQ (⟨fun state => pure state⟩ :
    QueryImpl (forwardPermutationOracle (CanonicalSpongeState UInt8)) Id)
    (initializeSession (Vector.replicate 32 (1 : UInt8))))

example : initializedTestSession.absorbPos.val = 32 := by decide
example : initializedTestSession.squeezePos.val = 136 := by decide
example : initializedTestSession.state[0] = (1 : UInt8) := by decide
example : initializedTestSession.state[31] = (1 : UInt8) := by decide
example : initializedTestSession.state[32] = (0 : UInt8) := by decide
example : initializedTestSession.state[136] = (0 : UInt8) := by decide
example : initializedTestSession.state[199] = (0 : UInt8) := by decide

end SpongefishKeccak
