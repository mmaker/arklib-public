/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.Executable
import VCVio.OracleComp.RunIO

/-! # Runtime regression for the executable DSFS zero-knowledge simulator -/

open OracleComp OracleSpec ProtocolSpec DuplexSpongeFS

namespace ExecutableZeroKnowledgeTest

open DuplexSpongeFS.ZeroKnowledge
local instance : SpongeSize UInt8 where
  N := 4
  R := 2

local instance : Codec !p[] UInt8 where
  proverMessageSize i := i.1.elim0
  verifierMessageSize i := i.1.elim0
  encode i := i.1.elim0
  decode i := i.1.elim0
  encode_injective i := i.1.elim0
  decode_surjective i := i.1.elim0

instance : VCVCompatible Unit where
instance : VCVCompatible UInt8 where
instance : VCVCompatible Bool where

private def viewSimulator : Reduction.HonestVerifierSimulator Unit !p[] :=
  fun stmt => pure (stmt, default)

private def publicImpl : QueryImpl (duplexSpongeOracle Unit UInt8) ProbComp where
  toFun
    | .inl _ => pure (Vector.replicate (SpongeSize.C UInt8) 0)
    | .inr (.inl state) => pure state
    | .inr (.inr state) => pure state

def checkRuntime : IO Unit := do
  let (output, program) ← OracleComp.runIO <|
    simulateQ (QueryImpl.id' unifSpec + publicImpl)
      (dsfsZKSimulator (pSpec := !p[]) (U := UInt8) 1 viewSimulator ())
  unless output.1.toList.length == 1 && program.isEmpty do
    throw (IO.userError "executable DSFS simulator returned the wrong salt or program")

namespace Tiny

instance : Zero Bool := ⟨false⟩
instance : SpongeUnit Bool where
instance : SpongeSize Bool where
  N := 2
  R := 1

abbrev spec : ProtocolSpec 2 :=
  ⟨!v[.V_to_P, .P_to_V], fun _ => Bool⟩

instance : Codec spec Bool where
  proverMessageSize _ := 1
  verifierMessageSize _ := 1
  encode _ b := #v[b]
  encode_injective _ a b h := by
    have := congrArg (fun v : Vector Bool 1 => v[0]) h
    simpa using this
  decode _ v := v[0]
  decode_surjective _ b := ⟨#v[b], rfl⟩

private def viewSimulator : Reduction.HonestVerifierSimulator Unit spec :=
  fun stmt => pure (stmt, default)

private def publicImpl : QueryImpl (duplexSpongeOracle Unit Bool) ProbComp where
  toFun
    | .inl _ => pure (Vector.replicate (SpongeSize.C Bool) false)
    | .inr (.inl state) => pure state
    | .inr (.inr state) => pure state

def checkProgrammedRound : IO Unit := do
  let (_, program) ← OracleComp.runIO <|
    simulateQ (QueryImpl.id' unifSpec + publicImpl)
      (dsfsZKSimulator (pSpec := spec) (U := Bool) 0 viewSimulator ())
  match program with
  | [(input, output)] =>
    unless (Codec.decode (pSpec := spec) ⟨⟨0, by omega⟩, by decide⟩ #v[output[0]]) ==
        false do
      throw (IO.userError "programmed rate block did not decode to the simulated challenge")
    let realization : DuplexSpongeOracleFamily Unit Bool :=
      (⟨fun _ => Vector.replicate (SpongeSize.C Bool) false⟩, Equiv.refl _)
    let impl := dsfsProgrammedQueryImpl realization program
    let forward ← OracleComp.runIO <| impl (.inr (.inl input))
    let inverse ← OracleComp.runIO <| impl (.inr (.inr output))
    unless forward == output && inverse == input do
      throw (IO.userError "installed program did not answer forward and inverse queries")
  | _ => throw (IO.userError "two-round simulator did not produce one program edge")

end Tiny

end ExecutableZeroKnowledgeTest

def main : IO Unit := do
  ExecutableZeroKnowledgeTest.checkRuntime
  ExecutableZeroKnowledgeTest.Tiny.checkProgrammedRound
