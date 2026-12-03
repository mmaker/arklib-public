/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge

/-!
# Parameterized zero-knowledge clients

The named DSFS simulator satisfies the parameterized zero-knowledge definition, including
its instance-size restriction and aggregate query budget. Generic parameterized-oracle and
query-budget boundary tests live in `ZeroKnowledge.lean`.
-/

open OracleComp OracleSpec ProtocolSpec Reduction

namespace ParameterizedZeroKnowledgeTest

section DSFS

open DuplexSpongeFS DuplexSpongeFS.ZeroKnowledge

variable {rounds : ℕ} {pSpec : ProtocolSpec rounds} {Statement Witness U : Type}
  [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U]
  [VCVCompatible Statement] [VCVCompatible U] [FinEnum U]
  [∀ i, VCVCompatible (pSpec.Challenge i)]

-- The existing DSFS proof supplies the same named simulator, error, and sampler at every
-- public parameter. Only the set of adversarially chosen instances is restricted by sizeBound.
example (saltLength : ℕ)
    (bias : Codec.DecoderBias codec)
    (ipProver : Prover unifSpec Statement Witness Bool Unit pSpec)
    (relation : Set (Statement × Witness)) (statementSize : Statement → ℕ)
    (zIP : ℝ) (hzIP : 0 ≤ zIP)
    (viewSimulator : HonestVerifierSimulator Statement pSpec)
    (hHVZK : ∀ stmt wit, (stmt, wit) ∈ relation →
      discreteTVDist
        (honestVerifierView (QueryImpl.id' unifSpec) ipProver stmt wit)
        (viewSimulator stmt) ≤ zIP)
    (hnd : NondegenerateRounds pSpec) :
    adaptiveNARGZeroKnowledge
      (fun _ _ => duplexSpongeOracle Statement U)
      (fun _ _ => DuplexSpongeOracleFamily.sample Statement U)
      (fun _ _ => duplexSpongeOracleQueryImpl)
      (fun _ _ => dsfsProgrammedQueryImpl)
      (fun _ _ => dsfsZKProverExec (U := U) saltLength ipProver)
      relation statementSize
      (fun _ _ t => ENNReal.ofReal
        (zIP + hyb0Hyb1MinError (pSpec := pSpec) (U := U) saltLength t +
          ∑ i, (bias.bound i : ℝ))) := by
  refine ⟨fun _ _ => dsfsZKSimulator (pSpec := pSpec) (U := U) saltLength viewSimulator, ?_⟩
  exact duplex_sponge_fiat_shamir_zero_knowledge_withSimulator
    (protocol := fun _ _ => pSpec) (alphabet := fun _ _ => U)
    (fun _ _ => bias) (fun _ _ => inferInstance) (fun _ _ => saltLength)
    (fun _ _ => ipProver)
    relation statementSize (fun _ _ _ => zIP) (fun _ _ => zIP)
    (fun _ _ => hzIP) (fun _ _ _ _ _ _ => le_rfl) (fun _ _ => hnd)
    (fun _ _ => viewSimulator)
    (fun _ _ stmt wit hrel => ENNReal.ofReal_le_ofReal (hHVZK stmt wit hrel))

end DSFS

end ParameterizedZeroKnowledgeTest
