/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Security.PrivateCoins
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.SimulationHybrids
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.HybridZeroOne
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.MessageLaw


/-!
# Zero knowledge of the DSFS compiler for interactive proofs

Terminal sponge operations are erased at the level of NARG-string distributions. The public
oracle realization stays fixed throughout both adversarial stages, so this erasure preserves
the adaptive experiment and its bound.

## Supported public result

The parameterized minimum-bound theorem is in `Security/ZeroKnowledge.lean`; its entropy
refinement is in `Security/Entropy.lean`. This module contains their supporting arguments.

The public theorem `duplex_sponge_fiat_shamir_zero_knowledge` assembles the minimum
first-transition bound with the simulation estimates and quantifies over public parameters.

## Proof strategy

Compose the proved first-transition estimate with the existing Hybrid 1--4 suffix.
The first-transition bound counts salt, prover-message, and verifier-message rate blocks: with
`K = t + ⌈δ/r⌉ + L_P + L_V`, its error is `min 1 (t / |Σ|^δ + K² / |Σ|^c)`.
It includes honest internal permutation calls, and the codec term is
the sum of per-round TV errors. Neither the first-transition estimate nor a bad-event bound
is assumed as a premise.

`Codec.decodingBias` now stores the per-round total-variation bound directly, so the codec term
is the plain sum `∑ i, decodingBias i`. An earlier revision halved it, which was correct only
against the superseded unhalved `L₁` reading of `decode_isBiased`.

The result fixes the protocol, alphabet, sponge size and codec. One uniform honest-view error
bounds the interactive simulation over the chosen relation; one DSFS simulator works for all
query budgets. No polynomial running time is formalized.

## References

* [Chiesa, A. and Orrù, M., *A Fiat--Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section


open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS

open ZeroKnowledge

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn U : Type}
  [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U]
  [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Challenge i)]

namespace ZeroKnowledge

/-- Erasing terminal prover work preserves the complete adaptive real experiment, including
an arbitrary second adversarial stage against the same fixed public oracle. -/
theorem proof_realExp_evalDist (δ : ℕ)
    (prover : Prover unifSpec StmtIn WitIn Bool Unit pSpec)
    {Output : Type} [MeasurableSpace Output] {admissible : StmtIn → WitIn → Prop}
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U)
      StmtIn WitIn (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible) :
    𝒟[Reduction.adaptiveNARGZKRealExp (DuplexSpongeOracleFamily.sample StmtIn U)
      duplexSpongeOracleQueryImpl (dsfsZKProver (U := U) δ prover) adversary] =
    𝒟[hyb0Exp δ (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl
       prover adversary] := by
  unfold hyb0Exp Reduction.adaptiveNARGZKRealExp
  refine evalDist_bind_congr _ _ _ fun realization => ?_
  refine evalDist_bind_congr _ _ _ fun choice => ?_
  refine (EvalDistEq.bind_left (.of_forall_prEvent_eq fun event => ?_) _).evalDist_eq
  let fixed : QueryImpl (duplexSpongeOracle StmtIn U) Id := ⟨fun q =>
    match q with
    | .inl q => realization.1 q
    | .inr (.inl q) => realization.2 q
    | .inr (.inr q) => realization.2.symm q⟩
  have hi : QueryImpl.id' unifSpec + duplexSpongeOracleQueryImpl realization =
      ScheduledExecution.interp (QueryImpl.id' unifSpec) fixed := by
    apply QueryImpl.ext
    intro q
    rcases q with q | q
    · rfl
    · rcases q with q | q
      · rfl
      · rcases q <;> rfl
  simp only [dsfsZKProver, Reduction.NonInteractiveProver.toNARGZKProver,
    referenceZKProver]
  rw [hi]
  exact ProofExecution.proof_prover_messages prover (QueryImpl.id' unifSpec) fixed δ
    (uniformSample (Vector U δ) (h := (SampleableType.ofFintype _)))
    choice.1.1.1 choice.1.1.2 event

end ZeroKnowledge

end DuplexSpongeFS
