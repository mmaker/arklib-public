/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Construction
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge

/-!
# Security correspondence for protocol-facing Fiat–Shamir

The structured duplex-sponge payload prover is exactly the prover used by the existing adaptive
zero-knowledge experiment. This is an equality of oracle computations, not merely their output
distributions. The zero-knowledge theorem therefore applies with the same hypotheses
and error bound. The source honest-verifier zero-knowledge predicate uses the compatibility view;
its dummy terminal reduction output is never part of the compiled NARG string.
The public byte-facing theorem transports this result through pure canonical serialization,
with the same simulator programming, aggregate query budget, and error bound.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

section ConstructionEquality

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U]

/-- The compatibility compiler exposes exactly the protocol-facing NARG-string generation
function with the same oracle order. -/
theorem InteractiveProver.duplexSpongeFiatShamirPayload_toNARGZKProver (δ : ℕ)
    (P : InteractiveProver oSpec StmtIn WitIn pSpec)
    (sampleSalt : OracleComp oSpec (Vector U δ)) :
    Reduction.NonInteractiveProver.toNARGZKProver
      (P.toReductionProver.duplexSpongeFiatShamir δ sampleSalt) =
      (P.duplexSpongeFiatShamir δ sampleSalt) := by
  funext stmt wit
  simp [Reduction.NonInteractiveProver.toNARGZKProver,
    Prover.duplexSpongeFiatShamir, InteractiveProver.duplexSpongeFiatShamir,
    Prover.generateDSFSPayload,
    InteractiveProver.toReductionProver]

variable [VCVCompatible StmtIn] [VCVCompatible U] [FinEnum U]
  [∀ i, VCVCompatible (pSpec.Challenge i)]

/-- Uniform-salt protocol NARG-string generation is the prover in the
DSFS ZK experiment. -/
theorem InteractiveProver.duplexSpongeFiatShamirPayload_eq_dsfsZKProverExec (δ : ℕ)
    (P : InteractiveProver unifSpec StmtIn WitIn pSpec) :
    (P.duplexSpongeFiatShamir (U := U) δ
      (uniformSample (Vector U δ) (h := DuplexSpongeFS.ZeroKnowledge.sampleableVector U δ))) =
      DuplexSpongeFS.ZeroKnowledge.dsfsZKProverExec (U := U) δ P.toReductionProver := by
  exact (P.duplexSpongeFiatShamirPayload_toNARGZKProver δ _).symm

end ConstructionEquality

section SecurityFamilies

variable {Statement Witness : Type} [VCVCompatible Statement]
  {roundCount : ℕ → ℕ → ℕ} {protocol : ∀ l n, ProtocolSpec (roundCount l n)}
  {alphabet : ℕ → ℕ → Type}
  [∀ l n, SpongeUnit (alphabet l n)] [∀ l n, VCVCompatible (alphabet l n)]
  [∀ l n, FinEnum (alphabet l n)]
  [∀ l n i, VCVCompatible ((protocol l n).Challenge i)]
  [codecs : ∀ l n, Codec (protocol l n) (alphabet l n)]
  (biases : ∀ l n, Codec.DecoderBias (codecs l n))
  (sizes : ∀ l n, SpongeSize (alphabet l n)) (saltLength : ℕ → ℕ → ℕ)
  (provers : ∀ l n, InteractiveProver unifSpec Statement Witness (protocol l n))
  (relation : Set (Statement × Witness)) (statementSize : Statement → ℕ)
  (ipError : ℕ → ℕ → Statement → ℝ) (sizeError : ℕ → ℕ → ℝ)
  (hsizeError : ∀ l n, 0 ≤ sizeError l n)
  (hbound : ∀ l n x w, (x, w) ∈ relation → statementSize x ≤ n →
    ipError l n x ≤ sizeError l n)
  (hnd : ∀ l n, DuplexSpongeFS.NondegenerateRounds (protocol l n))

include hsizeError hbound hnd in
/-- Adaptive zero knowledge for the compiled honest-verifier simulator. -/
theorem InteractiveProver.duplexSpongeFiatShamirPayload_zero_knowledge_withSimulator
    (viewSimulators : ∀ l n, Reduction.HonestVerifierSimulator Statement (protocol l n))
    (hHVZK : ∀ l n, Reduction.honestVerifierZeroKnowledgeWithSimulator (QueryImpl.id' unifSpec)
      (provers l n).toReductionProver (viewSimulators l n) relation
        (fun x => ENNReal.ofReal (ipError l n x))) :
    Reduction.adaptiveNARGZeroKnowledgeWithSimulator
      (fun l n => letI := sizes l n; duplexSpongeOracle Statement (alphabet l n))
      (fun l n => letI := sizes l n; DuplexSpongeOracleFamily.sample Statement (alphabet l n))
      (fun l n => letI := sizes l n; duplexSpongeOracleQueryImpl)
      (fun l n => letI := sizes l n; DuplexSpongeFS.ZeroKnowledge.dsfsProgrammedQueryImpl)
      (fun l n => letI := sizes l n
        fun stmt wit => (provers l n).duplexSpongeFiatShamir
          (U := alphabet l n) (saltLength l n)
          (uniformSample (Vector (alphabet l n) (saltLength l n))
            (h := DuplexSpongeFS.ZeroKnowledge.sampleableVector
                (alphabet l n) (saltLength l n))) stmt wit)
      relation statementSize
      (fun l n => letI := sizes l n
        DuplexSpongeFS.ZeroKnowledge.dsfsZKSimulator (U := alphabet l n)
          (saltLength l n) (viewSimulators l n))
      (fun l n t => letI := sizes l n
        ENNReal.ofReal (sizeError l n + DuplexSpongeFS.ZeroKnowledge.hyb0Hyb1MinError
          (pSpec := protocol l n) (U := alphabet l n) (saltLength l n) t +
        ∑ i, ((biases l n).bound i : ℝ))) := by
  have hProver :
      (fun l n => letI := sizes l n
        fun stmt wit => (provers l n).duplexSpongeFiatShamir
          (U := alphabet l n) (saltLength l n)
          (uniformSample (Vector (alphabet l n) (saltLength l n))
            (h := DuplexSpongeFS.ZeroKnowledge.sampleableVector
                (alphabet l n) (saltLength l n))) stmt wit) =
      (fun l n => letI := sizes l n
        DuplexSpongeFS.ZeroKnowledge.dsfsZKProverExec (U := alphabet l n) (saltLength l n)
          (provers l n).toReductionProver) := by
    funext l n
    let := sizes l n
    exact (provers l n).duplexSpongeFiatShamirPayload_eq_dsfsZKProverExec (saltLength l n)
  rw [hProver]
  exact DuplexSpongeFS.duplex_sponge_fiat_shamir_zero_knowledge_withSimulator biases sizes
    saltLength
    (fun l n => (provers l n).toReductionProver) relation statementSize
    ipError sizeError hsizeError hbound hnd viewSimulators hHVZK

include hsizeError hbound hnd in
/-- The protocol-facing payload prover satisfies parameterized adaptive zero knowledge with
DSFS's minimum bound and the supplied size-dependent honest-verifier error envelope. -/
theorem InteractiveProver.duplexSpongeFiatShamirPayload_zero_knowledge
    (hZK : ∀ l n, Reduction.honestVerifierZeroKnowledge (QueryImpl.id' unifSpec)
      (provers l n).toReductionProver relation
        (fun x => ENNReal.ofReal (ipError l n x))) :
    Reduction.adaptiveNARGZeroKnowledge
      (fun l n => letI := sizes l n; duplexSpongeOracle Statement (alphabet l n))
      (fun l n => letI := sizes l n; DuplexSpongeOracleFamily.sample Statement (alphabet l n))
      (fun l n => letI := sizes l n; duplexSpongeOracleQueryImpl)
      (fun l n => letI := sizes l n; DuplexSpongeFS.ZeroKnowledge.dsfsProgrammedQueryImpl)
      (fun l n => letI := sizes l n
        fun stmt wit => (provers l n).duplexSpongeFiatShamir
          (U := alphabet l n) (saltLength l n)
          (uniformSample (Vector (alphabet l n) (saltLength l n))
            (h := DuplexSpongeFS.ZeroKnowledge.sampleableVector
                (alphabet l n) (saltLength l n))) stmt wit)
      relation statementSize
      (fun l n t => letI := sizes l n
        ENNReal.ofReal (sizeError l n + DuplexSpongeFS.ZeroKnowledge.hyb0Hyb1MinError
          (pSpec := protocol l n) (U := alphabet l n) (saltLength l n) t +
        ∑ i, ((biases l n).bound i : ℝ))) := by
  classical
  choose viewSimulators hSim using hZK
  exact ⟨_, InteractiveProver.duplexSpongeFiatShamirPayload_zero_knowledge_withSimulator
    biases sizes saltLength provers relation statementSize ipError sizeError hsizeError hbound hnd
    viewSimulators hSim⟩

include hsizeError hbound hnd in
/-- Serialize the named simulator output and retain its oracle programming. -/
theorem InteractiveProver.duplexSpongeFiatShamir_zero_knowledge_withSimulator
    (serializers : ∀ l n,
      Serializer (DSFSTypedNARGString (protocol l n) (alphabet l n) (saltLength l n)))
    (viewSimulators : ∀ l n, Reduction.HonestVerifierSimulator Statement (protocol l n))
    (hHVZK : ∀ l n, Reduction.honestVerifierZeroKnowledgeWithSimulator (QueryImpl.id' unifSpec)
      (provers l n).toReductionProver (viewSimulators l n) relation
        (fun x => ENNReal.ofReal (ipError l n x))) :
    Reduction.adaptiveNARGZeroKnowledgeWithSimulator
      (fun l n => letI := sizes l n; duplexSpongeOracle Statement (alphabet l n))
      (fun l n => letI := sizes l n; DuplexSpongeOracleFamily.sample Statement (alphabet l n))
      (fun l n => letI := sizes l n; duplexSpongeOracleQueryImpl)
      (fun l n => letI := sizes l n; DuplexSpongeFS.ZeroKnowledge.dsfsProgrammedQueryImpl)
      (fun l n => letI := sizes l n
        fun stmt wit => (serializers l n).serialize <$>
          (provers l n).duplexSpongeFiatShamir (U := alphabet l n) (saltLength l n)
            (uniformSample (Vector (alphabet l n) (saltLength l n))
              (h := DuplexSpongeFS.ZeroKnowledge.sampleableVector
                (alphabet l n) (saltLength l n))) stmt wit)
      relation statementSize
      (fun l n stmt => letI := sizes l n
        (fun result => ((serializers l n).serialize result.1, result.2)) <$>
          DuplexSpongeFS.ZeroKnowledge.dsfsZKSimulator (U := alphabet l n)
            (saltLength l n) (viewSimulators l n) stmt)
      (fun l n t => letI := sizes l n
        ENNReal.ofReal (sizeError l n + DuplexSpongeFS.ZeroKnowledge.hyb0Hyb1MinError
          (pSpec := protocol l n) (U := alphabet l n) (saltLength l n) t +
        ∑ i, ((biases l n).bound i : ℝ))) := by
  have h := InteractiveProver.duplexSpongeFiatShamirPayload_zero_knowledge_withSimulator
    biases sizes saltLength provers relation statementSize ipError sizeError
    hsizeError hbound hnd viewSimulators hHVZK
  exact h.map (fun l n => (serializers l n).serialize)

include hsizeError hbound hnd in
/-- Pure canonical serialization preserves parameterized adaptive DSFS zero knowledge,
including its simulator programming, instance-size guard, and aggregate query budget. -/
theorem InteractiveProver.duplexSpongeFiatShamir_zero_knowledge
    (serializers : ∀ l n,
      Serializer (DSFSTypedNARGString (protocol l n) (alphabet l n) (saltLength l n)))
    (hZK : ∀ l n, Reduction.honestVerifierZeroKnowledge (QueryImpl.id' unifSpec)
      (provers l n).toReductionProver relation
        (fun x => ENNReal.ofReal (ipError l n x))) :
    Reduction.adaptiveNARGZeroKnowledge
      (fun l n => letI := sizes l n; duplexSpongeOracle Statement (alphabet l n))
      (fun l n => letI := sizes l n; DuplexSpongeOracleFamily.sample Statement (alphabet l n))
      (fun l n => letI := sizes l n; duplexSpongeOracleQueryImpl)
      (fun l n => letI := sizes l n; DuplexSpongeFS.ZeroKnowledge.dsfsProgrammedQueryImpl)
      (fun l n => letI := sizes l n
        fun stmt wit => (serializers l n).serialize <$>
          (provers l n).duplexSpongeFiatShamir (U := alphabet l n) (saltLength l n)
            (uniformSample (Vector (alphabet l n) (saltLength l n))
              (h := DuplexSpongeFS.ZeroKnowledge.sampleableVector
                (alphabet l n) (saltLength l n))) stmt wit)
      relation statementSize
      (fun l n t => letI := sizes l n
        ENNReal.ofReal (sizeError l n + DuplexSpongeFS.ZeroKnowledge.hyb0Hyb1MinError
          (pSpec := protocol l n) (U := alphabet l n) (saltLength l n) t +
        ∑ i, ((biases l n).bound i : ℝ))) := by
  classical
  choose viewSimulators hSim using hZK
  exact ⟨_, InteractiveProver.duplexSpongeFiatShamir_zero_knowledge_withSimulator
    biases sizes saltLength provers relation statementSize ipError sizeError hsizeError hbound hnd
    serializers viewSimulators hSim⟩

end SecurityFamilies
