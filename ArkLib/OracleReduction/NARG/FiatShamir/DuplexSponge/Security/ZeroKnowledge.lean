/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.RealExperiment
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.HybridZeroOneLinear
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.Executable

/-!
# Adaptive zero knowledge of duplex-sponge Fiat–Shamir

Public security endpoint for the salt-length-parameterized construction.
Supporting execution laws and hybrid arguments live in `Security/ZeroKnowledge/`.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS

open ProofExecution

section ParameterFamilies

open ZeroKnowledge

variable {Statement Witness : Type} [VCVCompatible Statement]
  {roundCount : ℕ → ℕ → ℕ} {protocol : ∀ l n, ProtocolSpec (roundCount l n)}
  {alphabet : ℕ → ℕ → Type}
  [∀ l n, SpongeUnit (alphabet l n)] [∀ l n, VCVCompatible (alphabet l n)]
  [∀ l n i, VCVCompatible ((protocol l n).Challenge i)]
  [codecs : ∀ l n, Codec (protocol l n) (alphabet l n)]
  (biases : ∀ l n, Codec.DecoderBias (codecs l n))
  (sizes : ∀ l n, SpongeSize (alphabet l n)) (saltLength : ℕ → ℕ → ℕ)
  (provers : ∀ l n, Prover unifSpec Statement Witness Bool Unit (protocol l n))
  (relation : Set (Statement × Witness)) (statementSize : Statement → ℕ)
  (ipError : ℕ → ℕ → Statement → ℝ) (sizeError : ℕ → ℕ → ℝ)
  (hsizeError : ∀ l n, 0 ≤ sizeError l n)
  (hbound : ∀ l n x w, (x, w) ∈ relation → statementSize x ≤ n →
    ipError l n x ≤ sizeError l n)
  (hnd : ∀ l n, NondegenerateRounds (protocol l n))

include hsizeError hbound hnd in
/-- Adaptive DSFS zero knowledge with the executable simulator and concrete coin enumerations. -/
theorem duplex_sponge_fiat_shamir_zero_knowledge_withSimulator
    [∀ l n, FinEnum (alphabet l n)] [∀ l n, Nonempty (alphabet l n)]
    (viewSimulators : ∀ l n, Reduction.HonestVerifierSimulator Statement (protocol l n))
    (hHVZK : ∀ l n, Reduction.honestVerifierZeroKnowledgeWithSimulator
      (QueryImpl.id' unifSpec) (provers l n) (viewSimulators l n) relation
        (fun x => ENNReal.ofReal (ipError l n x))) :
    Reduction.adaptiveNARGZeroKnowledgeWithSimulator
      (fun l n => letI := sizes l n; duplexSpongeOracle Statement (alphabet l n))
      (fun l n => letI := sizes l n; DuplexSpongeOracleFamily.sample Statement (alphabet l n))
      (fun l n => letI := sizes l n; duplexSpongeOracleQueryImpl)
      (fun l n => letI := sizes l n; dsfsProgrammedQueryImpl)
      (fun l n => letI := sizes l n; dsfsZKProverExec (U := alphabet l n)
        (saltLength l n) (provers l n)) relation statementSize
      (fun l n => letI := sizes l n; dsfsZKSimulator (U := alphabet l n)
        (saltLength l n) (viewSimulators l n))
      (fun l n t => letI := sizes l n;
        ENNReal.ofReal (sizeError l n + hyb0Hyb1MinError (pSpec := protocol l n) (U := alphabet l n)
          (saltLength l n) t + ∑ i, ((biases l n).bound i : ℝ))) := by
  intro l n t Output adversary hQueries
  let := sizes l n
  let : MeasurableSpace Output := ⊤
  rw [discreteTVDist.congr_evalDistEq
    (adaptiveNARGZKRealExp_exec_law (pSpec := protocol l n) (U := alphabet l n)
      (saltLength l n) (provers l n)
      (DuplexSpongeOracleFamily.sample Statement (alphabet l n))
      duplexSpongeOracleQueryImpl adversary) .rfl]
  rw [discreteTVDist.congr_evalDistEq (evalDistEq_iff_evalDist_eq.mpr
    (proof_realExp_evalDist (saltLength l n) (provers l n) adversary)) .rfl]
  apply ENNReal.ofReal_le_ofReal
  exact reference_adaptiveNARG_zeroKnowledgeWithSimulator_of_hybrid_bound
    (U := alphabet l n) (bias := biases l n) (saltLength l n) (provers l n)
    {xw | xw ∈ relation ∧ statementSize xw.1 ≤ n} (sizeError l n)
    (hyb0Hyb1MinError (pSpec := protocol l n) (U := alphabet l n) (saltLength l n))
    (hsizeError l n) (viewSimulators l n)
    (fun x w hxw => (ENNReal.ofReal_le_ofReal_iff (hsizeError l n)).mp
      ((hHVZK l n x w hxw.1).trans (ENNReal.ofReal_le_ofReal (hbound l n x w hxw.1 hxw.2))))
    (fun _t _Output adversary hBudget =>
      discreteTVDist_hyb0Exp_hyb1Exp_le_min (saltLength l n) (provers l n) adversary
        (hnd l n) (TaggedGame.prefix_bound_of_aggregate adversary hBudget))
    t Output adversary hQueries

include hsizeError hbound hnd in
/-- Existential adaptive DSFS zero knowledge with an executable simulator witness. -/
theorem duplex_sponge_fiat_shamir_zero_knowledge
    [∀ l n, FinEnum (alphabet l n)] [∀ l n, Nonempty (alphabet l n)]
    (hHVZK : ∀ l n, Reduction.honestVerifierZeroKnowledge
      (QueryImpl.id' unifSpec) (provers l n) relation
        (fun x => ENNReal.ofReal (ipError l n x))) :
    Reduction.adaptiveNARGZeroKnowledge
      (fun l n => letI := sizes l n; duplexSpongeOracle Statement (alphabet l n))
      (fun l n => letI := sizes l n; DuplexSpongeOracleFamily.sample Statement (alphabet l n))
      (fun l n => letI := sizes l n; duplexSpongeOracleQueryImpl)
      (fun l n => letI := sizes l n; dsfsProgrammedQueryImpl)
      (fun l n => letI := sizes l n; dsfsZKProverExec (U := alphabet l n)
        (saltLength l n) (provers l n)) relation statementSize
      (fun l n t => letI := sizes l n;
        ENNReal.ofReal (sizeError l n + hyb0Hyb1MinError (pSpec := protocol l n) (U := alphabet l n)
          (saltLength l n) t + ∑ i, ((biases l n).bound i : ℝ))) := by
  classical
  choose viewSimulators hSim using hHVZK
  exact ⟨_, duplex_sponge_fiat_shamir_zero_knowledge_withSimulator
    biases sizes saltLength provers relation statementSize ipError sizeError hsizeError hbound hnd
    viewSimulators hSim⟩

end ParameterFamilies

end DuplexSpongeFS
