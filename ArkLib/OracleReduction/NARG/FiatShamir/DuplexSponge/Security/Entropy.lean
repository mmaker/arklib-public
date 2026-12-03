/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.UnsaltedHybrid

/-!
# First-message entropy refinement of duplex-sponge Fiat-Shamir zero knowledge

This is a refinement of the same salt-length-parameterized construction. With no salt entropy,
the first prover message supplies a point-probability bound; with positive salt length, the
standard salt-based estimate applies. There is no separate zero-length construction or theorem
family. Both cases preserve the optimized prover and the same salt-bearing NARG metadata type.

## References

* [Chiesa, A. and Orrù, M., *A Fiat-Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS

open ZeroKnowledge

section FirstMessageError

variable {n : ℕ} {pSpec : ProtocolSpec (n + 1)} {StmtIn WitIn U : Type}
  [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U]
  [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Challenge i)]

/-- First-transition estimate for the unified construction, refined by first-message entropy
when the salt length is zero:
`F₀(t) = min{1, tμ + (t + L_P + L_V)² / |Σ|^c}`.
Here `Σ = U`, `c` is the capacity, and `L_P, L_V` count rate blocks, rounding up each message.
The parameter `μ` bounds each first-message probability for every admissible input, not entropy.
Positive salt lengths use the standard private-salt estimate `hyb0Hyb1Error`. -/
def firstProverMessageEntropyError (saltLength : ℕ) (μ : NNReal) (t : ℕ) : ℝ :=
  if saltLength = 0 then unsaltedHyb0Hyb1Error (pSpec := pSpec) (U := U) μ t
  else hyb0Hyb1Error (pSpec := pSpec) (U := U) saltLength t

end FirstMessageError

section SecurityFamilies

variable {Statement Witness : Type} [VCVCompatible Statement]
  {roundCount : ℕ → ℕ → ℕ} {protocol : ∀ l n, ProtocolSpec (roundCount l n + 1)}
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
  (hRounds : ∀ l n, NondegenerateRounds (protocol l n))
  (hFirst : ∀ l n, (protocol l n).StartsWithProverMessage)
  (μ : ℕ → ℕ → NNReal)
  (hMessage : ∀ l n, (provers l n).FirstMessageProbabilityBound (hFirst l n) relation (μ l n))

include hsizeError hbound hRounds hFirst hMessage in
/-- Hybrid-proof reduction for the executable simulator and the reference prover. -/
private theorem entropyZeroKnowledgeProofModel
    [∀ l n, FinEnum (alphabet l n)]
    (viewSimulators : ∀ l n, Reduction.HonestVerifierSimulator Statement (protocol l n))
    (hSim : ∀ l n, Reduction.honestVerifierZeroKnowledgeWithSimulator
      (QueryImpl.id' unifSpec) (provers l n) (viewSimulators l n) relation
        (fun x => ENNReal.ofReal (ipError l n x))) :
    Reduction.adaptiveNARGZeroKnowledgeWithSimulator
      (fun l n => letI := sizes l n; duplexSpongeOracle Statement (alphabet l n))
      (fun l n => letI := sizes l n; DuplexSpongeOracleFamily.sample Statement (alphabet l n))
      (fun l n => letI := sizes l n; duplexSpongeOracleQueryImpl)
      (fun l n => letI := sizes l n; dsfsProgrammedQueryImpl)
      (fun l n => letI := sizes l n
        dsfsZKProver (U := alphabet l n) (saltLength l n) (provers l n))
      relation statementSize
      (fun l n => letI := sizes l n
        DuplexSpongeFS.ZeroKnowledge.dsfsZKSimulator (U := alphabet l n)
          (saltLength l n) (viewSimulators l n))
      (fun l n t => letI := sizes l n
        ENNReal.ofReal (sizeError l n + firstProverMessageEntropyError
          (pSpec := protocol l n) (U := alphabet l n) (saltLength l n) (μ l n) t +
        ∑ i, ((biases l n).bound i : ℝ))) := by
  classical
  intro l n
  let := sizes l n
  dsimp only
  generalize saltLength l n = δ
  intro t Output adversary hQueries
  have hView : ∀ x w, (x, w) ∈ relation ∧ statementSize x ≤ n →
      discreteTVDist
        (Reduction.honestVerifierView (QueryImpl.id' unifSpec) (provers l n) x w)
        (viewSimulators l n x) ≤ sizeError l n :=
    fun x w hPair => (ENNReal.ofReal_le_ofReal_iff (hsizeError l n)).mp
      ((hSim l n x w hPair.1).trans (ENNReal.ofReal_le_ofReal (hbound l n x w hPair.1 hPair.2)))
  apply ENNReal.ofReal_le_ofReal
  by_cases hLength : δ = 0
  · subst δ
    have hMessage' : (provers l n).FirstMessageProbabilityBound (hFirst l n)
        {xw | xw ∈ relation ∧ statementSize xw.1 ≤ n} (μ l n) :=
      fun x w hPair a => hMessage l n x w hPair.1 a
    have bound := reference_adaptiveNARG_zeroKnowledgeWithSimulator_of_hybrid_bound
      (U := alphabet l n) (bias := biases l n) 0 (provers l n)
      {xw | xw ∈ relation ∧ statementSize xw.1 ≤ n} (sizeError l n)
      (unsaltedHyb0Hyb1Error (pSpec := protocol l n) (U := alphabet l n) (μ l n))
      (hsizeError l n) (viewSimulators l n) hView
      (fun _t _Output adversary hBudget =>
        unsalted_discreteTVDist_real_programmed_le (provers l n) adversary (hRounds l n)
          (hFirst l n) (μ l n) hMessage'
          (TaggedGame.prefix_bound_of_aggregate adversary hBudget)) t
    let : MeasurableSpace Output := ⊤
    rw [discreteTVDist.congr_evalDistEq
      (evalDistEq_iff_evalDist_eq.mpr (proof_realExp_evalDist 0 (provers l n) adversary)) .rfl]
    simpa [firstProverMessageEntropyError, simulationReductionBound, hyb0Exp] using
      bound Output adversary hQueries
  · let : MeasurableSpace Output := ⊤
    rw [discreteTVDist.congr_evalDistEq
      (evalDistEq_iff_evalDist_eq.mpr (proof_realExp_evalDist δ (provers l n) adversary)) .rfl]
    have bound := reference_adaptiveNARG_zeroKnowledgeWithSimulator_of_hybrid_bound
      (U := alphabet l n) (bias := biases l n) δ (provers l n)
      {xw | xw ∈ relation ∧ statementSize xw.1 ≤ n} (sizeError l n)
      (hyb0Hyb1Error (pSpec := protocol l n) (U := alphabet l n) δ)
      (hsizeError l n) (viewSimulators l n) hView
      (fun _t _Output adversary hBudget =>
        discreteTVDist_hyb0Exp_hyb1Exp_le δ (provers l n) adversary (hRounds l n)
          (TaggedGame.prefix_bound_of_aggregate adversary hBudget))
      t Output adversary hQueries
    simpa only [firstProverMessageEntropyError, ite_eq_right hLength,
      simulationReductionBound, hyb0Exp] using bound

include hsizeError hbound hRounds hFirst hMessage in
/-- The first-message refinement with the named executable simulator. -/
theorem duplex_sponge_fiat_shamir_zero_knowledge_of_first_prover_message_entropy_withSimulator
    [∀ l n, FinEnum (alphabet l n)]
    (viewSimulators : ∀ l n, Reduction.HonestVerifierSimulator Statement (protocol l n))
    (hSim : ∀ l n, Reduction.honestVerifierZeroKnowledgeWithSimulator
      (QueryImpl.id' unifSpec) (provers l n) (viewSimulators l n) relation
        (fun x => ENNReal.ofReal (ipError l n x))) :
    Reduction.adaptiveNARGZeroKnowledgeWithSimulator
      (fun l n => letI := sizes l n; duplexSpongeOracle Statement (alphabet l n))
      (fun l n => letI := sizes l n; DuplexSpongeOracleFamily.sample Statement (alphabet l n))
      (fun l n => letI := sizes l n; duplexSpongeOracleQueryImpl)
      (fun l n => letI := sizes l n; dsfsProgrammedQueryImpl)
      (fun l n => letI := sizes l n
        dsfsZKProverExec (U := alphabet l n) (saltLength l n) (provers l n))
      relation statementSize
      (fun l n => letI := sizes l n
        DuplexSpongeFS.ZeroKnowledge.dsfsZKSimulator (U := alphabet l n)
          (saltLength l n) (viewSimulators l n))
      (fun l n t => letI := sizes l n
        ENNReal.ofReal (sizeError l n + firstProverMessageEntropyError
          (pSpec := protocol l n) (U := alphabet l n) (saltLength l n) (μ l n) t +
        ∑ i, ((biases l n).bound i : ℝ))) := by
  intro l n t Output adversary hQueries
  let := sizes l n
  have h := entropyZeroKnowledgeProofModel
    (protocol := protocol) (alphabet := alphabet) biases sizes saltLength provers
    relation statementSize ipError sizeError hsizeError hbound hRounds hFirst μ hMessage
    viewSimulators hSim l n t Output adversary hQueries
  rw [discreteTVDist.congr_evalDistEq
    (ZeroKnowledge.adaptiveNARGZKRealExp_exec_law
      (pSpec := protocol l n) (U := alphabet l n)
      (saltLength l n) (provers l n)
      (DuplexSpongeOracleFamily.sample Statement (alphabet l n))
      duplexSpongeOracleQueryImpl adversary) .rfl]
  exact h

include hsizeError hbound hRounds hFirst hMessage in
/-- Parameterized adaptive DSFS zero knowledge with the first-prover-message entropy
refinement when the salt length is zero. The simulator family is chosen before all budgets
and adversaries; the HVZK envelope is required only for valid instances of size at most `n`. -/
theorem duplex_sponge_fiat_shamir_zero_knowledge_of_first_prover_message_entropy
    [∀ l n, FinEnum (alphabet l n)]
    (hZK : ∀ l n, Reduction.honestVerifierZeroKnowledge (QueryImpl.id' unifSpec)
      (provers l n) relation
        (fun x => ENNReal.ofReal (ipError l n x))) :
    Reduction.adaptiveNARGZeroKnowledge
      (fun l n => letI := sizes l n; duplexSpongeOracle Statement (alphabet l n))
      (fun l n => letI := sizes l n; DuplexSpongeOracleFamily.sample Statement (alphabet l n))
      (fun l n => letI := sizes l n; duplexSpongeOracleQueryImpl)
      (fun l n => letI := sizes l n; dsfsProgrammedQueryImpl)
      (fun l n => letI := sizes l n
        dsfsZKProverExec (U := alphabet l n) (saltLength l n) (provers l n))
      relation statementSize
      (fun l n t => letI := sizes l n
        ENNReal.ofReal (sizeError l n + firstProverMessageEntropyError
          (pSpec := protocol l n) (U := alphabet l n) (saltLength l n) (μ l n) t +
        ∑ i, ((biases l n).bound i : ℝ))) := by
  classical
  choose viewSimulators hSim using hZK
  exact ⟨_, duplex_sponge_fiat_shamir_zero_knowledge_of_first_prover_message_entropy_withSimulator
    biases sizes saltLength provers relation statementSize ipError sizeError hsizeError
      hbound hRounds
    hFirst μ hMessage viewSimulators hSim⟩

end SecurityFamilies

end DuplexSpongeFS
