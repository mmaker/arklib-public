/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedGame
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.EagerProgramming
public import
  VCVio.OracleComp.EvalDist.DiscreteTVDistBind

/-!
# Concrete DSFS endpoints for the adaptive programming comparison

The hash table is sampled outside the generic permutation comparison. Conditional on that table,
private coins and hash queries have a fixed common law independent of the hidden permutation.
The postprocessing stage receives the whole final permutation, so its arbitrary adaptive queries
introduce no additional statistical loss.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.ActualProgramming

open TaggedGame ProgrammingEndpoints

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut Output U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/- Match the samplers in `DuplexSpongeOracleFamily.sample` so the eager endpoints use the
  same computations. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

@[reducible] noncomputable local instance sampleableSpongePerm :
    SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  (SampleableType.ofFintype _)

omit [VCVCompatible U] in
/-- The actual real handler is the generic stateless real handler, with the canonical private
coins and the fixed hash table as its auxiliary oracle. -/
theorem realImpl_eq_eagerRealAnswersWithAux (realization : DuplexSpongeOracleFamily StmtIn U) :
    TaggedGame.realImpl realization =
      eagerRealAnswersWithAux (auxiliaryImpl realization.1) realization.2 := by
  apply QueryImpl.ext
  intro q
  rcases q with (q | q) | (q | q)
  · rfl
  · rfl
  · cases q <;> rfl
  · rfl

/-- The generic real endpoint, after erasing its bookkeeping tables, is the actual source
execution with one uniform permutation retained jointly with its output. -/
theorem eagerReal_project {A : Type}
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (oa : OracleComp (TaggedGame.source StmtIn U) A) :
    (fun z => (z.1.1, z.2)) <$> eagerRealWithAux (auxiliaryImpl hashTable) oa =
      (do
        let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
        let a ← simulateQ (TaggedGame.realImpl (hashTable, p)) oa
        pure (a, p)) := by
  rw [eagerRealWithAux_forget_tables]
  refine bind_congr fun p => ?_
  rw [realImpl_eq_eagerRealAnswersWithAux, bind_pure_comp]

/-- The common distinguishing continuation on a retained source output and full permutation. -/
def continuation {admissible : StmtIn → WitIn → Prop} {δ : ℕ}
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (z : ((adversary.State × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) ×
      OracleComp.PermutationProgramming.KilledProgramming.Tables (CanonicalSpongeState U)) ×
      Equiv.Perm (CanonicalSpongeState U)) :
    ProbComp Output :=
  postprocess adversary (hashTable, z.2) z.1.1

/-- With a fixed hash, the real completion and common continuation recover the actual execution. -/
theorem eagerReal_postprocess {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    (eagerRealWithAux (auxiliaryImpl hashTable) (core δ P adversary) >>=
      continuation adversary hashTable) =
      (do
        let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
        let result ← simulateQ (TaggedGame.realImpl (hashTable, p)) (core δ P adversary)
        postprocess adversary (hashTable, p) result) := by
  have h := congrArg (· >>= fun z : (adversary.State ×
      DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) ×
      Equiv.Perm (CanonicalSpongeState U) => postprocess adversary (hashTable, z.2) z.1)
    (eagerReal_project hashTable (core δ P adversary))
  simp only [bind_map_left, bind_assoc, pure_bind] at h
  exact h

/-- The generic eager real endpoint followed by the actual second adversarial stage. -/
def eagerRealExperiment [VCVCompatible StmtIn]
    {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible) : ProbComp Output := do
  let hashTable ← duplexSpongeHashOracleDistribution StmtIn U
  eagerRealWithAux (auxiliaryImpl hashTable) (core δ P adversary) >>=
    continuation adversary hashTable

/-- The generic eager hybrid endpoint followed by the same actual distinguishing stage. -/
def eagerHybridExperiment [VCVCompatible StmtIn]
    {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible) : ProbComp Output := do
  let hashTable ← duplexSpongeHashOracleDistribution StmtIn U
  eagerHybridWithAux (auxiliaryImpl hashTable) (core δ P adversary) >>=
    continuation adversary hashTable

/-- The complete real endpoint of the generic programming comparison is the actual Hybrid 0. -/
theorem evalDist_eagerRealExperiment_eq_hyb0 [VCVCompatible StmtIn]
    [∀ i, VCVCompatible (pSpec.Challenge i)] {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible) :
    (letI : MeasurableSpace Output := ⊤
    𝒟[eagerRealExperiment δ P adversary] =
      𝒟[hyb0Exp δ (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl  P
        adversary]) := by
  let : MeasurableSpace Output := ⊤
  rw [← evalDist_realExperiment_eq_hyb0]
  simp only [eagerRealExperiment, eagerReal_postprocess, realExperiment,
    DuplexSpongeOracleFamily.sample_eq, bind_assoc, pure_bind]

/-- Conditional-on-hash quantitative comparison, with the actual unrestricted hybrid's bad
table event. No assumption about the second adversarial stage is needed. -/
theorem tvDist_fixedHash_le_bad {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    discreteTVDist
      (eagerHybridWithAux (auxiliaryImpl hashTable) (core δ P adversary) >>=
        continuation adversary hashTable)
      (eagerRealWithAux (auxiliaryImpl hashTable) (core δ P adversary) >>=
        continuation adversary hashTable) ≤
      (Pr{let z ← eagerHybridWithAux (auxiliaryImpl hashTable) (core δ P adversary)}[
        ¬OracleComp.PermutationProgramming.KilledMass.Good z.1.2]).toReal :=
  (discreteTVDist.bind_le _ _ _).trans
    (EagerProgramming.tvDist_eagerWithAux_le_bad (auxiliaryImpl hashTable) (core δ P adversary))

/-- A uniform bound on the actual hybrid bad-table event survives sampling the random hash
and executing the unchanged second adversarial stage. This is an assembly lemma; the numerical
bad-event estimate must be supplied separately and is not asserted here. -/
theorem tvDist_experiments_le_of_bad [VCVCompatible StmtIn]
    {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (ε : ℝ)
    (hBad : ∀ hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id,
      (Pr{let z ← eagerHybridWithAux (auxiliaryImpl hashTable) (core δ P adversary)}[
        ¬OracleComp.PermutationProgramming.KilledMass.Good z.1.2]).toReal ≤ ε) :
    discreteTVDist (eagerHybridExperiment δ P adversary)
      (eagerRealExperiment δ P adversary) ≤ ε :=
  discreteTVDist.bind_bind_le_of_support _ _ _ ε fun hashTable _ =>
    (tvDist_fixedHash_le_bad δ P adversary hashTable).trans (hBad hashTable)

end DuplexSpongeFS.ZeroKnowledge.ActualProgramming
