/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedBounds
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.ProgrammingEndpoints

/-!
# A distributionally equivalent tagged adaptive game

Private coins and the fixed hash table form the auxiliary oracle. Both adversarial permutation
directions and honest absorption use the normal slot; honest squeezing uses the special slot.
The first adversarial stage and the entire honest execution are one adaptive source computation.
The second adversarial stage is a common continuation using the completed full permutation.
The tagged computation retains terminal honest work and agrees in output law with the full
reference Hybrid 0. `proof_realExp_evalDist` relates it to the canonical prover.
-/

@[expose] public section

open OracleComp.PermutationProgramming

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.TaggedGame

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut Output U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/-- The part of the public execution independent of the hidden permutation. -/
abbrev auxiliary (StmtIn U : Type) [SpongeUnit U] [SpongeSize U] :=
  unifSpec + (StmtIn →ₒ Vector U (SpongeSize.C U))

/-- Oracle layout consumed by the generic adaptive programming theorem. -/
abbrev source (StmtIn U : Type) [SpongeUnit U] [SpongeSize U] :=
  auxiliary StmtIn U + KilledProgramming.source (CanonicalSpongeState U)

/-- Explicitly reindex the tagged oracle without changing any answers. -/
def reindex : QueryImpl (TaggedExecution.spec StmtIn U) (OracleComp (source StmtIn U)) where
  toFun
  | .inl q => query (spec := source StmtIn U) (.inl (.inl q))
  | .inr (.inl (.inl q)) => query (spec := source StmtIn U) (.inl (.inr q))
  | .inr (.inl (.inr q)) => query (spec := source StmtIn U) (.inr (.inl q))
  | .inr (.inr q) => query (spec := source StmtIn U) (.inr (.inr q))

/-- Embed an adversarial computation, with no access to the special squeezing slot. -/
def embedPublic {A : Type} (oa : OracleComp (unifSpec + duplexSpongeOracle StmtIn U) A) :
    OracleComp (TaggedExecution.spec StmtIn U) A :=
  simulateQ ⟨fun q => match q with
    | .inl q => query (spec := TaggedExecution.spec StmtIn U) (.inl q)
    | .inr q => query (spec := TaggedExecution.spec StmtIn U) (.inr (.inl q))⟩ oa

/-- Canonical private coins and deterministic evaluation of one fixed hash table. -/
def auxiliaryImpl (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    QueryImpl (auxiliary StmtIn U) ProbComp :=
  let hashImpl : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) ProbComp :=
    ⟨fun query => pure (hashTable query)⟩
  QueryImpl.id' unifSpec + hashImpl

/-- Real interpretation of the common source: both tags use one fixed permutation. -/
def realImpl (realization : DuplexSpongeOracleFamily StmtIn U) :
    QueryImpl (source StmtIn U) ProbComp :=
  auxiliaryImpl realization.1 +
    (permutationOracleQueryImpl realization.2 +
      (⟨fun x => (pure (realization.2 x) : ProbComp (CanonicalSpongeState U))⟩ :
        QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) ProbComp))

/-- Count both permutation tags in the source, but ignore private coins and hash queries. -/
def permutationQuery : (source StmtIn U).Domain → Bool
  | .inl _ => false
  | .inr _ => true

/-- Count forward or inverse public permutation calls, ignoring coins and hash queries. -/
def publicPermutationQuery : (unifSpec + duplexSpongeOracle StmtIn U).Domain → Bool
  | .inl _ => false
  | .inr (.inl _) => false
  | .inr (.inr _) => true

omit [VCVCompatible U] in
/-- Reindexing preserves the honest permutation budget. -/
theorem reindex_bound {A : Type} (oa : OracleComp (TaggedExecution.spec StmtIn U) A)
    {bound : ℕ} (h : IsQueryBoundP oa (fun q => TaggedBounds.permutationQuery q = true) bound) :
    IsQueryBoundP (simulateQ reindex oa) (fun q => permutationQuery q = true) bound := by
  apply TaggedBounds.simulateQ_count_bound _ _ _ ?_ oa h
  intro q
  rcases q with q | ((q | q) | q)
  all_goals
    first
    | exact ⟨Or.inl Bool.false_ne_true, fun _ => trivial⟩
    | exact ⟨Or.inr Nat.zero_lt_one, fun _ => trivial⟩

omit [VCVCompatible U] in
/-- Embedding the adversary preserves its permutation-only budget. -/
theorem embedPublic_bound {A : Type}
    (oa : OracleComp (unifSpec + duplexSpongeOracle StmtIn U) A)
    {bound : ℕ} (h : IsQueryBoundP oa (fun q => publicPermutationQuery q = true) bound) :
    IsQueryBoundP (embedPublic oa) (fun q => TaggedBounds.permutationQuery q = true) bound := by
  apply TaggedBounds.simulateQ_count_bound _ _ _ ?_ oa h
  intro q
  rcases q with q | (q | q)
  all_goals
    first
    | exact ⟨Or.inl Bool.false_ne_true, fun _ => trivial⟩
    | exact ⟨Or.inr Nat.zero_lt_one, fun _ => trivial⟩

omit [VCVCompatible U] in
/-- Reindexing preserves the real interpretation exactly. -/
theorem simulateQ_reindex_real {A : Type} (realization : DuplexSpongeOracleFamily StmtIn U)
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A) :
    simulateQ (realImpl realization) (simulateQ reindex oa) =
      simulateQ (TaggedExecution.realImpl (duplexSpongeOracleQueryImpl realization)) oa := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext
  intro q
  rcases q with q | ((q | q) | q)
  · simp [QueryImpl.compose, reindex, realImpl, auxiliaryImpl, TaggedExecution.realImpl]
  · rfl
  · cases q <;> rfl
  · rfl

omit [VCVCompatible U] in
/-- The first adversarial stage sees the unchanged real public oracle. -/
theorem simulateQ_real_public {A : Type} (realization : DuplexSpongeOracleFamily StmtIn U)
    (oa : OracleComp (unifSpec + duplexSpongeOracle StmtIn U) A) :
    simulateQ (TaggedExecution.realImpl (duplexSpongeOracleQueryImpl realization))
        (embedPublic oa) =
      simulateQ (QueryImpl.id' unifSpec + duplexSpongeOracleQueryImpl realization) oa := by
  rw [embedPublic, ← QueryImpl.simulateQ_compose]
  congr 1
  apply QueryImpl.ext
  intro q
  cases q <;> simp [QueryImpl.compose, TaggedExecution.realImpl]

/-- One adaptive source computation up to the beginning of the distinguishing stage. -/
def core {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible) :
    OracleComp (source StmtIn U)
      (adversary.State × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :=
  simulateQ reindex (do
    let choice ← embedPublic adversary.choose
    let nargString ← TaggedExecution.prover δ P choice.1.1.1 choice.1.1.2
    pure (choice.2, nargString))

/-- The combined source uses a block-sensitive budget for honest sponge calls. -/
theorem core_blocks_bound {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    {prefixBudget : ℕ}
    (hPrefix : IsQueryBoundP adversary.choose (fun q => publicPermutationQuery q = true)
      prefixBudget) :
    IsQueryBoundP (core δ P adversary) (fun q => permutationQuery q = true)
      (prefixBudget + (δ + (SpongeSize.R U) - 1) / (SpongeSize.R U) +
        TaggedBounds.blockPrefixCost (pSpec := pSpec) (U := U) (Fin.last n)) := by
  unfold core
  apply reindex_bound
  have h := isQueryBoundP_bind (embedPublic_bound adversary.choose hPrefix)
    (fun choice _ => isQueryBoundP_bind
      (TaggedBounds.prover_blocks_bound δ P choice.1.1.1 choice.1.1.2)
      (fun nargString _ => isQueryBoundP_pure _ (choice.2, nargString) 0))
  convert h using 1
  simp only [Nat.add_zero, Nat.add_assoc, TaggedBounds.blockCost]

omit [VCVCompatible U] [Codec pSpec U] [SpongeUnit U] in
/-- The paper-facing aggregate public-query budget bounds the first-stage permutation calls.
Hash and second-stage queries may be dropped from this conservative upper bound. -/
theorem prefix_bound_of_aggregate {admissible : StmtIn → WitIn → Prop} {δ t : ℕ}
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (h : HasPublicQueryBound adversary t) :
    IsQueryBoundP adversary.choose (fun q => publicPermutationQuery q = true) t := by
  classical
  apply IsQueryBoundP.of_imp _ h.1
  intro q hq
  cases q with
  | inl q => simp [publicPermutationQuery] at hq
  | inr q => trivial

/-- The common second stage, retaining arbitrary access to the final permutation and its inverse. -/
def postprocess {admissible : StmtIn → WitIn → Prop} {δ : ℕ}
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (realization : DuplexSpongeOracleFamily StmtIn U)
    (result : adversary.State × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    ProbComp Output :=
  simulateQ (QueryImpl.id' unifSpec + duplexSpongeOracleQueryImpl realization)
    (adversary.distinguish result.1 result.2)

/-- The concrete real experiment, factoring the first stage and prover into the common source. -/
def realExperiment [VCVCompatible StmtIn] {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible) : ProbComp Output := do
  let realization ← DuplexSpongeOracleFamily.sample StmtIn U
  let result ← simulateQ (realImpl realization) (core δ P adversary)
  postprocess adversary realization result

/-- Equality of the complete Hybrid 0 law, retaining public realization and adversarial state. -/
theorem evalDist_realExperiment_eq_hyb0 [VCVCompatible StmtIn]
    [∀ i, VCVCompatible (pSpec.Challenge i)] {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible) :
    (letI : MeasurableSpace Output := ⊤
    𝒟[realExperiment δ P adversary] =
      𝒟[hyb0Exp δ (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl  P
        adversary]) := by
  let : MeasurableSpace Output := ⊤
  simp only [realExperiment, core, simulateQ_bind,
    simulateQ_pure,
    bind_assoc, pure_bind, postprocess, hyb0Exp, Reduction.adaptiveNARGZKRealExp]
  apply evalDist_bind_congr
  intro realization
  rw [simulateQ_reindex_real, simulateQ_real_public]
  apply evalDist_bind_congr
  intro choice
  rw [simulateQ_reindex_real]
  let answer : QueryImpl (duplexSpongeOracle StmtIn U) Id := ⟨fun q => match q with
    | .inl x => realization.1 x
    | .inr (.inl x) => realization.2 x
    | .inr (.inr x) => realization.2.symm x⟩
  have hi : duplexSpongeOracleQueryImpl realization =
      (⟨fun q => pure (answer q)⟩ : QueryImpl _ ProbComp) := by
    apply QueryImpl.ext
    intro q
    rcases q with q | (q | q) <;> rfl
  rw [hi]
  exact ((evalDistEq_iff_evalDist_eq.mpr
    (TaggedExecution.evalDist_simulateQ_real_prover_eq_reference δ P answer
      choice.1.1.1 choice.1.1.2)).bind_left _).evalDist_eq

end DuplexSpongeFS.ZeroKnowledge.TaggedGame
