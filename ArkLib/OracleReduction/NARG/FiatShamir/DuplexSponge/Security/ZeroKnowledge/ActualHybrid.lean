/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.OracleComp.Constructions.RandomPermutation.Conditioning
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.Defs
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.ActualProgramming
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedHybrid


/-!
# The eager programming endpoint is the actual Hybrid 1 experiment

The original-query table is internal bookkeeping and may be forgotten. The chronological
program and the entire installed permutation are retained jointly with the adaptive output.
Only special squeeze calls are replaced by independent full-state replies; the public handler
uses the fixed base permutation until the final program is installed.

The program is installed by left-to-right output swaps using `PermutationConditioning.install`.
This is the eager endpoint for [CO25, Construction 7.5 and Claim 7.6].

## References

* [Chiesa, A. and Orrù, M., *A Fiat--Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.ActualHybrid

open ProgrammingEndpoints
open OracleComp.PermutationProgramming.KilledProgramming

section Generic

variable {α ι : Type} {aux : OracleSpec ι} [Fintype α] [DecidableEq α] [SampleableType α]

omit [Fintype α] [DecidableEq α] in
/-- Stateless eager hybrid answers, before installing any of the recorded special edges. -/
def eagerHybridAnswersWithAux (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm α) :
    QueryImpl (aux + source α) ProbComp where
  toFun
  | .inl q => auxImpl q
  | .inr (.inl q) => pure (RandomPermutation.reply p q)
  | .inr (.inr _) => $ᵗ α

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Only special queries contribute to the deferred chronological program. -/
def programTrace : (q : (aux + source α).Domain) →
    (aux + source α).Range q → List (α × α)
  | .inl _, _ => []
  | .inr (.inl _), _ => []
  | .inr (.inr x), y => [(x, y)]

omit [Fintype α] [DecidableEq α] in
/-- The eager source output with its complete special-query program, but no original table. -/
def recordEager {A : Type} (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm α)
    (oa : OracleComp (aux + source α) A) : ProbComp (A × List (α × α)) :=
  (simulateQ ((eagerHybridAnswersWithAux auxImpl p).withTraceAppend programTrace) oa).run

omit [Fintype α] [DecidableEq α] in
/-- A pure source emits no edges. -/
@[simp] theorem recordEager_pure {A : Type} (auxImpl : QueryImpl aux ProbComp)
    (p : Equiv.Perm α) (a : A) : recordEager auxImpl p (pure a) = pure (a, []) := by
  simp [recordEager]

omit [Fintype α] [DecidableEq α] in
/-- Source sequencing retains every special edge, in its original order. -/
theorem recordEager_bind {A B : Type} (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm α)
    (oa : OracleComp (aux + source α) A) (next : A → OracleComp (aux + source α) B) :
    recordEager auxImpl p (oa >>= next) = (do
      let first ← recordEager auxImpl p oa
      let second ← recordEager auxImpl p (next first.1)
      pure (second.1, first.2 ++ second.2)) := by
  simp [recordEager, simulateQ_bind]

omit [Fintype α] [DecidableEq α] in
/-- One query contributes exactly its special edge, or the empty list for an ordinary call. -/
theorem recordEager_query (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm α)
    (q : (aux + source α).Domain) :
    recordEager auxImpl p (liftM (OracleSpec.query q)) = (do
      let a ← eagerHybridAnswersWithAux auxImpl p q
      pure (a, programTrace q a)) := by
  simp [recordEager, QueryImpl.withTraceAppend]

omit [Fintype α] [DecidableEq α] in
/-- Forgetting the original table does not forget or reorder any programmed edges. -/
theorem eagerHybridWithAux_run_forget_original {A : Type}
    (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm α)
    (oa : OracleComp (aux + source α) A) (t : Tables α) :
    (fun z => (z.1, z.2.programmed)) <$>
        (simulateQ (withAuxPMF auxImpl (eagerHybridImpl p)) oa).run t =
      (fun z => (z.1, t.programmed ++ z.2)) <$> recordEager auxImpl p oa := by
  induction oa using OracleComp.inductionOn generalizing t with
  | pure a => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    simp_rw [ih]
    simp only [recordEager_bind]
    erw [recordEager_query]
    rcases q with q | (q | x)
    · simp [withAuxPMF, eagerHybridAnswersWithAux, programTrace]
    · simp [withAuxPMF, eagerHybridImpl, eagerHybridAnswersWithAux, programTrace,
        Tables.recordNormal]
    · simp [withAuxPMF, eagerHybridImpl, eagerHybridAnswersWithAux, programTrace,
        Tables.recordProgram, List.append_assoc]

omit [Fintype α] in
/-- Eager completion retains the exact program and full sequentially installed permutation. -/
theorem eagerHybridFinishWithAux_forget_original {A : Type}
    (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm α)
    (oa : OracleComp (aux + source α) A) (t : Tables α) :
    (fun z => ((z.1.1, z.1.2.programmed), z.2)) <$> eagerHybridFinishWithAux auxImpl p oa t =
      (fun z => ((z.1, t.programmed ++ z.2),
          PermutationConditioning.install p (t.programmed ++ z.2))) <$>
        recordEager auxImpl p oa := by
  have h := congrArg (fun d : ProbComp (A × List (α × α)) =>
    (fun z => (z, PermutationConditioning.install p z.2)) <$> d)
      (eagerHybridWithAux_run_forget_original auxImpl p oa t)
  simpa only [eagerHybridFinishWithAux, bind_pure_comp, Functor.map_map,
    Function.comp_def] using h

omit [Fintype α] in
/-- Uniform eager completion can forget its original table while retaining output, program,
and the whole installed permutation, including on conflicting or repeated programs. -/
theorem eagerHybridWithAux_forget_original [SampleableType (Equiv.Perm α)] {A : Type}
    (auxImpl : QueryImpl aux ProbComp) (oa : OracleComp (aux + source α) A) :
    (fun z => ((z.1.1, z.1.2.programmed), z.2)) <$> eagerHybridWithAux auxImpl oa =
      ($ᵗ (Equiv.Perm α)) >>= fun p =>
        (fun z => (z, PermutationConditioning.install p z.2)) <$> recordEager auxImpl p oa := by
  simp only [eagerHybridWithAux, map_bind, eagerHybridFinishWithAux_forget_original,
    emptyTables, List.nil_append]

end Generic

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut Output U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/- `Prelude` keeps the `VCVCompatible → FinEnum → SampleableType` chain out of instance search,
since both classes carry computational data. Install the same canonical choices
`ProgrammedSqueeze` and `ActualProgramming` use, so sponge-state and permutation samplers agree
across the modules. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

@[reducible] noncomputable local instance sampleableSpongePerm :
    SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  (SampleableType.ofFintype _)

/-- For a fixed hash and base permutation, the eager source retains exactly the actual tagged
IID execution and its complete chronological special-edge program. -/
theorem recordEager_reindex {A : Type}
    (realization : DuplexSpongeOracleFamily StmtIn U)
    (oa : OracleComp (TaggedExecution.spec StmtIn U) A) :
    recordEager (TaggedGame.auxiliaryImpl realization.1) realization.2
      (simulateQ TaggedGame.reindex oa) =
      TaggedHybrid.record (duplexSpongeOracleQueryImpl realization) oa := by
  simp only [recordEager, TaggedHybrid.record, ← QueryImpl.simulateQ_compose]
  congr 1
  congr 1
  apply QueryImpl.ext
  intro q
  rcases q with q | ((q | (q | q)) | q)
  all_goals
    simp [QueryImpl.compose, TaggedGame.reindex, eagerHybridAnswersWithAux,
      TaggedHybrid.iidImpl, TaggedHybrid.specialTrace, QueryImpl.withTraceAppend,
      programTrace, TaggedGame.auxiliaryImpl, duplexSpongeOracleQueryImpl,
      DuplexSpongeOracleFamily.realizationAnswer, ProgrammedSqueeze.iidForward,
        RandomPermutation.reply]

/-- The adaptive first stage has no special-query access and therefore records no program. -/
theorem record_embedPublic {A : Type}
    (publicImpl : QueryImpl (duplexSpongeOracle StmtIn U) ProbComp)
    (oa : OracleComp (unifSpec + duplexSpongeOracle StmtIn U) A) :
    TaggedHybrid.record publicImpl (TaggedGame.embedPublic oa) =
      (fun a => (a, [])) <$> simulateQ (QueryImpl.id' unifSpec + publicImpl) oa := by
  unfold TaggedGame.embedPublic
  apply TaggedHybrid.record_untraced
  intro q
  cases q <;>
    simp [TaggedHybrid.record, TaggedHybrid.iidImpl, TaggedHybrid.specialTrace,
      QueryImpl.withTraceAppend]

/-- The complete adaptive source prefix agrees with fresh online compilation, retaining the
first adversarial state, NARG string and chronological program jointly, conditional on the base. -/
theorem evalDist_recordEager_core {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (realization : DuplexSpongeOracleFamily StmtIn U)
    (hnd : NondegenerateRounds pSpec) :
    (letI : MeasurableSpace ((adversary.State × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) ×
      PermutationProgram U) := ⊤
    𝒟[recordEager (TaggedGame.auxiliaryImpl realization.1) realization.2
      (TaggedGame.core δ P adversary)] =
      𝒟[do
        let choice ← simulateQ (QueryImpl.id' unifSpec + duplexSpongeOracleQueryImpl realization)
          adversary.choose
        let z ← VerifierMessageSampling.sampledProver P
          ⟨fun x => duplexSpongeOracleQueryImpl realization (.inl x)⟩
          ⟨fun x => duplexSpongeOracleQueryImpl realization (.inr (.inl x))⟩
          δ choice.1.1.1 choice.1.1.2
        pure ((choice.2, z.1), z.2)]) := by
  let : MeasurableSpace ((adversary.State × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) ×
    PermutationProgram U) := ⊤
  rw [TaggedGame.core, recordEager_reindex]
  simp only [TaggedHybrid.record_bind, record_embedPublic, TaggedHybrid.record_pure,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
    List.nil_append, List.append_nil]
  refine evalDist_bind_congr _ _ _ fun choice => ?_
  exact ((evalDistEq_iff_evalDist_eq.mpr
    (TaggedHybrid.evalDist_record_prover P (duplexSpongeOracleQueryImpl realization)
      δ choice.1.1.1 choice.1.1.2 hnd)).bind_left
    (fun z => (pure ((choice.2, z.1), z.2) : ProbComp
      ((adversary.State × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) × PermutationProgram
        U)))).evalDist_eq

/-- The projected eager endpoint keeps the whole installed permutation jointly with the
adversary state, NARG string and chronological program; only the original-query table is erased. -/
theorem evalDist_eagerHybrid_core_project {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (hnd : NondegenerateRounds pSpec) :
    (letI : MeasurableSpace (((adversary.State × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) ×
      PermutationProgram U) × Equiv.Perm (CanonicalSpongeState U)) := ⊤
    𝒟[(fun z => ((z.1.1, z.1.2.programmed), z.2)) <$>
      eagerHybridWithAux (TaggedGame.auxiliaryImpl hashTable)
        (TaggedGame.core δ P adversary)] =
      𝒟[do
        let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
        let choice ← simulateQ (QueryImpl.id' unifSpec + duplexSpongeOracleQueryImpl (hashTable, p))
          adversary.choose
        let z ← VerifierMessageSampling.sampledProver P
          ⟨fun x => duplexSpongeOracleQueryImpl (hashTable, p) (.inl x)⟩
          ⟨fun x => duplexSpongeOracleQueryImpl (hashTable, p) (.inr (.inl x))⟩
          δ choice.1.1.1 choice.1.1.2
        pure (((choice.2, z.1), z.2), PermutationConditioning.install p z.2)]) := by
  let : MeasurableSpace ((adversary.State × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) ×
      PermutationProgram U) := ⊤
  let : MeasurableSpace (((adversary.State × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) ×
      PermutationProgram U) × Equiv.Perm (CanonicalSpongeState U)) := ⊤
  rw [eagerHybridWithAux_forget_original]
  refine evalDist_bind_congr _ _ _ fun p => ?_
  have h := ((evalDistEq_iff_evalDist_eq.mpr
    (evalDist_recordEager_core δ P adversary (hashTable, p) hnd)).bind_left
    (fun z => (pure (z, PermutationConditioning.install p z.2) : ProbComp _))).evalDist_eq
  simpa only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind] using h

/-- Conditional on the hash, the generic eager completion followed by the unrestricted
distinguishing stage is exactly fresh online compilation against the fixed base permutation. -/
theorem eagerHybrid_postprocess {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (hnd : NondegenerateRounds pSpec) :
    (letI : MeasurableSpace Output := ⊤
    𝒟[eagerHybridWithAux (TaggedGame.auxiliaryImpl hashTable)
      (TaggedGame.core δ P adversary) >>= ActualProgramming.continuation adversary hashTable] =
      𝒟[do
        let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
        let choice ← simulateQ (QueryImpl.id' unifSpec + duplexSpongeOracleQueryImpl (hashTable, p))
          adversary.choose
        let z ← VerifierMessageSampling.sampledProver P
          ⟨fun x => duplexSpongeOracleQueryImpl (hashTable, p) (.inl x)⟩
          ⟨fun x => duplexSpongeOracleQueryImpl (hashTable, p) (.inr (.inl x))⟩
          δ choice.1.1.1 choice.1.1.2
        TaggedGame.postprocess adversary (hashTable, PermutationConditioning.install p z.2)
          (choice.2, z.1)]) := by
  let : MeasurableSpace Output := ⊤
  let post := fun z : ((adversary.State × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) ×
    PermutationProgram U) × Equiv.Perm (CanonicalSpongeState U) =>
    TaggedGame.postprocess adversary (hashTable, z.2) z.1.1
  have h := ((evalDistEq_iff_evalDist_eq.mpr
    (evalDist_eagerHybrid_core_project δ P adversary hashTable hnd)).bind_left post).evalDist_eq
  simp only [bind_map_left, bind_assoc, pure_bind, post] at h
  exact h

/-- Exact equality of the generic eager hybrid endpoint and the actual full Hybrid 1 game.
No freshness, success, or second-stage query bound is assumed: the same complete installed
permutation, including its inverse, is supplied to the entire distinguishing continuation. -/
theorem eagerHybridExperiment_eq_hyb1 [VCVCompatible StmtIn]
    [∀ i, VCVCompatible (pSpec.Challenge i)] {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hnd : NondegenerateRounds pSpec) :
    (letI : MeasurableSpace Output := ⊤
    𝒟[ActualProgramming.eagerHybridExperiment δ P adversary] =
      𝒟[hyb1Exp δ (DuplexSpongeOracleFamily.sample StmtIn U) duplexSpongeOracleQueryImpl
        dsfsProgrammedQueryImpl
        (QueryImpl.id' unifSpec) P adversary]) := by
  let : MeasurableSpace Output := ⊤
  refine (evalDist_bind_congr _ _ _ fun hashTable =>
    eagerHybrid_postprocess δ P adversary hashTable hnd).trans ?_
  simp only [hyb1Exp, Reduction.adaptiveNARGZKViewExp, Reduction.adaptiveNARGZKPrefix,
    Reduction.adaptiveNARGZKViewPostprocess, DuplexSpongeOracleFamily.sample_eq, bind_assoc,
      pure_bind]
  refine evalDist_bind_congr _ _ _ fun hashTable => ?_
  refine evalDist_bind_congr _ _ _ fun p => ?_
  refine evalDist_bind_congr _ _ _ fun choice => ?_
  simpa only [bind_assoc, TaggedGame.postprocess, dsfsProgrammedQueryImpl,
    programmedDuplexSpongeOracle] using ((evalDistEq_iff_evalDist_eq.mpr
    (VerifierMessageSampling.evalDist_sampledProver P
      (duplexSpongeOracleQueryImpl (hashTable, p)) δ choice.1.1.1 choice.1.1.2)).bind_left
    (fun r => TaggedGame.postprocess adversary
      (hashTable, PermutationConditioning.install p r.2) (choice.2, r.1))).evalDist_eq

end DuplexSpongeFS.ZeroKnowledge.ActualHybrid

namespace DuplexSpongeFS.ZeroKnowledge.ActualHybrid

open OracleComp OracleSpec ProgrammingEndpoints

/-- The hybrid output uses IID special replies; installing the program changes no source output.
-/
theorem eagerHybridWithAux_output {α ι : Type} [Finite α] [DecidableEq α]
    [SampleableType α] [SampleableType (Equiv.Perm α)] {aux : OracleSpec ι}
    (impl : QueryImpl aux ProbComp) {A : Type}
    (oa : OracleComp (aux + OracleComp.PermutationProgramming.KilledProgramming.source α) A) :
    (fun z => z.1.1) <$> eagerHybridWithAux impl oa =
      (do
        let p ← $ᵗ (Equiv.Perm α)
        simulateQ (ActualHybrid.eagerHybridAnswersWithAux impl p) oa) := by
  have h := congrArg (fun d => (fun z => z.1.1) <$> d)
    (ActualHybrid.eagerHybridWithAux_forget_original impl oa)
  simpa only [map_bind, Functor.map_map, Function.comp_def, ActualHybrid.recordEager,
    QueryImpl.fst_map_run_withTraceAppend] using h

end DuplexSpongeFS.ZeroKnowledge.ActualHybrid
