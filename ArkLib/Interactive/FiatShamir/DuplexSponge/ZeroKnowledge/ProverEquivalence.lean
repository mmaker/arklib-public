/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.FixedWorld

/-! # Equivalence of the duplex-sponge provers in the real zero-knowledge game -/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
open scoped NNReal ENNReal

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]

private theorem path_eq_withoutMessages :
    (schedule : StaticProtocol) → (h : schedule.hasMessage = false) →
    (path : Path schedule.toProtocol) → path = schedule.pathWithoutMessages h
  | .done, _, ⟨⟩ => rfl
  | .message _ _, h, _ => nomatch h
  | .challenge _ tail, h, ⟨⟨⟩, rest⟩ => by
    rw [path_eq_withoutMessages tail h rest]
    rfl

/-- A different local sponge cannot affect the proof when no challenge feeds a later message.
Stateless handlers allow the unused suffix computation to be discarded in distribution. -/
private theorem path_evalDistEq
    (impl : QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) ProbComp) :
    (schedule : StaticProtocol) → (codec : Codec schedule.toProtocol U) →
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type} →
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) →
    (full optimized : CanonicalDuplexSponge U) →
    (full = optimized ∨ schedule.hasChallengeBeforeMessage = false) →
    {β : Type} → (k : Path schedule.toProtocol → ProbComp β) →
    (simulateQ impl (runFullProverSponge schedule codec prover full) >>= fun z => k z.1.path) =ᵈ
      (simulateQ impl (runProverSponge schedule codec prover optimized) >>= k) := by
  intro schedule
  induction schedule with
  | done =>
      intro codec out prover full optimized h β k
      simp only [runFullProverSponge, runProverSponge, simulateQ_bind, simulateQ_pure, bind_assoc,
        LawfulMonad.pure_bind]
      exact OracleComp.EvalDistEq.bind_const (simulateQ impl (liftAmbient prover)) (k ⟨⟩)
  | message X tail ih =>
      intro codec out prover full optimized h β k
      simp only [runFullProverSponge, runProverSponge, simulateQ_bind, bind_assoc]
      refine EvalDistEq.bind_right _ fun ⟨message, nextProver⟩ => ?_
      have step (spFull spOpt : CanonicalDuplexSponge U)
          (hs : spFull = spOpt ∨ tail.hasChallengeBeforeMessage = false) :=
        ih (codec.child message) nextProver spFull spOpt hs (fun path => k ⟨message, path⟩)
      by_cases hh : tail.hasChallengeBeforeMessage = true
      · have hcount : ∀ s : StaticProtocol, s.hasChallengeBeforeMessage = true →
            0 < s.challengeCount := by
          intro s
          induction s with
          | done => simp [StaticProtocol.hasChallengeBeforeMessage]
          | message _ _ ih => simpa [StaticProtocol.hasChallengeBeforeMessage,
              StaticProtocol.challengeCount] using ih
          | challenge _ _ => simp [StaticProtocol.challengeCount]
        have heq := h.resolve_right (by simp [StaticProtocol.hasChallengeBeforeMessage, hh])
        subst optimized
        simp only [hh, hcount _ hh, ite_true, simulateQ_bind, bind_assoc]
        apply EvalDistEq.bind_right
        intro next
        simp only [simulateQ_pure, LawfulMonad.pure_bind]
        exact step next next (.inl rfl)
      · have hh' : tail.hasChallengeBeforeMessage = false := Bool.eq_false_of_not_eq_true hh
        simp only [ite_eq_right hh]
        split <;> rename_i hc
        · simp only [simulateQ_bind, simulateQ_pure, bind_assoc, LawfulMonad.pure_bind]
          refine (EvalDistEq.bind_right _ (fun next => ?_)).trans
            (OracleComp.EvalDistEq.bind_const _ _)
          exact step next optimized (.inr hh')
        · simp only [simulateQ_bind, simulateQ_pure, bind_assoc, LawfulMonad.pure_bind]
          exact step full optimized (.inr hh')
  | challenge C tail ih =>
      intro codec out prover full optimized h β k
      by_cases hh : tail.hasMessage = false
      · simp only [runProverSponge, dite_eq_left hh]
        have constant (z : (tr : Transcript plainRoles
            (StaticProtocol.challenge C tail).toProtocol) × out tr) :
            k z.1.path = k ⟨⟨⟩, tail.pathWithoutMessages hh⟩ := by
          rw [path_eq_withoutMessages (.challenge C tail) hh z.1.path]
          rfl
        simp only [constant]
        exact OracleComp.EvalDistEq.bind_const
          (simulateQ impl (runFullProverSponge _ codec prover full)) _
      · have ht : tail.hasMessage = true := Bool.eq_true_of_not_eq_false hh
        have heq := h.resolve_right (by simp [StaticProtocol.hasChallengeBeforeMessage, ht])
        subst optimized
        simp only [runFullProverSponge, runProverSponge, dite_eq_right hh, simulateQ_bind,
          bind_assoc]
        refine EvalDistEq.bind_right _ fun continuations => ?_
        refine EvalDistEq.bind_right _ fun ⟨encoded, next⟩ => ?_
        simp only [simulateQ_pure, LawfulMonad.pure_bind]
        exact ih (codec.child ()) (continuations (codec.decode ⟨.inl (), rfl⟩ encoded))
            next next (.inl rfl) (fun path => k ⟨⟨⟩, path⟩)

omit [SpongeUnit U] in
private theorem simulateQ_unit {σ : Type} [Subsingleton σ]
    (impl : QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT σ ProbComp)) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (s : σ) :
    (simulateQ impl program).run' s =
      simulateQ (⟨fun q => (impl q).run' s⟩ : QueryImpl _ ProbComp) program := by
  induction program using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_bind']
    rw [StateT.run'_eq, bind_map_left]
    apply bind_congr
    intro z
    rw [Subsingleton.elim z.2 s]
    exact ih z.1

variable [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

/-- With a stateless ambient handler, the full walk agrees with the fragment used by the
programming comparison. The omitted local output and trailing calls do not affect the proof
or leave any ambient state. -/
theorem fullWalk_proofGenerationAgree {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    (ambImpl : QueryImpl ambient ProbComp) :
    FixedWorld.ProofGenerationAgree (StatefulOracle.ofStateless ambImpl)
      (NARG.zkProofProgram (Reduction.duplexSpongeFiatShamir schedule R codec δ sampleSalt))
      (fun stmt wit => runProverFromStart schedule codec sampleSalt stmt (R.prover stmt wit)) := by
  intro stmt wit hash p s
  let handler := FixedWorld.fixedWorldHandler (StatefulOracle.ofStateless ambImpl) hash p
  change (simulateQ handler _).run s =ᵈ (simulateQ handler _).run s
  rw [StateT_run_simulateQ_eq_map_run'_simulateQ handler _ s s,
    StateT_run_simulateQ_eq_map_run'_simulateQ handler _ s s,
    simulateQ_unit, simulateQ_unit]
  have fullProof :
      NARG.zkProofProgram (Reduction.duplexSpongeFiatShamir schedule R codec δ sampleSalt)
        stmt wit = (do
        let sponge0 ← liftM (DuplexSponge.start stmt)
        let salt ← liftAmbient sampleSalt
        let sponge ← liftForwardPermutation (sponge0.absorb salt.toList)
        let z ← runFullProverSponge schedule codec (R.prover stmt wit) sponge
        pure (salt, z.1.path)) := by
    simp [NARG.zkProofProgram, Reduction.duplexSpongeFiatShamir, bind_assoc]
  simp only [fullProof, runProverFromStart, simulateQ_bind, _root_.map_bind]
  refine EvalDistEq.bind_right _ fun sponge0 => ?_
  refine EvalDistEq.bind_right _ fun salt => ?_
  refine EvalDistEq.bind_right _ fun sponge => ?_
  simp only [simulateQ_pure]
  exact path_evalDistEq _ schedule codec (R.prover stmt wit) sponge sponge (.inl rfl)
    (fun path => pure ((salt, path), s))

/-- Under the stateless ambient handler in the ZK theorem, the two provers induce the same real
experiment for every adaptive distinguisher. -/
theorem zkRealExp_fullWalk_evalDistEq {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    (ambImpl : QueryImpl ambient ProbComp)
    {inputRelation : PromiseRelation StmtIn} {Output : Type}
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : NARG.ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U)
      inputRelation (Proof U δ schedule.toProtocol) Output) :
    let world := (idealWorldWith (StmtIn := StmtIn) (U := U)
      (StatefulOracle.ofStateless ambImpl)).toStatefulOracle
    NARG.zkRealExp (Reduction.duplexSpongeFiatShamir schedule R codec δ sampleSalt)
      world witness adv =ᵈ
      NARG.zkRealExp (Reduction.duplexSpongeFiatShamirOptimized schedule R codec δ sampleSalt)
        world witness adv := by
  dsimp only
  rw [FixedWorld.zkRealExp_eq_proofExperiment, FixedWorld.zkRealExp_eq_proofExperiment]
  refine FixedWorld.proofExperiment_congr _ ?_ witness adv
  have optProof (stmt : StmtIn) (wit : WitIn stmt) :
      NARG.zkProofProgram (Reduction.duplexSpongeFiatShamirOptimized schedule R codec δ sampleSalt)
        stmt wit = runProverFromStart schedule codec sampleSalt stmt (R.prover stmt wit) := by
    simp [NARG.zkProofProgram, Reduction.duplexSpongeFiatShamirOptimized]
  simpa only [FixedWorld.ProofGenerationAgree, optProof] using
    fullWalk_proofGenerationAgree schedule codec R sampleSalt ambImpl

/-- Full walk and the optimized prover have the same adaptive zero-knowledge guarantees in
the ideal duplex-sponge world with a stateless ambient handler. -/
theorem zeroKnowledgeWith_fullWalk_iff {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    (ambImpl : QueryImpl ambient ProbComp) (inputRelation : PromiseRelation StmtIn)
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (counts : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain → Prop)
    [DecidablePred counts] (Q : Nat)
    (simulator : NARG.ZKSimulator (idealWorldWith (StatefulOracle.ofStateless ambImpl))
      StmtIn (Proof U δ schedule.toProtocol))
    (error : ℝ≥0∞) :
    let world := idealWorldWith (StatefulOracle.ofStateless ambImpl)
    NARG.zeroKnowledgeWith (Reduction.duplexSpongeFiatShamir schedule R codec δ sampleSalt)
      world inputRelation witness counts Q simulator error ↔
    NARG.zeroKnowledgeWith
      (Reduction.duplexSpongeFiatShamirOptimized schedule R codec δ sampleSalt)
      world inputRelation witness counts Q simulator error := by
  unfold NARG.zeroKnowledgeWith
  refine forall_congr' fun Output => forall_congr' fun adv => ?_
  have h := zkRealExp_fullWalk_evalDistEq schedule codec R sampleSalt ambImpl witness adv
  have tv_eq {a b : ProbComp (Option Output)} (h' : a =ᵈ b)
      (sim : ProbComp (Option Output)) : discreteTVDist a sim = discreteTVDist b sim := by
    apply le_antisymm
    · simpa only [discreteTVDist.eq_zero_of_evalDistEq h', zero_add] using
        discreteTVDist.triangle a b sim
    · simpa only [discreteTVDist.eq_zero_of_evalDistEq h'.symm, zero_add] using
        discreteTVDist.triangle b a sim
  rw [tv_eq h]

end Interactive.DuplexSponge
