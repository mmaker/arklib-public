/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.TaggedProver
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.Defs
public import ArkLib.Security.PermutationProgramming.PermutationTrace
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.ProgrammingRoute

/-!
# The ideal world with a fixed hash and permutation

The ideal world after fixing its sampled hash and permutation, with the ambient state reified
in the generic programming source, and the real endpoint of that source.
-/

@[expose] public section

/-!
## The ideal world with a fixed hash and permutation

`fixedHandler` answers hash and permutation queries from one sampled hash and permutation and
threads only the ambient state. Running it agrees with the ideal-world handler.
-/

namespace Interactive.DuplexSponge.FixedWorld

open OracleComp OracleSpec Oracle PermutationConditioning

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]

/-- The ideal world's fixed hash and permutation, with only ambient state threaded. -/
def fixedWorldHandler [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT world.State ProbComp) where
  toFun
  | .inl q => StateT.mk fun s => (fun r => (r, s)) <$> query (spec := unifSpec) q
  | .inr (.inl q) => world.impl q
  | .inr (.inr (.inl stmt)) => pure (hash stmt)
  | .inr (.inr (.inr (.inl input))) => pure (p input)
  | .inr (.inr (.inr (.inr output))) => pure (p.symm output)

/-- The fixed handler is the ideal-world handler after fixing its sampled hash and
permutation; the ambient state is the only changing component. -/
private theorem idealWorld_fixed_query [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) (s : world.State)
    (q : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain) :
    ((idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.withImports.impl q).run
      (s, hash, p) =
      (fun z => (z.1, z.2, hash, p)) <$> (fixedWorldHandler world hash p q).run s := by
  rcases q with priv | amb | stmt | input | output
  · change (fun r => (r, s, hash, p)) <$> (query (spec := unifSpec) priv : ProbComp _) =
        (fun z => (z.1, z.2, hash, p)) <$>
          ((fun r => (r, s)) <$> (query (spec := unifSpec) priv : ProbComp _))
    rw [Functor.map_map]
  · rfl
  all_goals rfl

/-- The fixed product handler and ambient-only handler have the same law. -/
private theorem explicit_fixed_run [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    {α : Type} (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (s : world.State) :
    ((simulateQ
      (unifSpec.passthrough + QueryImpl.parallelStateT world.impl
        DuplexSpongeOracleFamily.answer) program).run (s, hash, p)) =
      (fun z => (z.1, z.2, hash, p)) <$>
        (simulateQ (fixedWorldHandler world hash p) program).run s := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind q next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      have hbridge := idealWorld_fixed_query world hash p s q
      dsimp only [StatefulOracle.withImports, idealWorldWith, ambientWorld,
        ProgrammableOracle.prod, idealWorld, StatefulOracle.prod] at hbridge
      rw [hbridge]
      simp only [bind_map_left, map_bind]
      apply bind_congr
      intro z
      simpa only [Function.comp_def] using ih z.1 z.2

/-- The explicit product handler is the one used in `idealWorldWith`. -/
theorem idealWorld_fixed_run [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    {α : Type} (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (s : world.State) :
    ((simulateQ
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.withImports.impl
      program).run (s, hash, p)) =
      (fun z => (z.1, z.2, hash, p)) <$>
        (simulateQ (fixedWorldHandler world hash p) program).run s := by
  dsimp only [StatefulOracle.withImports, idealWorldWith, ambientWorld,
    ProgrammableOracle.prod, idealWorld, StatefulOracle.prod]
  exact explicit_fixed_run world hash p program s

open Interaction PFunctor FreeM Interaction.TwoParty.Lens in
/-- Agreement of two honest proof generators on the proof and the ambient state seen by
the rest of the real experiment, conditional on the sampled hash and permutation. -/
def ProofGenerationAgree [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    {WitIn : StmtIn → Type} {ProofType : Type} (world : StatefulOracle unifSpec ambient)
    (prove₁ prove₂ : (stmt : StmtIn) → WitIn stmt →
      OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) ProofType) : Prop :=
  ∀ stmt wit hash p s,
    (simulateQ (fixedWorldHandler world hash p) (prove₁ stmt wit)).run s =ᵈ
      (simulateQ (fixedWorldHandler world hash p) (prove₂ stmt wit)).run s

open Interaction PFunctor FreeM Interaction.TwoParty.Lens in
/-- Execute a proof generator between the chooser and the second distinguishing stage. -/
noncomputable def proofExperiment [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    {WitIn : StmtIn → Type} {ProofType Output : Type}
    {inputRelation : PromiseRelation StmtIn} (world : StatefulOracle unifSpec ambient)
    (prove : (stmt : StmtIn) → WitIn stmt →
      OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) ProofType)
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : NARG.ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U)
      inputRelation ProofType Output) : ProbComp (Option Output) :=
  (idealWorldWith world).toStatefulOracle.experiment do
    let ⟨⟨stmt, wit⟩, aux⟩ ← adv.choose
    let proof ← prove stmt (witness stmt wit.val)
    return some (← adv.distinguish aux proof)

open Interaction PFunctor FreeM Interaction.TwoParty.Lens in
/-- Unfold the real NARG experiment into its honest proof generator and the two adversarial
stages. -/
theorem zkRealExp_eq_proofExperiment [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    {WitIn : StmtIn → Type} {ProofType Output : Type} {StmtOut : ProofType → Type}
    {ProverOut : Transcript plainRoles (Protocol.narg ProofType) → Type}
    {inputRelation : PromiseRelation StmtIn} (world : StatefulOracle unifSpec ambient)
    (C : NARG.Reduction (ambient + duplexSpongeOracle StmtIn U) StmtIn WitIn
      ProofType StmtOut ProverOut)
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : NARG.ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U)
      inputRelation ProofType Output) :
    NARG.zkRealExp C (idealWorldWith world).toStatefulOracle witness adv =
      proofExperiment world (NARG.zkProofProgram C) witness adv := by
  simp only [NARG.zkRealExp, proofExperiment, StatefulOracle.experiment, simulateQ_bind,
    simulateQ_pure]

open Interaction PFunctor FreeM Interaction.TwoParty.Lens in
/-- Agreement of the honest proof generators lifts through both adaptive adversarial stages. -/
theorem proofExperiment_congr [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    {WitIn : StmtIn → Type} {ProofType Output : Type}
    {inputRelation : PromiseRelation StmtIn} (world : StatefulOracle unifSpec ambient)
    {prove₁ prove₂ : (stmt : StmtIn) → WitIn stmt →
      OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) ProofType}
    (h : ProofGenerationAgree world prove₁ prove₂)
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (adv : NARG.ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U)
      inputRelation ProofType Output) :
    proofExperiment world prove₁ witness adv =ᵈ proofExperiment world prove₂ witness adv := by
  unfold proofExperiment StatefulOracle.experiment StatefulOracle.runGame
  refine EvalDistEq.bind_right _ fun ⟨s, hash, p⟩ => ?_
  change world.State at s
  have fixed (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (Option Output)) :
      (simulateQ (idealWorldWith world).toStatefulOracle.withImports.impl
        program).run' (s, hash, p) =
      Prod.fst <$> (simulateQ (fixedWorldHandler world hash p) program).run s := by
    have hr := congrArg (fun x : ProbComp (Option Output ×
        (world.State × DuplexSpongeOracleFamily StmtIn U)) => Prod.fst <$> x)
      (idealWorld_fixed_run world hash p program s)
    calc
      _ = Prod.fst <$> ((fun z => (z.1, z.2, hash, p)) <$>
          (simulateQ (fixedWorldHandler world hash p) program).run s) := hr
      _ = _ := by rw [Functor.map_map]
  let whole (prove : (stmt : StmtIn) → WitIn stmt →
      OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) ProofType) := do
    let ⟨⟨stmt, wit⟩, aux⟩ ← adv.choose
    let proof ← prove stmt (witness stmt wit.val)
    return some (← adv.distinguish aux proof)
  let impl := (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.withImports.impl
  change (simulateQ impl (whole prove₁)).run' (s, hash, p) =ᵈ
    (simulateQ impl (whole prove₂)).run' (s, hash, p)
  rw [fixed, fixed]
  let handler := fixedWorldHandler world hash p
  let execute (prove : (stmt : StmtIn) → WitIn stmt →
      OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) ProofType) := do
    let ⟨⟨⟨stmt, wit⟩, aux⟩, st⟩ ← (simulateQ handler adv.choose).run s
    let ⟨proof, st'⟩ ← (simulateQ handler (prove stmt (witness stmt wit.val))).run st
    return some (← (simulateQ handler (adv.distinguish aux proof)).run' st')
  have run_whole prove : Prod.fst <$> (simulateQ handler (whole prove)).run s =
      execute prove := by
    simp only [whole, execute, simulateQ_bind, simulateQ_pure]
    rw [StateT.run_bind, _root_.map_bind]
    apply bind_congr
    intro ⟨⟨⟨stmt, wit⟩, aux⟩, st⟩
    rw [StateT.run_bind, _root_.map_bind]
    apply bind_congr
    intro ⟨proof, st'⟩
    rw [StateT.run_bind, _root_.map_bind, StateT.run'_eq, bind_map_left]
    rfl
  change Prod.fst <$> (simulateQ handler (whole prove₁)).run s =ᵈ
    Prod.fst <$> (simulateQ handler (whole prove₂)).run s
  rw [run_whole, run_whole]
  refine EvalDistEq.bind_right _ fun ⟨⟨⟨stmt, wit⟩, aux⟩, st⟩ => ?_
  exact (h stmt (witness stmt wit.val) hash p st).bind_left _

end Interactive.DuplexSponge.FixedWorld

/-!
## Auxiliary oracles of the chooser

Private coins and ambient-world queries, with the ambient state passed explicitly, form the
auxiliary oracle of the generic permutation-programming game.
-/

namespace Interactive.DuplexSponge.FixedWorld

open OracleComp OracleSpec Oracle MeasureTheory PermutationTrace
open scoped ENNReal

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeSize U] [SpongeUnit U]

abbrev Aux (ambient : OracleSpec ι) (σ : Type) : OracleSpec (Nat ⊕ (ι × σ)) :=
  unifSpec + OracleSpec.ofFn (fun q : ι × σ => ambient.Range q.1 × σ)

def auxImpl (world : StatefulOracle unifSpec ambient) :
    QueryImpl (Aux ambient world.State) ProbComp where
  toFun
  | .inl q => query (spec := unifSpec) q
  | .inr (q, s) => (world.impl q).run s

end Interactive.DuplexSponge.FixedWorld

/-!
## Reify ambient state in the generic programming source

The shared comparison expects a stateless auxiliary handler. Each ambient query carries its
incoming state explicitly, while a local state transformer threads that state through the
chooser, honest prover, and distinguisher. The public statement hash is fixed for this run.
-/

namespace Interactive.DuplexSponge.FixedWorld

open OracleComp OracleSpec

variable {ι StmtIn U σ : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]

abbrev Auxiliary := FixedWorld.Aux ambient σ

abbrev Target := Auxiliary (ambient := ambient) (σ := σ) +
  ProgrammingRoute.Source (U := U)

/-- Carry the actual ambient state through a source program without making the shared
auxiliary law stateful. -/
def route (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id) :
    QueryImpl (ProgrammingRoute.Target (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (StateT σ (OracleComp (Target (ambient := ambient) (U := U) (σ := σ)))) where
  toFun
  | .inl (.inl q) => StateT.mk fun s =>
      (fun a => (a, s)) <$> liftM (OracleSpec.query (spec := Target (ambient := ambient)
        (U := U) (σ := σ)) (.inl (.inl q)))
  | .inl (.inr (.inl q)) => StateT.mk fun s =>
      liftM (OracleSpec.query (spec := Target (ambient := ambient)
        (U := U) (σ := σ)) (.inl (.inr (q, s))))
  | .inl (.inr (.inr stmt)) => pure (hash stmt)
  | .inr q => StateT.mk fun s =>
      (fun a => (a, s)) <$> liftM (OracleSpec.query (spec := Target (ambient := ambient)
        (U := U) (σ := σ)) (.inr q))

end Interactive.DuplexSponge.FixedWorld

/-!
## Real endpoint of the generic source is the fixed world

The real source answers normal and programming queries using the same fixed permutation.
The state-reified auxiliary query carries the ambient state. Query-wise equality lifts
to arbitrary adaptive source computations by `simulateQ_StateT_compose`.
-/

namespace Interactive.DuplexSponge.FixedWorld

open OracleComp OracleSpec Oracle

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]

/-- Fixed answers for the generic tagged source. -/
def fixedSourceHandler (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) :
    QueryImpl (ProgrammingRoute.Target (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (StateT world.State ProbComp) where
  toFun
  | .inl (.inl q) => StateT.mk fun s =>
      (fun r => (r, s)) <$> query (spec := unifSpec) q
  | .inl (.inr (.inl q)) => world.impl q
  | .inl (.inr (.inr stmt)) => pure (hash stmt)
  | .inr (.inl (.inl x)) => pure (p x)
  | .inr (.inl (.inr y)) => pure (p.symm y)
  | .inr (.inr x) => pure (p x)

omit [SpongeUnit U] in
/-- Interpreting the state-reified route under the shared real answer handler agrees on each
query with the actual fixed hash, ambient state, and permutation. -/
private theorem query_real (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    (q : (ProgrammingRoute.Target (ambient := ambient) (StmtIn := StmtIn) (U := U)).Domain)
    (s : world.State) :
    simulateQ
      (PermutationProgramming.Endpoints.eagerRealAnswersWithAux
        (FixedWorld.auxImpl world) p)
      ((FixedWorld.route hash q).run s) =
      (fixedSourceHandler world hash p q).run s := by
  rcases q with ((priv | (amb | stmt)) | ((x | y) | program))
  all_goals first
    | rfl
    | simp [FixedWorld.route, FixedWorld.auxImpl,
        PermutationProgramming.Endpoints.eagerRealAnswersWithAux, fixedSourceHandler]

omit [SpongeUnit U] in
/-- The shared eager real answer semantics equal the fixed-permutation semantics for
every adaptive routed computation, retaining the final ambient state. -/
theorem program_real (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    {β : Type}
    (program : OracleComp (ProgrammingRoute.Target (ambient := ambient)
      (StmtIn := StmtIn) (U := U)) β)
    (s : world.State) :
    simulateQ
      (PermutationProgramming.Endpoints.eagerRealAnswersWithAux
        (FixedWorld.auxImpl world) p)
      ((simulateQ (FixedWorld.route hash) program).run s) =
      (simulateQ (fixedSourceHandler world hash p) program).run s := by
  exact simulateQ_StateT_compose _ _ _ (query_real world hash p) program s

omit [SpongeUnit U] in
/-- Erasing generic tags and using the actual fixed handler gives the same answers
as the tagged source's fixed handler. -/
theorem erase_fixed [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    (world : StatefulOracle unifSpec ambient)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) {β : Type}
    (program : OracleComp (ProgrammingRoute.Target (ambient := ambient)
      (StmtIn := StmtIn) (U := U)) β) :
    simulateQ (FixedWorld.fixedWorldHandler world hash p)
      (simulateQ ProgrammingRoute.eraseRoute program) =
      simulateQ (fixedSourceHandler world hash p) program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  rcases q with ((priv | (amb | stmt)) | ((x | y) | program))
  all_goals first
    | rfl
    | simp [ProgrammingRoute.eraseRoute, FixedWorld.fixedWorldHandler, fixedSourceHandler]

end Interactive.DuplexSponge.FixedWorld

/-!
## Projection of the eager real endpoint

After discarding bookkeeping tables, the generic eager real endpoint samples one permutation
and answers the program against it, retaining the permutation.
-/

namespace Interactive.DuplexSponge.FixedWorld

open OracleComp OracleSpec Oracle PermutationProgramming

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]
  [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

noncomputable local instance : SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  SampleableType.ofFintype _

omit [SpongeUnit U] in
/-- Erasing only the generic real endpoint's tables keeps its output and sampled permutation
jointly, which is the data needed by the second adversarial stage. -/
theorem eagerReal_project {σ β : Type}
    (auxImpl : QueryImpl (FixedWorld.Auxiliary (ambient := ambient)
      (σ := σ)) ProbComp)
    (program : OracleComp (FixedWorld.Target (ambient := ambient) (U := U)
      (σ := σ)) β) :
    (fun z => (z.1.1, z.2)) <$> Endpoints.eagerRealWithAux auxImpl program =
    (do
      let p ← $ᵗ (Equiv.Perm (CanonicalSpongeState U))
      let a ← simulateQ (Endpoints.eagerRealAnswersWithAux auxImpl p) program
      pure (a, p)) := by
  simp only [Endpoints.eagerRealWithAux, map_bind,
    Endpoints.eagerRealFinishWithAux, Functor.map_map, bind_pure_comp]
  refine bind_congr fun p => ?_
  calc
    _ = (fun a => (a, p)) <$>
      (Prod.fst <$> (simulateQ (Endpoints.withAuxTotal auxImpl (Endpoints.eagerRealImpl p))
        program).run Endpoints.emptyTables) := by rw [Functor.map_map]
    _ = _ := by rw [Endpoints.eagerRealWithAux_run_forget_tables]

end Interactive.DuplexSponge.FixedWorld
