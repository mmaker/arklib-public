/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostInvariant
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.Joint
public import VCVio.EvalDist.EvalDistEq
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Permutation.UniformRestriction

/-!
# The coupling of a fresh permutation answer

`rejectionDraw` draws a state uniformly, keeps it if it is unused, and otherwise redraws
uniformly from the unused states. Its marginals are the ghost's uniform answer and the real
permutation's answer, and the two components differ only when the first draw is used.
-/

@[expose] public section

open OracleComp OracleSpec

open OracleComp.ProgramLogic.Relational

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

noncomputable section

/-! ## 1. The rejection draw, in general subtype form

`P` means "still unused": `Subtype P` is `UnusedOutputs` at a forward face and `UnusedInputs` at
an inverse face. -/

section Rejection

variable {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]

variable (P : α → Prop) [DecidablePred P]

/-- **The rejection draw.**  Sample `u` from `a` (the ghost's law); if `u` satisfies `P`, keep it
on both sides, and otherwise redraw the real component from `c` (the real side's law on `P`). -/
def rejectionDraw (a : ProbComp α) (c : ProbComp (Subtype P)) :
    ProbComp (α × Subtype P) :=
  a >>= fun u =>
    (if hu : P u then (pure ⟨u, hu⟩ : ProbComp (Subtype P)) else c) >>= fun y => pure (u, y)

variable {P}

omit [DecidableEq α] [Fintype α] [SampleableType α] in
/-- **First marginal of the rejection draw**: the ghost's law `a`. -/
lemma evalDist_map_fst_rejectionDraw (a : ProbComp α) (c : ProbComp (Subtype P)) :
    (letI : MeasurableSpace α := ⊤
    𝒟[Prod.fst <$> rejectionDraw P a c] = 𝒟[a]) := by
  let : MeasurableSpace α := ⊤
  have h1 : Prod.fst <$> rejectionDraw P a c
      = a >>= fun u =>
          (if hu : P u then (pure ⟨u, hu⟩ : ProbComp (Subtype P)) else c) >>=
            fun _ => (pure u : ProbComp α) := by
    simp only [rejectionDraw, map_bind, map_pure]
  rw [h1]
  refine (evalDist_bind_congr _ _ _ fun u => OracleComp.evalDist_bind_const _ _).trans ?_
  rw [bind_pure]

omit [DecidableEq α] [Fintype α] in
/-- **Second marginal of the rejection draw**: when `a` and `c` are uniform, it is the real
side's law `c`. -/
lemma evalDist_map_snd_rejectionDraw [SampleableType (Subtype P)]
    (a : ProbComp α) (c : ProbComp (Subtype P))
    (ha : (letI : MeasurableSpace α := ⊤; 𝒟[a] = 𝒟[($ᵗ α : ProbComp α)]))
    (hc : (letI : MeasurableSpace (Subtype P) := ⊤
      𝒟[c] = 𝒟[($ᵗ (Subtype P) : ProbComp (Subtype P))])) :
    (letI : MeasurableSpace (Subtype P) := ⊤
    𝒟[Prod.snd <$> rejectionDraw P a c] = 𝒟[c]) := by
  let : MeasurableSpace (Subtype P) := ⊤
  have h1 : Prod.snd <$> rejectionDraw P a c
      = a >>= fun u => (if hu : P u then (pure ⟨u, hu⟩ : ProbComp (Subtype P)) else c) := by
    simp only [rejectionDraw, map_bind, map_pure, bind_pure]
  rw [h1, ((evalDistEq_iff_evalDist_eq.mpr ha).bind_left _).evalDist_eq, hc]
  refine (evalDist_bind_congr _ _ _ fun u => ?_).trans
    (OracleComp.UniformRestriction.evalDist_repair_subtype P)
  by_cases hu : P u
  · rw [dite_eq_left hu, dite_eq_left hu]
  · rw [dite_eq_right hu, dite_eq_right hu]; exact hc

omit [DecidableEq α] [Fintype α] [SampleableType α] in
/-- **Where the two components of the rejection draw may differ**: only when the first fails
`P`. -/
lemma support_rejectionDraw (a : ProbComp α) (c : ProbComp (Subtype P)) :
    ∀ z ∈ support (rejectionDraw P a c), z.1 = z.2.1 ∨ ¬ P z.1 := by
  intro z hz
  simp only [rejectionDraw, support_bind, Set.mem_iUnion, support_pure,
    Set.mem_singleton_iff, exists_prop] at hz
  obtain ⟨u, hu_mem, y, hy_mem, rfl⟩ := hz
  by_cases hu : P u
  · left
    rw [dite_eq_left hu] at hy_mem
    have hy : y = ⟨u, hu⟩ := by simpa using hy_mem
    simp [hy]
  · right; exact hu

omit [DecidableEq α] [DecidablePred P] [Fintype α] in
/-- **The fresh-answer coupling, general form.**  A uniform draw on the whole alphabet and a
uniform draw among the values satisfying `P` are coupled so that they agree unless the first
fails `P`. -/
theorem relTriple_uniform_vs_uniformSubtype [SampleableType (Subtype P)]
    (a : ProbComp α) (c : ProbComp (Subtype P))
    (ha : (letI : MeasurableSpace α := ⊤; 𝒟[a] = 𝒟[($ᵗ α : ProbComp α)]))
    (hc : (letI : MeasurableSpace (Subtype P) := ⊤
      𝒟[c] = 𝒟[($ᵗ (Subtype P) : ProbComp (Subtype P))])) :
    RelTriple a c (fun (u : α) (y : Subtype P) => u = y.1 ∨ ¬ P u) := by
  classical
  exact MeasureRelational.relTriple_of_joint (rejectionDraw P a c)
    (evalDistEq_iff_evalDist_eq.mpr (evalDist_map_fst_rejectionDraw a c))
    (evalDistEq_iff_evalDist_eq.mpr (evalDist_map_snd_rejectionDraw a c ha hc))
    (support_rejectionDraw a c)

end Rejection

/-! ## 2. The two permutation-flavoured instances

`RandomPermutation`'s fresh-answer samplers are uniform on `UnusedOutputs t` and
`UnusedInputs t`. -/

section PermRepair

open OracleComp.RandomPermutation
open OracleComp.PermutationConditioning

variable {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]

/-- Uniform sampling among the outputs a fresh forward query may still receive. -/
def unusedOutputsComp (t : List (α × α)) (x : UnusedInputs t) (h : Nonempty (Extensions t)) :
    ProbComp (UnusedOutputs t) :=
  letI : Nonempty (UnusedOutputs t) := unusedOutputs_nonempty t x h
  letI := SampleableType.ofFintype (UnusedOutputs t)
  $ᵗ (UnusedOutputs t)

omit [SampleableType α] in
/-- `unusedOutputsComp` is `RandomPermutation`'s uniform unused-output sampler. -/
lemma unusedOutputsComp_eq (t : List (α × α)) (x : UnusedInputs t)
    (h : Nonempty (Extensions t)) :
    unusedOutputsComp t x h = uniformUnusedOutputs t x h := rfl

/-- Uniform sampling among the inputs a fresh inverse query may still receive. -/
def unusedInputsComp (t : Trace α) (y : UnusedOutputs t.edges) :
    ProbComp (UnusedInputs t.edges) :=
  letI : Nonempty (UnusedInputs t.edges) := t.compatible.map (inverseAnswer t y)
  letI := SampleableType.ofFintype (UnusedInputs t.edges)
  $ᵗ (UnusedInputs t.edges)

omit [SampleableType α] in
/-- `unusedInputsComp` is `RandomPermutation`'s uniform unused-input sampler. -/
lemma unusedInputsComp_eq (t : Trace α) (y : UnusedOutputs t.edges) :
    unusedInputsComp t y = uniformUnusedInputs t y := rfl

/-- **The coupling at a fresh permutation face.**  The ghost's uniform draw on all of
the alphabet is coupled with the real side's uniform draw among the unused outputs; they agree
unless the ghost's draw was already an output of the real table. -/
theorem relTriple_uniform_vs_unusedOutputs (a : ProbComp α)
    (ha : (letI : MeasurableSpace α := ⊤; 𝒟[a] = 𝒟[($ᵗ α : ProbComp α)]))
    (t : List (α × α)) (x : UnusedInputs t) (h : Nonempty (Extensions t)) :
    RelTriple a (unusedOutputsComp t x h)
      (fun (u : α) (y : UnusedOutputs t) => u = y.1 ∨ ∃ e ∈ t, u = e.2) := by
  let : Nonempty (UnusedOutputs t) := unusedOutputs_nonempty t x h
  let := SampleableType.ofFintype (UnusedOutputs t)
  refine relTriple_post_mono
    (relTriple_uniform_vs_uniformSubtype (P := fun z : α => ∀ e ∈ t, z ≠ e.2) a
      (unusedOutputsComp t x h) ha rfl) ?_
  rintro u y (hEq | hne)
  · exact Or.inl hEq
  · refine Or.inr ?_
    simpa using hne

/-- **The coupling at a fresh inverse permutation face.**  The two draws agree unless the
ghost's draw was already an input of the real table. -/
theorem relTriple_uniform_vs_unusedInputs (a : ProbComp α)
    (ha : (letI : MeasurableSpace α := ⊤; 𝒟[a] = 𝒟[($ᵗ α : ProbComp α)]))
    (t : Trace α) (y : UnusedOutputs t.edges) :
    RelTriple a (unusedInputsComp t y)
      (fun (u : α) (x : UnusedInputs t.edges) => u = x.1 ∨ ∃ e ∈ t.edges, u = e.1) := by
  let : Nonempty (UnusedInputs t.edges) := t.compatible.map (inverseAnswer t y)
  let := SampleableType.ofFintype (UnusedInputs t.edges)
  refine relTriple_post_mono
    (relTriple_uniform_vs_uniformSubtype (P := fun z : α => ∀ e ∈ t.edges, z ≠ e.1) a
      (unusedInputsComp t y) ha rfl) ?_
  rintro u x (hEq | hne)
  · exact Or.inl hEq
  · refine Or.inr ?_
    simpa using hne

end PermRepair

/-! ## 3. The native right-hand answer laws -/

section RealAnswers

open OracleComp.RandomPermutation OracleComp.PermutationConditioning

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]

local notation "S" => CanonicalSpongeState U
local notation "RS" => RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
local notation "Source" => oSpec + duplexSpongeOracle StmtIn U

variable (oSpecImpl : QueryImpl oSpec ProbComp)

/-- The answer of a logged real step is the answer of the lazy real step. -/
lemma realImplLogged_answer (q : (Source).Domain) (s : RS) :
    Prod.fst <$> (realImplLogged oSpecImpl q).run s =
      Prod.fst <$> (DuplexSpongeFS.Execution.lazyRealImpl oSpecImpl q).run s.lazy := by
  simp only [realImplLogged_run, bind_pure_comp, Functor.map_map]

/-- A real permutation answer is read off a sampled compatible extension of the permutation
trace. -/
lemma realImplLogged_perm_answer (q : (permutationOracle S).Domain) (s : RS) :
    Prod.fst <$> (realImplLogged oSpecImpl (.inr (.inr q))).run s =
      (fun p : Extensions s.lazy.permTrace.edges => reply p.1 q) <$>
        sampleExtensions s.lazy.permTrace := by
  rw [realImplLogged_answer, DuplexSpongeFS.Execution.lazyRealImpl_run_perm_eq]
  simp only [bind_pure_comp, Functor.map_map]

/-- A real permutation answer that every compatible extension determines is that value. -/
lemma evalDist_realImplLogged_perm_answer_recorded (q : (permutationOracle S).Domain) (s : RS)
    (v : (permutationOracle S).Range q)
    (known : ∀ p : Extensions s.lazy.permTrace.edges, reply p.1 q = v) :
    (letI : MeasurableSpace ((permutationOracle S).Range q) := ⊤;
      letI : MeasurableSpace
        ((oSpec + duplexSpongeOracle StmtIn U).Range (.inr (.inr q))) := ⊤;
      𝒟[Prod.fst <$> (realImplLogged oSpecImpl (.inr (.inr q))).run s] =
        𝒟[(pure v : ProbComp ((permutationOracle S).Range q))]) := by
  let : MeasurableSpace ((permutationOracle S).Range q) := ⊤
  let : MeasurableSpace ((oSpec + duplexSpongeOracle StmtIn U).Range (.inr (.inr q))) := ⊤
  let : MeasurableSpace (Extensions s.lazy.permTrace.edges) := ⊤
  rw [realImplLogged_perm_answer, show (fun p : Extensions s.lazy.permTrace.edges => reply p.1 q) =
    (fun _ => v) from funext known]
  rw [_root_.evalDist_map_const, MeasureTheory.measure_univ, one_smul, evalDist_pure]

/-- A fresh native forward answer is uniform among the unused outputs. -/
lemma evalDist_realImplLogged_perm_answer_forward_fresh (s : RS)
    (x : UnusedInputs s.lazy.permTrace.edges) :
    (letI : MeasurableSpace S := ⊤;
      letI : MeasurableSpace
        ((oSpec + duplexSpongeOracle StmtIn U).Range (.inr (dsPermQuery x.1))) := ⊤;
      𝒟[Prod.fst <$> (realImplLogged oSpecImpl (.inr (dsPermQuery x.1))).run s] =
        𝒟[(Subtype.val <$> unusedOutputsComp s.lazy.permTrace.edges x
          s.lazy.permTrace.compatible : ProbComp S)]) := by
  let : MeasurableSpace S := ⊤
  let : MeasurableSpace
    ((oSpec + duplexSpongeOracle StmtIn U).Range (.inr (dsPermQuery x.1))) := ⊤
  rw [realImplLogged_perm_answer, unusedOutputsComp_eq]
  have h := ((evalDistEq_iff_evalDist_eq.mpr
    (map_answer_uniformExtensions s.lazy.permTrace.edges x s.lazy.permTrace.compatible)).map
    (Subtype.val : UnusedOutputs s.lazy.permTrace.edges → S)).evalDist_eq
  simpa [Functor.map_map, sampleExtensions, reply, answer, inverseAnswer,
    reversedUnusedEquiv, inverseExtensionsEquiv, reversedInput] using h

/-- A fresh native inverse answer is uniform among the unused inputs. -/
lemma evalDist_realImplLogged_perm_answer_inverse_fresh (s : RS)
    (y : UnusedOutputs s.lazy.permTrace.edges) :
    (letI : MeasurableSpace S := ⊤;
      letI : MeasurableSpace
        ((oSpec + duplexSpongeOracle StmtIn U).Range (.inr (dsPermInvQuery y.1))) := ⊤;
      𝒟[Prod.fst <$> (realImplLogged oSpecImpl (.inr (dsPermInvQuery y.1))).run s] =
        𝒟[(Subtype.val <$> unusedInputsComp s.lazy.permTrace y : ProbComp S)]) := by
  let : MeasurableSpace S := ⊤
  let : MeasurableSpace
    ((oSpec + duplexSpongeOracle StmtIn U).Range (.inr (dsPermInvQuery y.1))) := ⊤
  rw [realImplLogged_perm_answer, unusedInputsComp_eq]
  have h := ((evalDistEq_iff_evalDist_eq.mpr
    (map_inverseAnswer_uniformExtensions s.lazy.permTrace y)).map
    (Subtype.val : UnusedInputs s.lazy.permTrace.edges → S)).evalDist_eq
  simpa [Functor.map_map, sampleExtensions, reply, answer, inverseAnswer,
    reversedUnusedEquiv, inverseExtensionsEquiv, reversedInput] using h

end RealAnswers

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
