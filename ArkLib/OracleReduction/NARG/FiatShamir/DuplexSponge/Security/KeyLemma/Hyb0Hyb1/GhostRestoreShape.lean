/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.StepAgreement
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.Preliminaries
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostDrawComm

/-!
# Face-independent step shapes

Every live ghost query appends its answer to the trace and inserts it into the tables, and every
real query appends to the tagged log and records the edge, whatever the query face.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS
open OracleComp.RandomPermutation

noncomputable section

/-! ## 1. The ghost's uniform table update -/

section GhostShape

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

-- `show` restates the goal as a definitionally equal face of the ghost handler before a branch
-- scrutinee is rewritten.

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "GhostDSₗ" => GhostDS StmtIn pSpec U δ T_H T_P

local notation "ghostImplₗ" => ghostImpl (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, Fintype (pSpec.Message i)] in
/-- `setDS` leaves the query log untouched. -/
@[simp] lemma setDS_log (s : GhostStateₗ) (st : GhostDSₗ) : (s.setDS st).log = s.log := rfl

/-- **The hash answer is compatible with the index**: a recorded hash lookup is answered by its
recorded value.  Every ghost face satisfies this, and it is what makes `hashAgree` survive a hash
miss. -/
def AnswerCompatible (trΔ : TraceNabla T_H T_P StmtIn U)
    (q : (duplexSpongeOracle StmtIn U).Domain) :
    (duplexSpongeOracle StmtIn U).Range q → Prop :=
  match q with
  | dsHashQuery x => fun cap => ∀ v, TraceTableOps.inlu trΔ.h x = some v → cap = v
  | dsPermQuery _ => fun _ => True
  | dsPermInvQuery _ => fun _ => True

/-! ### The ambient sub-log is untouched by a duplex-sponge step -/

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, Fintype (pSpec.Message i)] in
/-- Logging a `gᵢ`-key adds nothing to the ambient sub-log. -/
@[simp] lemma ghostLogAmbient_logKey (s : GhostStateₗ)
    (κ : GKey StmtIn pSpec U δ) :
    ghostLogAmbient (s.logKey κ).log = ghostLogAmbient s.log := by
  have hlog : (s.logKey κ).log = s.log ++ [(s.phase, (Sum.inr κ :
      GhostLogEntry (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))] :=
    rfl
  rw [hlog, ghostLogAmbient, List.filterMap_append]
  simp [ghostLogAmbient]

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, Fintype (pSpec.Message i)] in
/-- Logging an ambient occurrence extends the ambient sub-log by that occurrence. -/
@[simp] lemma ghostLogAmbient_logAmbient (s : GhostStateₗ) (e : Sigma oSpec) :
    ghostLogAmbient (s.logAmbient e).log = ghostLogAmbient s.log ++ [(s.phase, e)] := by
  have hlog : (s.logAmbient e).log = s.log ++ [(s.phase, (Sum.inl e :
      GhostLogEntry (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))] :=
    rfl
  rw [hlog, ghostLogAmbient, List.filterMap_append]
  simp [ghostLogAmbient]

/-! ### The left-hand shape

The shape is read off the twelve ghost face normal forms; the two aborting faces leave
`ds = none` and are vacuous. -/

variable (oSpecImpl : QueryImpl oSpec ProbComp)

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **The left-hand shape of one duplex-sponge step.**  Every live outcome of a ghost step at a
live oracle wrapper appends exactly the answered occurrence to `tr`, installs `nablaAfter` as its
new `tr_∇` with an index-compatible answer, and leaves the ambient sub-log and the phase alone. -/
theorem ghostImpl_run_shape (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : GhostDSₗ) (s : GhostStateₗ) (hds : s.ds = some st) :
    ∀ z ∈ support ((ghostImplₗ oSpecImpl (.inr q)).run s), ∀ st', z.2.ds = some st' →
      st'.trace = st.trace ++ [⟨q, z.1⟩] ∧ st'.trΔ = nablaAfter st.trΔ q z.1 ∧
        AnswerCompatible st.trΔ q z.1 ∧
        ghostLogAmbient z.2.log = ghostLogAmbient s.log ∧ z.2.phase = s.phase := by
  classical
  rw [ghostImpl_dsSlot oSpecImpl st s q hds]
  rcases q with x | sIn | sOut
  all_goals
    simp only [ghostDSStep, ghostHash, ghostPermInv, ghostForward, ghostNoResult,
      ghostBacktrackSome, ghostPop, ghostSynthesis]
    repeat' first
      | solve | simp [GhostState.setDS, GhostState.abort]
      | split
    all_goals aesop (add simp [GhostState.setDS, GhostState.abort, AnswerCompatible,
      nablaAfter_hash_of_inlu, nablaAfter_perm_of_inlu, nablaAfter_permInv_of_outlu])

/-! ### The two block-drawing faces, and everything else

Of the twelve faces, only `ghostPop` and `ghostSynthesis` touch the pending list or the pool. -/

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **The ambient face on the left.**  At a live oracle wrapper: one `oSpecImpl` sample, one ambient
log entry, oracle wrapper and pool untouched. -/
theorem ghostImpl_run_ambient_support (qa : ι) (st : GhostDSₗ) (s : GhostStateₗ)
    (hds : s.ds = some st) :
    ∀ z ∈ support ((ghostImplₗ oSpecImpl (.inl qa)).run s), z.2 = s.logAmbient ⟨qa, z.1⟩ := by
  rw [ghostImpl_ambient]
  intro z hz
  obtain ⟨r, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have hz' := (mem_support_pure_iff _ _).1 hz
  subst hz'
  simp [hds]

end GhostShape

/-! ## 2. The right-hand shape

The lazy real carrier moves the same way whether a query is answered from the table or freshly. -/

section RealShape

open OracleComp.PermutationConditioning

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]

/-- **The right-hand lazy carrier after one duplex-sponge step.**  The hash cache gains the
answered statement (a no-op at a hit) and the dual table gains the answered normalized edge. -/
def RealStepLazy (l l' : Execution.LazyRealState StmtIn U)
    (q : (duplexSpongeOracle StmtIn U).Domain) :
    (duplexSpongeOracle StmtIn U).Range q → Prop :=
  match q with
  | dsHashQuery x => fun cap =>
      l'.hashCache = Function.update l.hashCache x (some cap) ∧
        l'.permTrace.edges = l.permTrace.edges
  | dsPermQuery sIn => fun sOut =>
      l'.hashCache = l.hashCache ∧ l'.permTrace.edges = (sIn, sOut) :: l.permTrace.edges
  | dsPermInvQuery sOut => fun sIn =>
      l'.hashCache = l.hashCache ∧ l'.permTrace.edges = (sIn, sOut) :: l.permTrace.edges

variable (oSpecImpl : QueryImpl oSpec ProbComp)

/-- The lazy real handler moves its carrier by `RealStepLazy`, at every face. -/
theorem lazyRealImpl_support_step (q : (duplexSpongeOracle StmtIn U).Domain)
    (l : Execution.LazyRealState StmtIn U) :
    ∀ p ∈ support ((Execution.lazyRealImpl (StmtIn := StmtIn) oSpecImpl (.inr q)).run l),
      RealStepLazy l p.2 q p.1 := by
  classical
  rcases q with x | sIn | sOut
  · rcases hc : l.hashCache x with _ | v
    · rw [Execution.lazyRealImpl_run_hash_miss oSpecImpl x l hc]
      intro p hp
      obtain ⟨u, -, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
      have hp' := (mem_support_pure_iff _ _).1 hp
      subst hp'
      exact ⟨rfl, rfl⟩
    · rw [Execution.lazyRealImpl_run_hash_hit oSpecImpl x l v hc]
      intro p hp
      have hp' := (mem_support_pure_iff _ _).1 hp
      subst hp'
      refine ⟨?_, rfl⟩
      change l.hashCache = Function.update l.hashCache x (some v)
      rw [← hc, Function.update_eq_self]
  · rw [Execution.lazyRealImpl_run_perm_eq oSpecImpl (Sum.inl sIn) l]
    intro p hp
    obtain ⟨e, -, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
    have hp' := (mem_support_pure_iff _ _).1 hp
    subst hp'
    exact ⟨rfl, Execution.lazyRealImpl_run_perm_edges (Sum.inl sIn) l e⟩
  · rw [Execution.lazyRealImpl_run_perm_eq oSpecImpl (Sum.inr sOut) l]
    intro p hp
    obtain ⟨e, -, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
    have hp' := (mem_support_pure_iff _ _).1 hp
    subst hp'
    exact ⟨rfl, Execution.lazyRealImpl_run_perm_edges (Sum.inr sOut) l e⟩

variable (s : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U))

/-- **The right-hand shape of one duplex-sponge step.** -/
theorem realImplLogged_support_step (q : (duplexSpongeOracle StmtIn U).Domain) :
    ∀ z ∈ support ((realImplLogged oSpecImpl (.inr q)).run s),
      RealStepLazy s.lazy z.2.lazy q z.1 ∧
        z.2.log = s.log ++ [(s.phase, ⟨.inr q, z.1⟩)] ∧ z.2.phase = s.phase := by
  rw [realImplLogged_run]
  intro z hz
  obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have hz' := (mem_support_pure_iff _ _).1 hz
  subst hz'
  exact ⟨lazyRealImpl_support_step oSpecImpl q s.lazy p hp, rfl, rfl⟩

/-- **The ambient face on the right.**  The lazy carrier is untouched; only the log grows. -/
theorem realImplLogged_support_ambient (qa : ι) :
    ∀ z ∈ support ((realImplLogged oSpecImpl (.inl qa)).run s),
      z.2.lazy = s.lazy ∧ z.2.log = s.log ++ [(s.phase, ⟨.inl qa, z.1⟩)] ∧ z.2.phase = s.phase := by
  rw [realImplLogged_run, Execution.lazyRealImpl_run_oSpec]
  simp only [bind_assoc, pure_bind]
  intro z hz
  obtain ⟨r, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have hz' := (mem_support_pure_iff _ _).1 hz
  subst hz'
  exact ⟨rfl, rfl, rfl⟩

end RealShape

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
