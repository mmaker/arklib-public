/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.StepAgreementCore
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.UpToBadHetero
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.OracleComp.Constructions.SampleableType

/-!
# The per-query ghost/real coupling

From related non-bad states, one ghost query and one real query are coupled so that either the
answers agree and the invariant is restored, or the ghost becomes bad. Fresh permutation answers
use `rejectionDraw`; all other answers coincide.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open OracleComp.ProgramLogic.Relational

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS
open OracleComp.RandomPermutation
open OracleComp.PermutationConditioning

noncomputable section

/-! ## 1. One fresh block and one fresh capacity, jointly

A fresh rate block and a fresh capacity are jointly one uniform draw on `Σ^{r+c}`. -/

section RateCapacity

variable {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]

local instance instSampleableURC : SampleableType U := (SampleableType.ofFintype _)

omit [VCVCompatible U] [SpongeUnit U] in
/-- Splitting a permutation state into its rate and capacity segments is a bijection. -/
lemma rateCapacity_bijective :
    Function.Bijective (fun a : CanonicalSpongeState U =>
      (CanonicalSpongeState.rateSegment a, CanonicalSpongeState.capacitySegment a)) := by
  constructor
  · exact CanonicalSpongeState.rate_capacity_injective
  · rintro ⟨b, c⟩
    refine ⟨d2sSynthesisState (U := U) b c, ?_⟩
    change (CanonicalSpongeState.rateSegment (d2sSynthesisState (U := U) b c),
      CanonicalSpongeState.capacitySegment (d2sSynthesisState (U := U) b c)) = (b, c)
    rw [d2sSynthesisState_rateSegment, d2sSynthesisState_capacitySegment]

omit [SpongeUnit U] in
/-- **One rate block and one capacity make one uniform permutation state, jointly**, under any
continuation. -/
lemma evalDist_bind_rate_capacity {γ : Type}
    (F : Vector U (SpongeSize.R U) → Vector U (SpongeSize.C U) → γ) :
    (letI : MeasurableSpace γ := ⊤
    𝒟[(do
        let b ← $ᵗ (Vector U (SpongeSize.R U))
        let c ← $ᵗ (Vector U (SpongeSize.C U))
        pure (F b c) : ProbComp γ)]
      = 𝒟[(do
          let a ← $ᵗ (Vector U (SpongeSize.N U))
          pure (F (CanonicalSpongeState.rateSegment a)
            (CanonicalSpongeState.capacitySegment a)) : ProbComp γ)]) := by
  let : MeasurableSpace γ := ⊤
  let : MeasurableSpace (Vector U (SpongeSize.R U) × Vector U (SpongeSize.C U)) := ⊤
  have hpair := (evalDist_uniformSample_prod_bind (α := Vector U (SpongeSize.R U))
    (β := Vector U (SpongeSize.C U))).trans
    (SampleableType.map_uniformSample_evalDistEq_of_bijective (α := Vector U (SpongeSize.N U))
      rateCapacity_bijective).evalDist_eq.symm
  simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply] using
    ((evalDistEq_iff_evalDist_eq.mpr hpair).bind_left
      (fun p => (pure (F p.1 p.2) : ProbComp γ))).evalDist_eq

end RateCapacity

/-! ## 2. Reading the real tables off the invariant

Under `GhostRelLive`, the lookups `inlu` and `outlu` of `tr_∇.p` succeed exactly on the edges
of the real table. -/

section Bridges

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

variable {st : GhostDS StmtIn pSpec U δ T_H T_P}
  {s : GhostState oSpec StmtIn pSpec U δ T_H T_P}
  {s' : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)}

/-- Entries of `tr_∇.p` are edges of the real dual table, as a multiset membership. -/
private lemma mem_toMultiSet_iff_mem_edges (hlive : GhostRelLive st s s')
    (x y : CanonicalSpongeState U) :
    ((x, y) ∈ LawfulTraceTable.toMultiSet (T := T_P) st.trΔ.p)
      ↔ (x, y) ∈ s'.lazy.permTrace.edges := by
  rw [hlive.permAgree x y, ← Multiset.mem_coe, LawfulTraceTable.toMultiSet_ofEntries]

/-- **Forward lookup mirrors the real table.**  `tr_∇.p.inlu x = some y` exactly when the real
dual table records the edge `(x, y)`. -/
lemma inlu_p_eq_some_iff_mem_edges (hlive : GhostRelLive st s s')
    (x y : CanonicalSpongeState U) :
    TraceTableOps.inlu st.trΔ.p x = some y ↔ (x, y) ∈ s'.lazy.permTrace.edges := by
  constructor
  · intro h
    exact (hlive.permAgree x y).2 (TraceTableOps.mem_entries_of_inlu_eq_some h)
  · intro h
    refine (LawfulTraceTable.inlu_eq_some st.trΔ.p x y).2
      ⟨(mem_toMultiSet_iff_mem_edges hlive x y).2 h, fun y' hy' => ?_⟩
    exact traceEdges_functional _ ((mem_toMultiSet_iff_mem_edges hlive x y').1 hy') h

/-- **Inverse lookup mirrors the real table.**  `tr_∇.p.outlu y = some x` exactly when the real
dual table records the edge `(x, y)`. -/
lemma outlu_p_eq_some_iff_mem_edges (hlive : GhostRelLive st s s')
    (x y : CanonicalSpongeState U) :
    TraceTableOps.outlu st.trΔ.p y = some x ↔ (x, y) ∈ s'.lazy.permTrace.edges := by
  constructor
  · intro h
    exact (hlive.permAgree x y).2 (TraceTableOps.mem_entries_of_outlu_eq_some h)
  · intro h
    refine (LawfulTraceTable.outlu_eq_some st.trΔ.p x y).2
      ⟨(mem_toMultiSet_iff_mem_edges hlive x y).2 h, fun x' hx' => ?_⟩
    exact traceEdges_injective _ ((mem_toMultiSet_iff_mem_edges hlive x' y).1 hx') h

/-- A forward-lookup failure means the real table has never used the state as an input. -/
lemma unusedInput_of_inlu_eq_none (hlive : GhostRelLive st s s')
    {x : CanonicalSpongeState U} (h : TraceTableOps.inlu st.trΔ.p x = none) :
    ∀ e ∈ s'.lazy.permTrace.edges, x ≠ e.1 := by
  rintro ⟨a, b⟩ hmem rfl
  rw [(inlu_p_eq_some_iff_mem_edges hlive x b).2 hmem] at h
  exact absurd h (by simp)

/-- An inverse-lookup failure means the real table has never used the state as an output. -/
lemma unusedOutput_of_outlu_eq_none (hlive : GhostRelLive st s s')
    {y : CanonicalSpongeState U} (h : TraceTableOps.outlu st.trΔ.p y = none) :
    ∀ e ∈ s'.lazy.permTrace.edges, y ≠ e.2 := by
  rintro ⟨a, b⟩ hmem rfl
  rw [(outlu_p_eq_some_iff_mem_edges hlive a y).2 hmem] at h
  exact absurd h (by simp)

/-- **The hash cache mirrors `tr_∇.h`**, in the shape the two hash faces split on. -/
lemma hashCache_eq_none_of_inlu_eq_none (hlive : GhostRelLive st s s')
    {x : StmtIn} (h : TraceTableOps.inlu st.trΔ.h x = none) :
    s'.lazy.hashCache x = none := by
  rcases hc : s'.lazy.hashCache x with _ | v
  · rfl
  · rw [(hlive.hashAgree x v).1 hc] at h
    exact absurd h (by simp)

end Bridges

/-! ## 3. The deterministic obligations

Three statements about states, with no probability in them. -/

section Obligations

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "RealStateₗ" => RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)

local notation "ghostImplₗ" => ghostImpl (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

/-- **(A) Matched answers restore the invariant.**  From an `R`-related non-bad pair, any two
reachable post-states carrying the same answer are again `R`-related, unless the ghost is bad. -/
def GhostRelRestored (oSpecImpl : QueryImpl oSpec ProbComp) : Prop :=
  ∀ (q : (oSpec + duplexSpongeOracle StmtIn U).Domain)
    (s : GhostStateₗ) (s' : RealStateₗ), ¬ ghostBad s → GhostRel s s' →
    ∀ zL ∈ support ((ghostImplₗ oSpecImpl q).run s),
    ∀ zR ∈ support ((realImplLogged oSpecImpl q).run s'),
      zL.1 = zR.1 → ghostBad zL.2 ∨ GhostRel zL.2 zR.2

/-- **(B) A fresh-permutation collision is charged to `E`.**  At a forward (inverse) query whose
`tr_∇.p` lookup fails, if the ghost's answer is already an output (input) of the real table, the
ghost becomes bad. -/
def FreshCollisionCharged (oSpecImpl : QueryImpl oSpec ProbComp) : Prop :=
  ∀ (st : GhostDS StmtIn pSpec U δ T_H T_P)
    (s : GhostStateₗ) (s' : RealStateₗ), ¬ ghostBad s → GhostRel s s' → s.ds = some st →
    (∀ sIn : CanonicalSpongeState U, TraceTableOps.inlu st.trΔ.p sIn = none →
      ∀ zL ∈ support ((ghostImplₗ oSpecImpl (.inr (dsPermQuery sIn))).run s),
        (∃ e ∈ s'.lazy.permTrace.edges, zL.1 = e.2) → ghostBad zL.2) ∧
    (∀ sOut : CanonicalSpongeState U, TraceTableOps.outlu st.trΔ.p sOut = none →
      ∀ zL ∈ support ((ghostImplₗ oSpecImpl (.inr (dsPermInvQuery sOut))).run s),
        (∃ e ∈ s'.lazy.permTrace.edges, zL.1 = e.1) → ghostBad zL.2)

/-- **(C) The two block-drawing faces are fresh.**  At a pending-tail pop the input has no
forward edge in `tr_∇.p`, and at a synthesis the `gᵢ`-key has not been drawn from. -/
structure GhostDrawFreshness (oSpecImpl : QueryImpl oSpec ProbComp) : Prop where
  /-- A pending key has no forward edge in `tr_∇.p`. -/
  popInputUnqueried : ∀ (s : GhostStateₗ) (s' : RealStateₗ)
    (st : GhostDS StmtIn pSpec U δ T_H T_P)
    (sIn : CanonicalSpongeState U)
    (tail : GhostTail StmtIn pSpec U δ)
    (cacheTail : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))),
    ¬ ghostBad s → GhostRel s s' → s.ds = some st →
      popGhostTailByInput st.pendingP sIn = some (tail, cacheTail) →
      TraceTableOps.inlu st.trΔ.p sIn = none
  /-- A synthesized `gᵢ`-key has not been drawn from before. -/
  synthesisKeyUndrawn : ∀ (s : GhostStateₗ) (s' : RealStateₗ)
    (st : GhostDS StmtIn pSpec U δ T_H T_P)
    (sIn : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)),
    ¬ ghostBad s → GhostRel s s' → s.ds = some st →
      popGhostTailByInput st.pendingP sIn = none →
      backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
        st.trace st.trΔ st.h_inv sIn (st.trace.length + 1) = .some out →
      TraceTableOps.inlu st.trΔ.p sIn = none →
      (s.pool (DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey
        (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out)).length = 0

end Obligations

/-! ## 4. The step coupling -/

section StepCoupling

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local instance instSampleableUSA : SampleableType U := (SampleableType.ofFintype _)

/-- The uniform sampler on permutation states is the vector sampler on `Σ^{r+c}`. -/
local instance instSampleableStateSA : SampleableType (CanonicalSpongeState U) :=
  inferInstanceAs (SampleableType (Vector U (SpongeSize.N U)))

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "RealStateₗ" => RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)

local notation "ghostImplₗ" => ghostImpl (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

local notation "GhostRelRestoredₗ" => GhostRelRestored (oSpec := oSpec) (δ := δ) (T_H := T_H)
  (T_P := T_P) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

local notation "FreshCollisionChargedₗ" => FreshCollisionCharged (oSpec := oSpec) (δ := δ)
  (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

local notation "GhostDrawFreshnessₗ" => GhostDrawFreshness (oSpec := oSpec) (δ := δ)
  (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

variable (oSpecImpl : QueryImpl oSpec ProbComp)

/-- The postcondition `relTriple_simulateQ_run_upToBad` asks for. -/
abbrev StepPost (q : (oSpec + duplexSpongeOracle StmtIn U).Domain)
    (p₁ : (oSpec + duplexSpongeOracle StmtIn U).Range q × GhostStateₗ)
    (p₂ : (oSpec + duplexSpongeOracle StmtIn U).Range q × RealStateₗ) : Prop :=
  ghostBad p₁.2 ∨ (p₁.1 = p₂.1 ∧ GhostRel p₁.2 p₂.2)

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **Face closer.**  A coupling in which the answers agree or a charged collision occurs gives
the `h_step` postcondition. -/
lemma stepPost_of_face (hAgree : GhostRelRestoredₗ oSpecImpl)
    {q : (oSpec + duplexSpongeOracle StmtIn U).Domain}
    {s : GhostStateₗ} {s' : RealStateₗ} (hbad : ¬ ghostBad s) (hR : GhostRel s s')
    (COL : (oSpec + duplexSpongeOracle StmtIn U).Range q → Prop)
    (hcol : ∀ zL ∈ support ((ghostImplₗ oSpecImpl q).run s), COL zL.1 → ghostBad zL.2)
    (h : RelTriple ((ghostImplₗ oSpecImpl q).run s) ((realImplLogged oSpecImpl q).run s')
      (fun zL zR => zL.1 = zR.1 ∨ COL zL.1)) :
    RelTriple ((ghostImplₗ oSpecImpl q).run s) ((realImplLogged oSpecImpl q).run s')
      (StepPost q) := by
  refine relTriple_post_mono (MeasureRelational.relTriple_and_support h) ?_
  rintro zL zR ⟨hzL, hzR, (heq | hc)⟩
  · rcases hAgree q s s' hbad hR zL hzL zR hzR heq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨heq, h'⟩
  · exact Or.inl (hcol zL hzL hc)

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **Abort closer.**  At the two aborting faces the ghost halts, so `ghostBad` holds on every
reachable outcome and the postcondition is discharged on the left alone. -/
lemma stepPost_of_abort
    {q : (oSpec + duplexSpongeOracle StmtIn U).Domain}
    {s : GhostStateₗ} {s' : RealStateₗ}
    (h : ∀ zL ∈ support ((ghostImplₗ oSpecImpl q).run s), ghostBad zL.2) :
    RelTriple ((ghostImplₗ oSpecImpl q).run s) ((realImplLogged oSpecImpl q).run s')
      (StepPost q) :=
  relTriple_post_mono
    (MeasureRelational.relTriple_of_forall_mem_support_left _ _
      (P := fun z : (oSpec + duplexSpongeOracle StmtIn U).Range q × GhostStateₗ =>
        ghostBad z.2) h)
    (fun _ _ hz => Or.inl hz)

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- A coupling in which the answers always agree gives the `h_step` postcondition. -/
lemma stepPost_of_face_exact (hAgree : GhostRelRestoredₗ oSpecImpl)
    {q : (oSpec + duplexSpongeOracle StmtIn U).Domain}
    {s : GhostStateₗ} {s' : RealStateₗ} (hbad : ¬ ghostBad s) (hR : GhostRel s s')
    (h : RelTriple ((ghostImplₗ oSpecImpl q).run s) ((realImplLogged oSpecImpl q).run s')
      (fun zL zR => zL.1 = zR.1)) :
    RelTriple ((ghostImplₗ oSpecImpl q).run s) ((realImplLogged oSpecImpl q).run s')
      (StepPost q) :=
  stepPost_of_face oSpecImpl hAgree hbad hR (fun _ => False) (fun _ _ hf => absurd hf id)
    (relTriple_post_mono h (fun _ _ hxy => Or.inl hxy))

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, Fintype (pSpec.Message i)] in
/-- A halted ghost is bad on every reachable outcome of a `pure` face. -/
lemma ghostBad_of_support_pure_abort {β : Type} (a : β) (s : GhostStateₗ) :
    ∀ z ∈ support (pure (a, s.abort) : ProbComp (β × GhostStateₗ)), ghostBad z.2 := by
  intro z hz
  have hz' : z = (a, s.abort) := by simpa using hz
  rw [hz']
  exact ghostBad_of_ds_eq_none s.abort rfl

omit [SpongeUnit U] in
/-- The ghost's fresh full-state draw is uniform on `Σ^{r+c}`. -/
lemma evalDist_freshState :
    (letI : MeasurableSpace (CanonicalSpongeState U) := ⊤
    𝒟[freshState (U := U)] = 𝒟[($ᵗ (CanonicalSpongeState U) : ProbComp _)]) := rfl

/-! ### One reply classification, with the full state

Answers are coupled on their projections, and the coupling is lifted back to the joint
answer/state laws. -/

local notation "GhostDSₗ" => GhostDS StmtIn pSpec U δ T_H T_P
local notation "Key" => GKey StmtIn pSpec U δ
local notation "Tail" => GhostTail StmtIn pSpec U δ
local notation "Entry" => GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)
local notation "Source" => oSpec + duplexSpongeOracle StmtIn U
local notation "S" => CanonicalSpongeState U

omit [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)] in
/-- At an undrawn block, the cache-pop face answers a uniform permutation state. -/
lemma evalDist_ghostPop_answer_of_undrawn (input : S) (tail : Tail) (rest : List Entry)
    (st : GhostDSₗ) (s : GhostStateₗ)
    (h : (s.pool tail.key).length = tail.nextIdx) :
    (letI : MeasurableSpace S := ⊤;
      𝒟[Prod.fst <$> ghostPop (T_H := T_H) (T_P := T_P) input tail rest st s] =
        𝒟[(freshState (U := U) : ProbComp S)]) := by
  let : MeasurableSpace S := ⊤
  rw [ghostPop_of_undrawn input tail rest st s h]
  simp only [map_bind, map_pure, materializePoppedGhostTail_fst]
  exact (evalDist_bind_rate_capacity (fun b c => d2sSynthesisState (U := U) b c)).trans
    (by simp only [d2sSynthesisState_segments, bind_pure]; rfl)

omit [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)] in
/-- At an untouched key with `L_V(i) ≠ 0`, the synthesis face answers a uniform permutation
state. -/
lemma evalDist_ghostSynthesis_answer_of_undrawn (input : S) (κ : Key)
    (st : GhostDSₗ) (s : GhostStateₗ)
    (hn : blockCount (U := U) (δ := δ) κ ≠ 0) (h : (s.pool κ).length = 0) :
    (letI : MeasurableSpace S := ⊤;
      𝒟[Prod.fst <$> ghostSynthesis (T_H := T_H) (T_P := T_P) input κ st s] =
        𝒟[(freshState (U := U) : ProbComp S)]) := by
  let : MeasurableSpace S := ⊤
  rw [ghostSynthesis_of_undrawn input κ st s hn h]
  simp only [map_bind, map_pure]
  exact (evalDist_bind_rate_capacity (fun b c => d2sSynthesisState (U := U) b c)).trans
    (by simp only [d2sSynthesisState_segments, bind_pure]; rfl)

/-- The ordinary forward answer law of the current normalized table. -/
def ghostForwardAnswer (st : GhostDSₗ) (input : S) : ProbComp S :=
  match TraceTableOps.inlu st.trΔ.p input with
  | none => freshState (U := U)
  | some output => pure output

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- Every forward step from a related non-bad state either makes the ghost bad, or has the
ordinary lookup/uniform answer law `ghostForwardAnswer`. -/
lemma ghostImpl_forward_answer_law
    (fresh : GhostDrawFreshness (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) oSpecImpl)
    (st : GhostDSₗ) (s : GhostStateₗ) (r : RealStateₗ) (live : s.ds = some st)
    (good : ¬ ghostBad s) (related : GhostRel s r) (input : S) :
    (∀ z ∈ support ((ghostImpl oSpecImpl (.inr (dsPermQuery input))).run s), ghostBad z.2) ∨
      (letI : MeasurableSpace S := ⊤;
        letI : MeasurableSpace ((Source).Range (.inr (dsPermQuery input))) := ⊤;
        𝒟[Prod.fst <$> (ghostImpl oSpecImpl (.inr (dsPermQuery input))).run s] =
          𝒟[ghostForwardAnswer st input]) := by
  obtain ⟨stR, hdsR, hlive⟩ := id related
  have hst : stR = st := Option.some.inj (hdsR.symm.trans live)
  subst stR
  cases hpop : popGhostTailByInput st.pendingP input with
  | some pair =>
    obtain ⟨tail, rest⟩ := pair
    have hlookup := fresh.popInputUnqueried s r st input tail rest good related live hpop
    obtain ⟨e, he, _, htail⟩ := popGhostTailByInput_some_mem st.pendingP input tail rest hpop
    have hundrawn := hlive.pool.pendingUndrawn e he
    rw [htail] at hundrawn
    right
    rw [ghostImpl_perm_pop oSpecImpl st s input tail rest live hpop, ghostForwardAnswer, hlookup]
    exact evalDist_ghostPop_answer_of_undrawn input tail rest st s hundrawn
  | none =>
    cases hbt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
        st.trace st.trΔ st.h_inv input (st.trace.length + 1) with
    | err =>
      -- A scan error is a sticky abort, so every outcome is already charged.
      left
      rw [ghostImpl_perm_err oSpecImpl st s input live hpop hbt]
      exact ghostBad_of_support_pure_abort _ _
    | noResult =>
      -- Without a recognized source, the ordinary lookup decides hit versus fresh draw.
      right
      cases hlookup : TraceTableOps.inlu st.trΔ.p input with
      | none =>
        rw [ghostImpl_perm_noResult_fresh oSpecImpl st s input live hpop hbt hlookup]
        simp [ghostForwardAnswer, hlookup]
      | some output =>
        rw [ghostImpl_perm_noResult_hit oSpecImpl st s input output live hpop hbt hlookup]
        simp [ghostForwardAnswer, hlookup]
    | some out =>
      cases himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out with
      | false =>
        -- A tuple outside the codec image uses the same ordinary permutation law.
        right
        cases hlookup : TraceTableOps.inlu st.trΔ.p input with
        | none =>
          rw [ghostImpl_perm_some_notImage_fresh oSpecImpl st s input out live hpop hbt
            himg hlookup]
          simp [ghostForwardAnswer, hlookup]
        | some output =>
          rw [ghostImpl_perm_some_notImage_hit oSpecImpl st s input output out live hpop hbt himg
            hlookup]
          simp [ghostForwardAnswer, hlookup]
      | true =>
        -- A recognized callback logs its key even on a hit. Fresh synthesis uses block 0.
        cases hlookup : TraceTableOps.inlu st.trΔ.p input with
        | none =>
          rw [ghostImpl_perm_some_miss oSpecImpl st s input out live hpop hbt himg hlookup]
          by_cases hn : blockCount (U := U) (δ := δ)
              (DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey out) = 0
          · left
            -- With no available block, synthesis aborts before producing a live state.
            rw [ghostSynthesis_of_blockCount_zero st _ input _ hn]
            exact ghostBad_of_support_pure_abort _ _
          · right
            rw [ghostForwardAnswer, hlookup]
            exact evalDist_ghostSynthesis_answer_of_undrawn input _ st (s.logKey _) hn
              (fresh.synthesisKeyUndrawn s r st input out good related live hpop hbt hlookup)
        | some output =>
          right
          rw [ghostImpl_perm_some_codec_hit oSpecImpl st s input output out live hpop hbt
            himg hlookup]
          simp [ghostForwardAnswer, hlookup]

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- A coupling of the answers (agreeing up to a charged collision) lifts to the `h_step`
postcondition on the joint answer/state laws. -/
lemma stepPost_of_answers (agree : GhostRelRestored (oSpec := oSpec) (δ := δ)
    (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) oSpecImpl)
    {q : (Source).Domain} {s : GhostStateₗ} {r : RealStateₗ}
    (good : ¬ ghostBad s) (related : GhostRel s r)
    (collision : (Source).Range q → Prop)
    (charged : ∀ z ∈ support ((ghostImpl oSpecImpl q).run s), collision z.1 → ghostBad z.2)
    (answers : RelTriple (Prod.fst <$> (ghostImpl oSpecImpl q).run s)
      (Prod.fst <$> (realImplLogged oSpecImpl q).run r) (fun a b => a = b ∨ collision a)) :
    RelTriple ((ghostImpl oSpecImpl q).run s) ((realImplLogged oSpecImpl q).run r)
      (StepPost q) :=
  stepPost_of_face oSpecImpl agree good related collision charged
    (MeasureRelational.relTriple_of_map answers)

omit [∀ i, DecidableEq (pSpec.Message i)] in
lemma stepPost_of_answers_exact (agree : GhostRelRestored (oSpec := oSpec) (δ := δ)
    (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) oSpecImpl)
    {q : (Source).Domain} {s : GhostStateₗ} {r : RealStateₗ}
    (good : ¬ ghostBad s) (related : GhostRel s r)
    (answers : RelTriple (Prod.fst <$> (ghostImpl oSpecImpl q).run s)
      (Prod.fst <$> (realImplLogged oSpecImpl q).run r) (· = ·)) :
    RelTriple ((ghostImpl oSpecImpl q).run s) ((realImplLogged oSpecImpl q).run r)
      (StepPost q) :=
  stepPost_of_face_exact oSpecImpl agree good related (MeasureRelational.relTriple_of_map answers)

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **`h_step` for Claim 5.21.**  From related non-bad states, one ghost query and one real query
are coupled so that either the answers agree and the states stay related, or the ghost is bad. -/
theorem ghostReal_step_coupling
    (hAgree : GhostRelRestoredₗ oSpecImpl)
    (hCollide : FreshCollisionChargedₗ oSpecImpl)
    (hFresh : GhostDrawFreshnessₗ oSpecImpl)
    (q : (oSpec + duplexSpongeOracle StmtIn U).Domain)
    (s : GhostStateₗ) (s' : RealStateₗ)
    (hbad : ¬ ghostBad s) (hR : GhostRel s s') :
    RelTriple ((ghostImplₗ oSpecImpl q).run s) ((realImplLogged oSpecImpl q).run s')
      (StepPost q) := by
  obtain ⟨st, hds, hlive⟩ := id hR
  rcases q with qa | qd
  · -- Ambient queries share one sample.
    apply stepPost_of_answers_exact oSpecImpl hAgree hbad hR
    rw [ghostImpl_ambient_live oSpecImpl st s qa hds, realImplLogged_answer,
      DuplexSpongeFS.Execution.lazyRealImpl_run_oSpec]
    simp
  · rcases qd with x | input | output
    · -- Hash hits agree; misses share a fresh capacity.
      apply stepPost_of_answers_exact oSpecImpl hAgree hbad hR
      cases lookup : TraceTableOps.inlu st.trΔ.h x with
      | none =>
        rw [ghostImpl_hash_miss oSpecImpl st s x hds lookup, realImplLogged_answer,
          DuplexSpongeFS.Execution.lazyRealImpl_run_hash_miss oSpecImpl x s'.lazy
            (hashCache_eq_none_of_inlu_eq_none hlive lookup)]
        simp only [map_bind, map_pure, bind_pure]
        refine relTriple_eqRel_of_evalDistEq (evalDistEq_iff_evalDist_eq.mpr ?_)
        let : MeasurableSpace (Vector U (SpongeSize.C U)) := ⊤
        let : MeasurableSpace ((Source).Range (.inr (.inl x))) := ⊤
        exact SampleableType.evalDist_uniformSample_inst_irrel _ _
      | some cap =>
        rw [ghostImpl_hash_hit oSpecImpl st s x cap hds lookup, realImplLogged_answer,
          DuplexSpongeFS.Execution.lazyRealImpl_run_hash_hit oSpecImpl x s'.lazy cap
            ((hlive.hashAgree x cap).2 lookup)]
        simp only [map_pure]
        exact relTriple_pure_pure rfl
    · -- All forward faces share one recorded/fresh redraw after their reply classification.
      rcases ghostImpl_forward_answer_law oSpecImpl hFresh st s s' hds hbad hR input with
        abort | law
      · exact stepPost_of_abort oSpecImpl abort
      · cases lookup : TraceTableOps.inlu st.trΔ.p input with
        | none =>
          apply stepPost_of_answers oSpecImpl hAgree (q := .inr (.inr (.inl input))) hbad hR
            (fun a => ∃ e ∈ s'.lazy.permTrace.edges, a = e.2)
            ((hCollide st s s' hbad hR hds).1 input lookup)
          simp only [ghostForwardAnswer, lookup] at law
          refine relTriple_of_evalDistEq_left (evalDistEq_iff_evalDist_eq.mpr law) ?_
          refine relTriple_of_evalDistEq_right (evalDistEq_iff_evalDist_eq.mpr
            (evalDist_realImplLogged_perm_answer_forward_fresh oSpecImpl s'
              ⟨input, unusedInput_of_inlu_eq_none hlive lookup⟩).symm) ?_
          simpa using relTriple_map (f := id) (g := Subtype.val)
            (R := fun a b => a = b ∨ ∃ e ∈ s'.lazy.permTrace.edges, a = e.2)
            (relTriple_uniform_vs_unusedOutputs (freshState (U := U)) evalDist_freshState
              s'.lazy.permTrace.edges ⟨input, unusedInput_of_inlu_eq_none hlive lookup⟩
              s'.lazy.permTrace.compatible)
        | some answer =>
          apply stepPost_of_answers_exact oSpecImpl hAgree hbad hR
          refine relTriple_eqRel_of_evalDistEq (evalDistEq_iff_evalDist_eq.mpr ?_)
          simp only [ghostForwardAnswer, lookup] at law
          exact law.trans (evalDist_realImplLogged_perm_answer_recorded oSpecImpl
            (.inl input) s' answer
            (fun p => reply_eq_of_mem_edges_forward _
              ((inlu_p_eq_some_iff_mem_edges hlive input answer).1 lookup) p)).symm
    · -- The inverse face redraws from the unused inputs of the same dual table.
      cases lookup : TraceTableOps.outlu st.trΔ.p output with
      | none =>
        apply stepPost_of_answers oSpecImpl hAgree (q := .inr (.inr (.inr output))) hbad hR
          (fun a => ∃ e ∈ s'.lazy.permTrace.edges, a = e.1)
          ((hCollide st s s' hbad hR hds).2 output lookup)
        rw [ghostImpl_permInv_miss oSpecImpl st s output hds lookup]
        simp only [map_bind, map_pure, bind_pure]
        refine relTriple_of_evalDistEq_right (evalDistEq_iff_evalDist_eq.mpr
          (evalDist_realImplLogged_perm_answer_inverse_fresh oSpecImpl s'
            ⟨output, unusedOutput_of_outlu_eq_none hlive lookup⟩).symm) ?_
        simpa using relTriple_map (f := id) (g := Subtype.val)
          (R := fun a b => a = b ∨ ∃ e ∈ s'.lazy.permTrace.edges, a = e.1)
          (relTriple_uniform_vs_unusedInputs (freshState (U := U)) evalDist_freshState
            s'.lazy.permTrace ⟨output, unusedOutput_of_outlu_eq_none hlive lookup⟩)
      | some answer =>
        apply stepPost_of_answers_exact oSpecImpl hAgree hbad hR
        refine relTriple_eqRel_of_evalDistEq (evalDistEq_iff_evalDist_eq.mpr ?_)
        rw [ghostImpl_permInv_hit oSpecImpl st s output answer hds lookup, map_pure]
        exact (evalDist_realImplLogged_perm_answer_recorded oSpecImpl (.inr output) s' answer
          (fun p => reply_eq_of_mem_edges_inverse _
            ((outlu_p_eq_some_iff_mem_edges hlive answer output).1 lookup) p)).symm

/-! ### The whole simulation, coupled -/

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **The two simulations are coupled up to `E`.**  Over any source computation, either the ghost
has gone bad or the two runs agree on the output and are still `R`-related. -/
theorem ghostReal_simulateQ_coupling
    (hAgree : GhostRelRestoredₗ oSpecImpl)
    (hCollide : FreshCollisionChargedₗ oSpecImpl)
    (hFresh : GhostDrawFreshnessₗ oSpecImpl)
    {α : Type} (oa : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (s : GhostStateₗ) (s' : RealStateₗ) (hR : GhostRel s s') (hbad : ¬ ghostBad s) :
    RelTriple ((simulateQ (ghostImplₗ oSpecImpl) oa).run s)
      ((simulateQ (realImplLogged oSpecImpl) oa).run s')
      (fun p₁ p₂ => ghostBad p₁.2 ∨ (p₁.1 = p₂.1 ∧ GhostRel p₁.2 p₂.2)) :=
  relTriple_simulateQ_run_upToBad (ghostImplₗ oSpecImpl) (realImplLogged oSpecImpl)
    ghostBad GhostRel
    (fun t s₀ hb => ghostBad_mono oSpecImpl s₀ t hb)
    (fun t s₀ s₀' hb hr => ghostReal_step_coupling oSpecImpl hAgree hCollide hFresh t s₀ s₀' hb hr)
    oa s s' hR hbad

end StepCoupling

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
