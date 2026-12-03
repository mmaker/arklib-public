/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.SchedulePins
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostRestoreShape
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostPoolHistory

/-!
# Fresh ghost draws and charged collisions

At a permutation miss, a draw already used by the real table repeats a capacity in the ghost's
trace, so `E` fires. A pending key has no forward edge, and a synthesis finds its key's pool
empty.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS
open DuplexSpongeFS.Hyb0Hyb1

noncomputable section

/-! ## 1. Charging a non-redundant occurrence to `E`

Facts about a duplex-sponge trace, its base trace [CO25, Def. 5.6] and the capacity-duplication
event [CO25, Def. 5.7]. -/

section Charge

variable {StmtIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U]

omit [SpongeUnit U] in
/-- **The charge.**  Appending a *non-redundant* occurrence whose answer capacity `c` the base
trace has already seen — as the answer capacity of one of its entries, or as the query capacity
of one of its permutation entries — fires the Def. 5.7 capacity-duplication event. -/
private lemma E_append_of_capacity_seen
    {tr : QueryLog (duplexSpongeOracle StmtIn U)}
    {enew : Sigma (duplexSpongeOracle StmtIn U)}
    {c : Vector U (SpongeSize.C U)}
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace tr) enew)
    (hcap : answerCap enew = c)
    (hseen : (∃ e ∈ getBaseTrace tr, answerCap e = c) ∨
      (∃ x y : CanonicalSpongeState U,
        (⟨dsPermQuery x, y⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ getBaseTrace tr ∧
          x.capacitySegment = c) ∨
      (∃ x y : CanonicalSpongeState U,
        (⟨dsPermInvQuery x, y⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ getBaseTrace tr ∧
          x.capacitySegment = c)) :
    E (tr ++ [enew]) := by
  by_contra hE
  have hbase := getBaseTrace_append_singleton_of_not_redundant tr enew hnr
  have hfresh := answerCap_append_singleton_fresh hbase (not_E_dup_of_not_E _ hE)
  rcases hseen with ⟨e, hemem, hec⟩ | ⟨x, y, hemem, hxc⟩ | ⟨x, y, hemem, hxc⟩
  · -- Answer-capacity injectivity separates the new retained answer from every earlier answer.
    exact hfresh.1 e hemem (by rw [hcap, hec])
  · -- Arm 4 separates the new answer from every earlier forward input capacity.
    exact hfresh.2 _ (List.mem_append_left _ hemem) _ rfl (by rw [hcap, hxc])
  · -- Arm 5 supplies the same separation from earlier inverse query capacities.
    exact hfresh.2 _ (List.mem_append_left _ hemem) _ rfl (by rw [hcap, hxc])

omit [SpongeUnit U] in
/-- **The forward charge.**  A forward query at a state with no recorded edge, answered by a
state `u` that the trace already maps *into*, fires `E`. -/
theorem E_append_permFwd_of_hasPermEdge_right
    {tr : QueryLog (duplexSpongeOracle StmtIn U)}
    {sIn u x : CanonicalSpongeState U}
    (hfresh : ¬ HasPermEdge tr sIn u) (hedge : HasPermEdge tr x u) :
    E (tr ++ [(⟨dsPermQuery sIn, u⟩ : Sigma (duplexSpongeOracle StmtIn U))]) := by
  refine E_append_of_capacity_seen (c := u.capacitySegment) (GhostHistory.fresh_forward hfresh)
    rfl ?_
  rcases hasPermEdge_getBaseTrace hedge with h | h
  · -- the earlier occurrence is forward: `u` is its *answer*
    exact Or.inl ⟨⟨dsPermQuery x, u⟩, h, rfl⟩
  · -- the earlier occurrence is inverse: `u` is its *query*
    exact Or.inr (Or.inr ⟨u, x, h, rfl⟩)

omit [SpongeUnit U] in
/-- **The inverse charge.**  An inverse query at a state with no recorded edge, answered by a
state `u` that the trace already maps *out of*, fires `E`. -/
theorem E_append_permInv_of_hasPermEdge_left
    {tr : QueryLog (duplexSpongeOracle StmtIn U)}
    {sOut u y : CanonicalSpongeState U}
    (hfresh : ¬ HasPermEdge tr u sOut) (hedge : HasPermEdge tr u y) :
    E (tr ++ [(⟨dsPermInvQuery sOut, u⟩ : Sigma (duplexSpongeOracle StmtIn U))]) := by
  refine E_append_of_capacity_seen (c := u.capacitySegment) (GhostHistory.fresh_inverse hfresh)
    rfl ?_
  rcases hasPermEdge_getBaseTrace hedge with h | h
  · -- the earlier occurrence is forward: `u` is its *query*
    exact Or.inr (Or.inl ⟨u, y, h, rfl⟩)
  · -- the earlier occurrence is inverse: `u` is its *answer*
    exact Or.inl ⟨⟨dsPermInvQuery y, u⟩, h, rfl⟩

end Charge

/-! ## 2. Reading the ghost's edges off the invariant

`GhostRelLive.mirror` and `permAgree` turn the real table into edges of the ghost's trace. -/

section GhostEdges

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

/-- **`mirror`, in edge form.**  `tr_∇.p` records `(a, b)` exactly when the trace has the
permutation edge `a ↦ b` in one of its two orientations. -/
lemma hasPermEdge_iff_mem_entries_p (hlive : GhostRelLive st s s')
    (a b : CanonicalSpongeState U) :
    HasPermEdge st.trace a b ↔ (a, b) ∈ TraceTableOps.entries st.trΔ.p :=
  hlive.mirror.2 a b

/-- **Every real edge is a ghost edge.**  `permAgree` then `mirror`. -/
lemma hasPermEdge_of_mem_edges (hlive : GhostRelLive st s s')
    {e : CanonicalSpongeState U × CanonicalSpongeState U}
    (h : e ∈ s'.lazy.permTrace.edges) : HasPermEdge st.trace e.1 e.2 :=
  (hasPermEdge_iff_mem_entries_p hlive e.1 e.2).mpr ((hlive.permAgree e.1 e.2).mp h)

/-- **A missed forward lookup really means "no successor".**  Under `¬E` every recorded pair is a
*unique* forward lookup (`Hyb0Hyb1.inlu_p_eq_some_of_not_E`), so `inlu … = none` rules out the
pair, not merely its unambiguity. -/
lemma not_hasPermEdge_of_inlu_eq_none (hlive : GhostRelLive st s s') (hE : ¬ E st.trace)
    {sIn : CanonicalSpongeState U} (hinlu : TraceTableOps.inlu st.trΔ.p sIn = none)
    (y : CanonicalSpongeState U) : ¬ HasPermEdge st.trace sIn y := by
  intro hy
  have hmem := (hasPermEdge_iff_mem_entries_p hlive sIn y).mp hy
  have hsome := inlu_p_eq_some_of_not_E st.trace st.trΔ hE hlive.normalized.isSubset hmem
  exact absurd (hinlu.symm.trans hsome) (by simp)

/-- **A missed inverse lookup really means "no predecessor".**  Dual of
`not_hasPermEdge_of_inlu_eq_none`, through `Hyb0Hyb1.outlu_p_eq_some_of_not_E`. -/
lemma not_hasPermEdge_of_outlu_eq_none (hlive : GhostRelLive st s s') (hE : ¬ E st.trace)
    {sOut : CanonicalSpongeState U} (houtlu : TraceTableOps.outlu st.trΔ.p sOut = none)
    (x : CanonicalSpongeState U) : ¬ HasPermEdge st.trace x sOut := by
  intro hx
  have hmem := (hasPermEdge_iff_mem_entries_p hlive x sOut).mp hx
  have hsome := outlu_p_eq_some_of_not_E st.trace st.trΔ hE hlive.normalized.isSubset hmem
  exact absurd (houtlu.symm.trans hsome) (by simp)

end GhostEdges

/-! ## 3. The two lookup-missing faces append exactly the answered occurrence -/

section PostTrace

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "GhostDSₗ" => GhostDS StmtIn pSpec U δ T_H T_P

local notation "ghostImplₗ" => ghostImpl (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **The forward face, after a missed lookup.**  Every live outcome extends the trace by exactly
`⟨p sIn, answer⟩`; the `BackTrack = err` and degenerate `L_V(i) = 0` faces halt the oracle wrapper
and are vacuous. -/
lemma perm_post_trace_of_inlu_eq_none (oSpecImpl : QueryImpl oSpec ProbComp)
    (st : GhostDSₗ) (s : GhostStateₗ) (sIn : CanonicalSpongeState U)
    (hds : s.ds = some st) (hinlu : TraceTableOps.inlu st.trΔ.p sIn = none) :
    ∀ z ∈ support ((ghostImplₗ oSpecImpl (.inr (dsPermQuery sIn))).run s),
      ∀ st', z.2.ds = some st' → st'.trace = st.trace ++ [⟨dsPermQuery sIn, z.1⟩] := by
  have _ := hinlu
  intro z hz st' hst'
  exact (ghostImpl_run_shape oSpecImpl _ st s hds z hz st' hst').1

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **The inverse face, after a missed lookup.**  One face, one fresh state, one appended
occurrence `⟨p⁻¹ sOut, answer⟩`. -/
lemma permInv_post_trace_of_outlu_eq_none (oSpecImpl : QueryImpl oSpec ProbComp)
    (st : GhostDSₗ) (s : GhostStateₗ) (sOut : CanonicalSpongeState U)
    (hds : s.ds = some st) (houtlu : TraceTableOps.outlu st.trΔ.p sOut = none) :
    ∀ z ∈ support ((ghostImplₗ oSpecImpl (.inr (dsPermInvQuery sOut))).run s),
      ∀ st', z.2.ds = some st' → st'.trace = st.trace ++ [⟨dsPermInvQuery sOut, z.1⟩] := by
  have _ := houtlu
  intro z hz st' hst'
  exact (ghostImpl_run_shape oSpecImpl _ st s hds z hz st' hst').1

end PostTrace

/-! ## 4. `FreshCollisionCharged` -/

section Collision

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local notation "FreshCollisionChargedₗ" => FreshCollisionCharged (oSpec := oSpec) (δ := δ)
  (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **A fresh-permutation collision is charged to `E`** (`FreshCollisionCharged`): at a permutation
face whose lookup missed, a draw that is already an output (resp. input) of the real table is
already in the ghost's trace, so its capacity repeats and `E` fires. -/
theorem freshCollisionCharged_holds (oSpecImpl : QueryImpl oSpec ProbComp) :
    FreshCollisionChargedₗ oSpecImpl := by
  intro st s s' hbad hR hds
  obtain ⟨stR, hdsR, hlive⟩ := id hR
  have hstEq : stR = st := Option.some.inj (hdsR.symm.trans hds)
  subst hstEq
  have hE : ¬ E stR.trace := fun h => hbad ((ghostBad_some_iff (st := stR) (s := s) hds).mpr h)
  constructor
  · -- forward: the draw is already an output of the real table
    intro sIn hinlu zL hzL hcol
    obtain ⟨e, hemem, heq⟩ := hcol
    rcases hzds : zL.2.ds with _ | stPost
    · exact ghostBad_of_ds_eq_none (s := zL.2) hzds
    · refine (ghostBad_some_iff (st := stPost) (s := zL.2) hzds).mpr ?_
      rw [perm_post_trace_of_inlu_eq_none oSpecImpl stR s sIn hds hinlu zL hzL stPost hzds]
      exact E_append_permFwd_of_hasPermEdge_right (x := e.1)
        (not_hasPermEdge_of_inlu_eq_none hlive hE hinlu zL.1)
        (by rw [heq]; exact hasPermEdge_of_mem_edges hlive hemem)
  · -- inverse: the draw is already an input of the real table
    intro sOut houtlu zL hzL hcol
    obtain ⟨e, hemem, heq⟩ := hcol
    rcases hzds : zL.2.ds with _ | stPost
    · exact ghostBad_of_ds_eq_none (s := zL.2) hzds
    · refine (ghostBad_some_iff (st := stPost) (s := zL.2) hzds).mpr ?_
      rw [permInv_post_trace_of_outlu_eq_none oSpecImpl stR s sOut hds houtlu zL hzL stPost hzds]
      exact E_append_permInv_of_hasPermEdge_left (y := e.2)
        (not_hasPermEdge_of_outlu_eq_none hlive hE houtlu zL.1)
        (by rw [heq]; exact hasPermEdge_of_mem_edges hlive hemem)

end Collision

/-! ## 5. `GhostDrawFreshness`

The pop face's input is an unqueried forward state, and the synthesis face's `gᵢ`-key has an
empty pool. -/

section Freshness

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "GhostDSₗ" => GhostDS StmtIn pSpec U δ T_H T_P

local notation "RealStateₗ" => RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)

/-! ### The pop face -/

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **A pending key has no forward edge in `tr_∇.p`.**  `GhostCacheInvariant.forwardUnseen`
excludes the forward orientation, and answer-capacity injectivity under `¬E` the inverse one. -/
theorem inlu_eq_none_of_pending
    {st : GhostDSₗ} {s : GhostStateₗ} {s' : RealStateₗ}
    {sIn : CanonicalSpongeState U}
    {tail : GhostTail StmtIn pSpec U δ}
    {cacheTail : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))}
    (hbad : ¬ ghostBad s) (hR : GhostRel s s') (hds : s.ds = some st)
    (hpop : popGhostTailByInput st.pendingP sIn = some (tail, cacheTail)) :
    TraceTableOps.inlu st.trΔ.p sIn = none := by
  obtain ⟨stR, hdsR, hlive⟩ := id hR
  have hstEq : stR = st := Option.some.inj (hdsR.symm.trans hds)
  subst hstEq
  have hE : ¬ E stR.trace := fun h => hbad ((ghostBad_some_iff (st := stR) (s := s) hds).mpr h)
  obtain ⟨e, hemem, hkey, -⟩ :=
    popGhostTailByInput_some_mem stR.pendingP sIn tail cacheTail hpop
  exact (hlive.reachable.frontiers stR hdsR hE).lookup_none stR.trΔ hlive.mirror
    (List.mem_map.mpr ⟨e, hemem, hkey⟩)

/-! ### The synthesis face

A second synthesis at the same `gᵢ`-key is ruled out by `GhostKeyAnchored`. -/

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **The undrawn-key premise at the synthesis face.** The `gᵢ`-key of a synthesis has an empty
pool: an anchored earlier synthesis at the same key would, by key determinacy, start at `sIn`,
whose forward lookup missed. -/
theorem pool_length_eq_zero_of_synthesis (hnd : NondegenerateRounds pSpec)
    {st : GhostDSₗ} {s : GhostStateₗ} {s' : RealStateₗ}
    {sIn : CanonicalSpongeState U}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (hbad : ¬ ghostBad s) (hR : GhostRel s s') (hds : s.ds = some st)
    (hanchor : GhostKeyAnchored s.pool st)
    (hbt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      st.trace st.trΔ st.h_inv sIn (st.trace.length + 1) = .some out)
    (hinlu : TraceTableOps.inlu st.trΔ.p sIn = none) :
    (s.pool (DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey
      (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out)).length = 0 := by
  obtain ⟨stR, hdsR, hlive⟩ := id hR
  have hstEq : stR = st := Option.some.inj (hdsR.symm.trans hds)
  subst hstEq
  have hE : ¬ E stR.trace := fun h => hbad ((ghostBad_some_iff (st := stR) (s := s) hds).mpr h)
  rw [hanchor.pool_eq_nil_of_synthesis hnd hE hlive.hashFunctional hbt hinlu]
  rfl

end Freshness

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
