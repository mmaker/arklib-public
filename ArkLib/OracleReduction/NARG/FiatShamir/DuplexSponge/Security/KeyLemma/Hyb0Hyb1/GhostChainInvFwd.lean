/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostChainInvCap
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ReplayInvariant

/-!
# Chain data for the replay law

The pool-chain clause of the coupling invariant gives the chain data the replay law needs, which
establishes the trace law at related terminal states.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleReduction
open scoped ENNReal

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Hyb0Hyb1
open DuplexSpongeFS.Backtrack DuplexSpongeFS.Lookahead

noncomputable section

section GhostChain

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "RealStateₗ" => RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)

local notation "GhostDSₗ" => GhostDS StmtIn pSpec U δ T_H T_P

/-! ## 1. The chain transport along a pool chain -/

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **The two tables walk the same chain out of an anchored key's anchor.**  Every position the
ghost's `tr_∇.p` realizes is realized, at the same state, by the replay's forward-only table, and
its capacity is anchored (`CapAnchored`) in the real log's duplex-sponge trace. -/
theorem chainStates_logTrDelta_of_poolChain
    {s : GhostStateₗ} {s' : RealStateₗ} (hR : GhostRel s s') (hbad : ¬ ghostBad s)
    {st : GhostDSₗ} (hds : s.ds = some st)
    {keyState : GKey StmtIn pSpec U δ →
      Option (CanonicalSpongeState U)}
    (hpc : GhostPoolChain (T_H := T_H) (T_P := T_P) keyState s.pool st)
    (κ : GKey StmtIn pSpec U δ)
    {s₀ : CanonicalSpongeState U} (hks : keyState κ = some s₀) :
    ∀ (j : ℕ) {t : CanonicalSpongeState U},
      ChainStates (U := U) st.trΔ.p s₀ j = some t →
        ChainStates (U := U)
            (logTrDelta (T_H := T_H) (T_P := T_P) (oSpec := oSpec) s'.log).p s₀ j = some t ∧
          CapAnchored (StmtIn := StmtIn)
            (logDSTrace (oSpec := oSpec) (U := U) s'.log) t.capacitySegment := by
  obtain ⟨stR, hdsR, hlive⟩ := id hR
  have hstEq : stR = st := Option.some.inj (hdsR.symm.trans hds)
  subst hstEq
  have hmir : stR.trΔ.MirrorsQueryLog (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn)
      (U := U) (TaggedQueryLog.untagged s'.log)) := hlive.traceEq ▸ hlive.mirror
  have hcap : CapAnchored (StmtIn := StmtIn) (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn)
      (U := U) (TaggedQueryLog.untagged s'.log)) s₀.capacitySegment :=
    hlive.traceEq ▸ hpc.anchorCap κ s₀ hks
  exact chainStates_ofQueryLogForwardOnly_of_capAnchored
    (not_E_dsTraceOfLog_of_ghostRel hR hbad)
    (isSubsetOfQueryLog_of_mirrorsQueryLog _ _ hmir) hcap

/-! ## 2. The pop discipline at the `StdTrace` table -/

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **`NoUndeliveredSuccessor` at the replay's own table**: the `StdTrace` chain out of an
anchored key's anchor stops one past the drawn prefix, unless the key is saturated. -/
theorem noUndeliveredSuccessor_logTrDelta_of_poolChain
    {s : GhostStateₗ} {s' : RealStateₗ} (hR : GhostRel s s') (hbad : ¬ ghostBad s)
    {st : GhostDSₗ} (hds : s.ds = some st)
    {keyState : GKey StmtIn pSpec U δ →
      Option (CanonicalSpongeState U)}
    (hpc : GhostPoolChain (T_H := T_H) (T_P := T_P) keyState s.pool st)
    (κ : GKey StmtIn pSpec U δ) :
    NoUndeliveredSuccessor (T_P := T_P) s.pool keyState
      (logTrDelta (T_H := T_H) (T_P := T_P) (oSpec := oSpec) s'.log).p κ := by
  intro s₀ hks
  obtain ⟨stR, hdsR, hlive⟩ := id hR
  have hstEq : stR = st := Option.some.inj (hdsR.symm.trans hds)
  subst hstEq
  by_cases hsat : (s.pool κ).length = blockCount (U := U) (δ := δ) κ
  · exact Or.inr hsat
  refine Or.inl ?_
  -- An unsaturated anchored key still has a tail.
  have hex : ∃ e ∈ stR.pendingP, e.tail.key = κ := by
    by_contra hno
    refine hsat (hpc.saturated κ (by rw [hks]; simp) ?_)
    intro e he hkey
    exact hno ⟨e, he, hkey⟩
  obtain ⟨e, he, hkey⟩ := hex
  have hundrawn : (s.pool κ).length = e.tail.nextIdx := by
    have h := hlive.pool.pendingUndrawn e he
    rwa [hkey] at h
  obtain ⟨s₀', hks', hchain⟩ := hpc.pending e he
  rw [hkey] at hks'
  have hs₀ : s₀' = s₀ := Option.some.inj (hks'.symm.trans hks)
  subst hs₀
  have hpos : ChainStates (U := U) stR.trΔ.p s₀' ((s.pool κ).length) = some e.stateIn := by
    rw [hundrawn]; exact hchain
  obtain ⟨hstd, hcap⟩ :=
    chainStates_logTrDelta_of_poolChain hR hbad hds hpc κ hks _ hpos
  rw [chainStates_succ, hstd, Option.bind_some]
  refine chainStep_ofQueryLogForwardOnly_eq_none_of_forwardUnseen
    (not_E_dsTraceOfLog_of_ghostRel hR hbad) hcap ?_
  intro b
  have h := hlive.cache.forwardUnseen e he b
  rwa [hlive.traceEq] at h

/-! ## 3. The coin law's ghost half, and the capstone -/

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **`GhostMissChainReady` from the anchoring converse.**  The length bound and chain consistency
come from the pool-chain clause carried across the two tables, the pop discipline from
`noUndeliveredSuccessor_logTrDelta_of_poolChain`, and the firing clause from
`GhostFiringAnchored`. -/
theorem ghostMissChainReady_of_firingAnchored
    (hfire : GhostFiringAnchored (oSpec := oSpec) (δ := δ) (pSpec := pSpec)
      (StmtIn := StmtIn) (U := U) (T_H := T_H) (T_P := T_P)) :
    GhostMissChainReady (oSpec := oSpec) (δ := δ) (pSpec := pSpec)
      (StmtIn := StmtIn) (U := U) (T_H := T_H) (T_P := T_P) := by
  intro s s' hR hbad
  obtain ⟨st, hds, hlive⟩ := id hR
  obtain ⟨keyState, hpc⟩ := hlive.poolChain
  refine ⟨keyState, fun κ => hpc.consistent.lengthLe κ, ?_, ?_⟩
  · intro κ _ s₀ hks
    refine ⟨fun j b hb => ?_, ?_⟩
    · obtain ⟨t, ht, hrate⟩ := hpc.consistent.drawnIsChain κ s₀ hks j b hb
      exact ⟨t, (chainStates_logTrDelta_of_poolChain hR hbad hds hpc κ hks (j + 1) ht).1, hrate⟩
    · exact noUndeliveredSuccessor_logTrDelta_of_poolChain hR hbad hds hpc κ s₀ hks
  · intro tag sIn rr out hmem hbt himg _
    exact hfire s s' hR hbad st hds keyState hpc tag sIn rr out hmem hbt himg

/-! ### The firing clause at the replay table

The ghost's trace is the duplex-sponge part of the real log, so `GhostPoolChain.firingAnchored`
transports to the replay table in one step. -/

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **The anchoring converse holds** (`GhostFiringAnchored`): `GhostPoolChain.firingAnchored`,
read at the duplex-sponge trace of the real log. -/
theorem ghostFiringAnchored_holds :
    GhostFiringAnchored (oSpec := oSpec) (δ := δ) (pSpec := pSpec)
      (StmtIn := StmtIn) (U := U) (T_H := T_H) (T_P := T_P) := by
  intro s s' hR hbad st hds keyState hpc tag sIn rr out hmem hbt himg
  obtain ⟨stR, hdsR, hlive⟩ := id hR
  have hstEq : stR = st := Option.some.inj (hdsR.symm.trans hds)
  subst hstEq
  refine hpc.firingAnchored sIn out ⟨⟨rr, ?_⟩, ?_, himg⟩
  · have hmemU : (⟨.inr (dsPermQuery sIn), rr⟩ :
        Sigma (oSpec + duplexSpongeOracle StmtIn U))
        ∈ TaggedQueryLog.untagged s'.log :=
      List.mem_map.mpr ⟨(tag, ⟨.inr (dsPermQuery sIn), rr⟩), hmem, rfl⟩
    rw [hlive.traceEq]
    exact List.mem_filterMap.mpr ⟨_, hmemU, rfl⟩
  · rw [hlive.traceEq]
    exact hbt

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **The coin law's ghost half**: the ghost's pool is chain-ready at the replay table
(`GhostMissChainReady`). -/
theorem ghostMissChainReady_holds :
    GhostMissChainReady (oSpec := oSpec) (δ := δ) (pSpec := pSpec)
      (StmtIn := StmtIn) (U := U) (T_H := T_H) (T_P := T_P) :=
  ghostMissChainReady_of_firingAnchored ghostFiringAnchored_holds

variable (oSpecImpl : QueryImpl oSpec ProbComp)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **The trace law** (`TraceLawCore`) holds at every related non-bad pair. -/
theorem traceLawCore_holds {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt] :
    TraceLawCore (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
      (U := U) (δ := δ) (T_H := T_H) (T_P := T_P) :=
  traceLawCore_of_ghostChain (Salt := Salt) ghostMissChainReady_holds realKeyLogEqGhostLog_holds

end GhostChain

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
