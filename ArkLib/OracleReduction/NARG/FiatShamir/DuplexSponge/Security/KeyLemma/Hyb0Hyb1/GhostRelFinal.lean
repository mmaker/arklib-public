/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostKeyAnchor
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostPoolHistory

/-!
# The whole-run ghost/real coupling

Ghost and real runs of any oracle computation, from related states, have equal answers and
related final states unless the ghost is bad.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

open OracleComp.ProgramLogic.Relational

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS
open DuplexSpongeFS.Hyb0Hyb1

noncomputable section

section Final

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

variable (oSpecImpl : QueryImpl oSpec ProbComp)

local notation "ghostImplₗ" => ghostImpl (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **One step restores `GhostRel`** unless the ghost goes bad: the ghost-only clauses come from
the post-state's reachability certificates, the pairwise ones from the two step shapes. -/
theorem ghostRelRestored_final (hnd : NondegenerateRounds pSpec) :
    GhostRelRestored (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) oSpecImpl := by
  classical
  intro q s s' hbad hR zL hzL zR hzR heq
  by_cases hnextBad : ghostBad zL.2
  · exact Or.inl hnextBad
  obtain ⟨st, hds, hlive⟩ := id hR
  obtain ⟨st', hdsL⟩ := not_ghostBad_ds_isSome zL.2 hnextBad
  have reachable := GhostReachable.step hlive.reachable oSpecImpl q zL hzL
  have hgood : ¬ E st'.trace := by
    intro he
    exact hnextBad ((ghostBad_some_iff st' zL.2 hdsL).mpr he)
  rcases q with qa | qd
  · have hgs := ghostImpl_run_ambient_support oSpecImpl qa st s hds zL hzL
    obtain ⟨hlazy, hrlog, hrph⟩ := realImplLogged_support_ambient oSpecImpl s' qa zR hzR
    have hstEq : st' = st := by
      have hst : (s.logAmbient ⟨qa, zL.1⟩).ds = some st' := by rw [← hgs]; exact hdsL
      rw [show (s.logAmbient ⟨qa, zL.1⟩).ds = s.ds from rfl, hds] at hst
      exact (Option.some.inj hst).symm
    subst hstEq
    have hrlog' : zR.2.log = s'.log ++ [(s'.phase, ⟨.inl qa, zL.1⟩)] := by
      rw [heq]
      exact hrlog
    exact Or.inr (ghostRelLive_of_ambient_step hlive reachable hgs hlazy hrlog' hrph hds)
  · obtain ⟨hgt, hgn, hcompat, hglog, hgph⟩ :=
      ghostImpl_run_shape oSpecImpl qd st s hds zL hzL st' hdsL
    obtain ⟨⟨hmirror, hnorm, hfun⟩, hcache, hpool, hchain, hanchor, hdrawn, hwalks⟩ :=
      reachable.certificates hnd st' hdsL hgood
    rcases ghostKeyLog_of_step oSpecImpl hnd hbad hR hzL hdsL with hb | hklog
    · exact Or.inl hb
    obtain ⟨hrl, hrlog, hrph⟩ := realImplLogged_support_step oSpecImpl s' qd zR hzR
    have hrl' : RealStepLazy s'.lazy zR.2.lazy qd zL.1 := by rw [heq]; exact hrl
    have hrlog' : zR.2.log = s'.log ++ [(s'.phase, ⟨.inr qd, zL.1⟩)] := by
      rw [heq]
      exact hrlog
    refine Or.inr ⟨st', hdsL, ?_⟩
    refine
      { reachable := reachable
        traceEq := ?_
        mirror := hmirror
        normalized := hnorm
        hashAgree := hashAgree_of_step hlive hgn hcompat hrl'
        permAgree := permAgree_of_step hlive hgn hrl'
        cache := hcache
        pool := hpool
        ambientEq := ?_
        phaseEq := ?_
        hashFunctional := hfun
        poolChain := hchain
        keyAnchored := hanchor
        pendingDrawn := hdrawn
        pendingWalks := hwalks
        keyLog := by rw [hrlog']; exact hklog }
    · rw [hgt, hlive.traceEq, hrlog', dsTraceOfLog_untagged_append_ds]
    · rw [hglog, hlive.ambientEq, hrlog', realLogAmbient_append_ds]
    · rw [hgph, hlive.phaseEq, hrph]

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **The run-level ghost/real coupling** [CO25, Claim 5.21]: on every oracle computation, the ghost
and the lazy real duplex sponge agree on the answer and stay `GhostRel`-related, unless the ghost
has gone bad. -/
theorem ghostReal_simulateQ_coupling_final (hnd : NondegenerateRounds pSpec)
    {α : Type} (oa : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (s : GhostStateₗ) (s' : RealStateₗ) (hR : GhostRel s s') (hbad : ¬ ghostBad s) :
    RelTriple
      ((simulateQ (ghostImplₗ oSpecImpl) oa).run s)
      ((simulateQ (realImplLogged oSpecImpl) oa).run s')
      (fun p₁ p₂ => ghostBad p₁.2 ∨ (p₁.1 = p₂.1 ∧ GhostRel p₁.2 p₂.2)) :=
  ghostReal_simulateQ_coupling oSpecImpl (ghostRelRestored_final oSpecImpl hnd)
    (freshCollisionCharged_holds oSpecImpl) (ghostDrawFreshness_of_rel oSpecImpl hnd) oa s s' hR
    hbad

end Final

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
