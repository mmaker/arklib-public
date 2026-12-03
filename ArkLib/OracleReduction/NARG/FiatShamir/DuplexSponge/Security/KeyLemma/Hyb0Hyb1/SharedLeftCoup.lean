/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.SharedLeftDefs
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostRelFinal
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostChainInvFwd
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.TraceReadback
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.Joint

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.TraceAgreement

/-!
# The ghost/real coupling of the experiments

The ghost experiment and `realRight` have equal outputs unless the ghost is bad
([CO25, Claim 5.21]).
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleReduction
open OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.BadEventDS

noncomputable section

section SharedCoup

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local notation "GhostStateᶜ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "RealStateᶜ" => RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)

local notation "DSNARGStringᶜ" => DSFSTypedNARGString (pSpec := pSpec) (U := U) δ

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **The trace law**: from related final states with a good ghost, the final reads of the ghost
and real experiments are coupled with equal outputs. -/
theorem traceAgreementShared_holds (x : StmtIn) (π : DSNARGStringᶜ)
    (stmtOut? : Option StmtOut) (s : GhostStateᶜ) (s' : RealStateᶜ)
    (hR : GhostRel s s') (hgood : ¬ ghostBad s) :
    RelTriple
      (ghostSharedRead (Salt := Salt) (T_H := T_H) (T_P := T_P) x π (stmtOut?, s))
      (realFinalOutput (Salt := Salt) (T_H := T_H) (T_P := T_P) x π stmtOut? s')
      (fun a b => ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) a ∨ a.1 = b) := by
  obtain ⟨st, hst⟩ := not_ghostBad_ds_isSome s hgood
  have hsome : s.ds.isSome := by rw [hst]; rfl
  have hlaw := traceLawCore_holds (Salt := Salt) s s s' hR hgood rfl rfl
  have hEq : (fun a => a.1) <$> ghostSharedRead (Salt := Salt) (StmtOut := StmtOut)
        x π (stmtOut?, s)
      = (fun t => some (x, stmtOut?, (SaltCodec.encode (Salt := Salt) π.1, π.2), t))
        <$> (hyb1TraceTranslationList (Salt := Salt) <$> ghostCompleteLog s) := by
    rw [ghostSharedRead, ite_eq_left hsome, ghostFinalOutput_eq_map]
    simp [map_eq_bind_pure_comp, bind_assoc]
  refine relTriple_post_mono
    (MeasureRelational.relTriple_of_map_evalDistEq (spec₁ := unifSpec) (spec₂ := unifSpec)
      (f := fun a => a.1) (evalDistEq_iff_evalDist_eq.mpr ?_)) fun _ _ h => Or.inr h
  let _ : MeasurableSpace (Option (BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := ⊤
  rw [hEq, realFinalOutput_eq_map_realTraceRun]
  exact ((evalDistEq_iff_evalDist_eq.mpr hlaw).map _).evalDist_eq

variable (oSpecImpl : QueryImpl oSpec ProbComp)
  (V : Verifier oSpec StmtIn StmtOut pSpec)
  (P : MaliciousProver oSpec pSpec StmtIn U δ)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **The ghost experiment and the real experiment have equal outputs unless the ghost is
bad.** -/
theorem relTriple_ghostLeftSharedFlagged_realRight (hnd : NondegenerateRounds pSpec) :
    RelTriple
      (ghostLeftSharedFlagged (Salt := Salt) (T_H := T_H) (T_P := T_P) oSpecImpl V P)
      (realRight (Salt := Salt) (T_H := T_H) (T_P := T_P) oSpecImpl V P)
      (fun a b => ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) a ∨ a.1 = b) := by
  rw [ghostLeftSharedFlagged, realRight]
  refine relTriple_bind
    (ghostReal_simulateQ_coupling_final oSpecImpl hnd P ghostInit realInit
      GhostRel.init not_ghostBad_ghostInit) ?_
  rintro pr₁ pr₂ hpost
  by_cases hbad : ghostBad pr₁.2
  · refine relTriple_post_mono (MeasureRelational.relTriple_of_forall_mem_support_left _ _
      (P := fun z => ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) z) ?_)
      (fun _ _ h => Or.inl h)
    split
    · intro z hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ Or.inl (flagBad_none (StmtIn := StmtIn) (U := U))
    · intro z hz
      obtain ⟨sh, hsh, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      exact ghostSharedRead_bad pr₁.1.1 pr₁.1.2 sh
        (ghostBad_run_mono oSpecImpl _ _ (ghostFlip_hg_bad pr₁.2 hbad) _ hsh) z hz
  · obtain ⟨heq, hR⟩ := hpost.resolve_left hbad
    obtain ⟨hRflip, hbadflip⟩ := ghostFlip_hg pr₁.2 pr₂.2 hR hbad
    rw [← heq]
    split
    · rename_i hnone
      exact absurd (ghostBad_of_ds_eq_none pr₁.2 hnone) hbad
    · refine relTriple_bind
        (ghostReal_simulateQ_coupling_final oSpecImpl hnd
          (runForwardVerifierWide (oSpec := oSpec) (StmtOut := StmtOut) δ V pr₁.1.1 pr₁.1.2)
          (ghostFlip pr₁.2) (realFlip pr₂.2) hRflip hbadflip) ?_
      rintro sh₁ sh₂ hpost'
      by_cases hbad' : ghostBad sh₁.2
      · refine relTriple_post_mono
          (MeasureRelational.relTriple_of_forall_mem_support_left _ _
            (P := fun z => ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) z)
            (ghostSharedRead_bad pr₁.1.1 pr₁.1.2 sh₁ hbad'))
          (fun _ _ h => Or.inl h)
      · obtain ⟨hdecision, hR'⟩ := hpost'.resolve_left hbad'
        rw [← hdecision]
        exact traceAgreementShared_holds pr₁.1.1 pr₁.1.2 sh₁.1 sh₁.2 sh₂.2 hR' hbad'

end SharedCoup

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
