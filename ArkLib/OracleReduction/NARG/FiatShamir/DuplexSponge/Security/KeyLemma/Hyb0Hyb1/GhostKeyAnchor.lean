/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostFreshness
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostRelRestore

/-!
# Draw freshness from key provenance

Key provenance (a key with a non-empty pool was synthesized at a recorded forward query whose
`BackTrack` output names it) is read off the coupling invariant, and with it both block-drawing
faces draw fresh.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS
open DuplexSpongeFS.Hyb0Hyb1

noncomputable section

section Step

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

/-! ## Key provenance read off `GhostRel` -/

omit [∀ i, DecidableEq (pSpec.Message i)]
   in
/-- Key provenance (`GhostKeyAnchored`) at a live `GhostRel`-related state. -/
lemma keyAnchored_of_rel {s : GhostStateₗ} {s' : RealStateₗ} {st : GhostDSₗ}
    (hR : GhostRel s s') (hds : s.ds = some st) : GhostKeyAnchored s.pool st := by
  obtain ⟨stR, hdsR, hlive⟩ := id hR
  have hstEq : stR = st := Option.some.inj (hdsR.symm.trans hds)
  subst hstEq
  exact hlive.keyAnchored

omit [∀ i, DecidableEq (pSpec.Message i)]
   in
/-- **The two block-drawing faces are fresh** (`GhostDrawFreshness`): a pending key has no forward
edge, and a synthesized key, whose provenance is read off `GhostRel`, has an empty pool. -/
theorem ghostDrawFreshness_of_rel (oSpecImpl : QueryImpl oSpec ProbComp)
    (hnd : NondegenerateRounds pSpec) :
    GhostDrawFreshness (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) oSpecImpl where
  popInputUnqueried := fun _ _ _ _ _ _ hbad hR hds hpop =>
    inlu_eq_none_of_pending hbad hR hds hpop
  synthesisKeyUndrawn := fun _ _ _ _ _ hbad hR hds _ hbt hinlu =>
    pool_length_eq_zero_of_synthesis hnd hbad hR hds (keyAnchored_of_rel hR hds) hbt hinlu

end Step

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
