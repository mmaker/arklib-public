/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.BlockPool
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.LoggedRun

/-!
# Auxiliary sampling in the eager tower

An auxiliary fragment without verifier-message queries has the same joint law of value, pool and
filtered log under the eager tower's unit queries as under direct sampling.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleReduction

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack
open OracleComp.ProgramLogic.Relational

noncomputable section

section Sample

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  [DecidableEq StmtIn]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local instance instSampleableUGSm : SampleableType U := (SampleableType.ofFintype _)

local notation "stepInjₗ" => stepInj (oSpec := oSpec) (U := U)
  (gSpec (U := U) StmtIn pSpec δ)

variable (oSpecImpl : QueryImpl oSpec ProbComp)

/-! ## Auxiliary sampling over the block pool -/

/-- A stateless, pool-blind handler for `d2sQueryOracles`, sampling the `(Unit →ₒ U)` slot
uniformly. -/
def poolBlindImpl :
    QueryImpl (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
      ProbComp :=
  ⟨fun t =>
    match t with
    | .inl κ => ($ᵗ (Vector U (verifierMessageSize (pSpec := pSpec) κ.1)) : ProbComp _)
    | .inr (.inl _) => ($ᵗ U : ProbComp U)
    | .inr (.inr qUnif) => (show ProbComp (unifSpec.Range qUnif) from query
        (spec := unifSpec) qUnif)⟩

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeSize U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)] [DecidableEq StmtIn] in
@[simp] lemma poolBlindImpl_unit :
    poolBlindImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U) := rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeSize U]
  [VCVCompatible U]
  [DecidableEq U] [∀ i, VCVCompatible (pSpec.Message i)] [DecidableEq StmtIn] in
/-- Simulating one `d2sQueryOracles` query through `KeyLemma.stepInj`. -/
lemma simulateQ_stepInj_query
    (t : (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)).Domain) :
    simulateQ stepInjₗ (query (spec := d2sQueryOracles (U := U) (StmtIn := StmtIn)
        (pSpec := pSpec) (δ := δ)) t) = stepInjₗ t :=
  simulateQ_spec_query (r := OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
    (gSpec (U := U) StmtIn pSpec δ))) stepInjₗ t

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeSize U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)] [DecidableEq StmtIn] in
/-- Simulating one `d2sQueryOracles` query through the pool-blind reference handler. -/
lemma simulateQ_poolBlindImpl_query
    (t : (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)).Domain) :
    simulateQ (poolBlindImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
        (query (spec := d2sQueryOracles (U := U) (StmtIn := StmtIn)
          (pSpec := pSpec) (δ := δ)) t)
      = poolBlindImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) t :=
  simulateQ_spec_query (r := ProbComp)
    (poolBlindImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) t

local notation "AuxSpecₗ" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
  (δ := δ)
local notation "OuterSpecₗ" => oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
  (gSpec (U := U) StmtIn pSpec δ)
local notation "blindₗ" => poolBlindImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "isGₗ" => isGSpecQuery (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)

/-! Auxiliary fragments without verifier-message queries leave the pool unchanged. -/

/-- The value, filtered log and carrier of an auxiliary execution. -/
def poolBlindView {C α : Type} (p : (α × QueryLog OuterSpecₗ) × C) :
    (α × QueryLog (oSpec + gSpec (U := U) StmtIn pSpec δ)) × C :=
  ((p.1.1, filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) p.1.2), p.2)

omit [VCVCompatible StmtIn] [SpongeSize U] [∀ i, VCVCompatible (pSpec.Message i)]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [DecidableEq U] [DecidableEq StmtIn] in
/-- Without verifier-message queries, an auxiliary execution leaves its carrier unchanged and
its filtered log empty, jointly with its pool-blind value. -/
lemma loggedRun_auxiliary_of_noG {C A : Type} (base : QueryImpl OuterSpecₗ (StateT C ProbComp))
    (unit : ∀ c, (base (.inr (.inr (.inl ())))).run c =
      ($ᵗ U : ProbComp U) >>= fun u => pure (u, c))
    (unif : ∀ j c, (base (.inr (.inr (.inr j)))).run c =
      (query (spec := unifSpec) j) >>= fun u => pure (u, c))
    (X : OracleComp AuxSpecₗ A) (hX : IsQueryBoundP X isGₗ 0) (r : C) :
    poolBlindView <$> loggedRun base r (simulateQ stepInjₗ X) =
      (fun a => ((a, []), r)) <$> simulateQ blindₗ X := by
  induction X using OracleComp.inductionOn generalizing r with
  | pure a => simp [poolBlindView, filterD2SVerifierMessagePlusUnitQueryLog]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hX
    have ht : ¬ isGₗ t := hX.1.resolve_right (Nat.lt_irrefl 0)
    have hk : ∀ a, IsQueryBoundP (k a) isGₗ 0 := by intro a; simpa [ht] using hX.2 a
    have hq : (liftM (OracleSpec.query (spec := AuxSpecₗ) t) : OracleComp AuxSpecₗ
      ((AuxSpecₗ).Range t)) =
      query (spec := AuxSpecₗ) t := rfl
    rw [hq, simulateQ_bind, loggedRun_bind, map_bind, simulateQ_bind, map_bind]
    have hquery : loggedRun base r (simulateQ stepInjₗ (query (spec := AuxSpecₗ) t)) =
        (base (.inr t)).run r >>= fun z => pure ((z.1, [⟨.inr t, z.1⟩]), z.2) := by
      rw [simulateQ_stepInj_query]
      exact loggedRun_query base r (.inr t)
    rw [hquery]
    cases t with
    | inl g => exact (ht (by simp [isGSpecQuery])).elim
    | inr t =>
      cases t with
      | inl u =>
        cases u
        rw [unit, simulateQ_poolBlindImpl_query, poolBlindImpl_unit]
        simp only [bind_assoc, pure_bind, Functor.map_map]
        apply bind_congr
        intro u
        convert ih u (hk u) r using 1
        congr 1
      | inr j =>
        rw [unif, simulateQ_poolBlindImpl_query]
        simp only [bind_assoc, pure_bind, Functor.map_map]
        apply bind_congr
        intro u
        convert ih u (hk u) r using 1
        congr 1

end Sample

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
