/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.OracleComp.SimSemantics.StateT.Measure
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.Bisimulation
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.GameReduction

/-!
# Game normal forms for [CO25, Claim 5.21]

The two-phase normal form of `Hyb₀`, the `Hyb₁` handler at a fixed verifier-message table, the
honest verifier's duplex-sponge query count, the purity of the `Hyb₁` trace map, and the
arithmetic of `hyb0Hyb1Bound`.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage

/-! ## Bound arithmetic

`hyb0Hyb1Bound U tₕ tₚ tₚᵢ L = (7·T² − 3·T) / (2·|Σ|^c)` with `T = tₕ + 1 + tₚ + L + tₚᵢ`
([CO25, Claim 5.21]). -/

section Bounds

open scoped NNReal

/-- The query count `T = tₕ + 1 + tₚ + L + tₚᵢ`: the `+ 1` is the honest verifier's hash query
and `L` its permutation blocks. -/
def hybridQueryBudget (tₕ tₚ tₚᵢ L : ℕ) : ℕ := tₕ + 1 + tₚ + L + tₚᵢ

/-- `T ≥ 1` always: the honest verifier's start-hash query is unconditional. -/
lemma one_le_hybridQueryBudget (tₕ tₚ tₚᵢ L : ℕ) : 1 ≤ hybridQueryBudget tₕ tₚ tₚᵢ L := by
  unfold hybridQueryBudget; omega

variable {U : Type} [SpongeUnit U] [Fintype U] [SpongeSize U]

omit [SpongeUnit U] in
/-- Real-valued `T`, in the exact spelling used inside `hyb0Hyb1Bound`. -/
private lemma hyb0Hyb1Bound_eq (tₕ tₚ tₚᵢ L : ℕ) :
    hyb0Hyb1Bound U tₕ tₚ tₚᵢ L
      = (7 * (hybridQueryBudget tₕ tₚ tₚᵢ L : ℝ) ^ 2 - 3 * (hybridQueryBudget tₕ tₚ tₚᵢ L : ℝ))
          / (2 * ((Fintype.card U : ℕ) : ℝ) ^ (SpongeSize.C U)) := rfl

/-- The denominator of `hyb0Hyb1Bound` is positive (`|Σ| ≥ 1` since `SpongeUnit U`
supplies `0 : U`). -/
lemma hyb0Hyb1Bound_den_pos :
    (0 : ℝ) < 2 * ((Fintype.card U : ℕ) : ℝ) ^ (SpongeSize.C U) := by
  have hcard : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨0⟩
  have : (0 : ℝ) < ((Fintype.card U : ℕ) : ℝ) := by exact_mod_cast hcard
  positivity

/-- `hyb0Hyb1Bound` is nonnegative. -/
theorem hyb0Hyb1Bound_nonneg (tₕ tₚ tₚᵢ L : ℕ) :
    0 ≤ hyb0Hyb1Bound U tₕ tₚ tₚᵢ L := by
  rw [hyb0Hyb1Bound_eq]
  have hT : (1 : ℝ) ≤ (hybridQueryBudget tₕ tₚ tₚᵢ L : ℝ) := by
    exact_mod_cast one_le_hybridQueryBudget tₕ tₚ tₚᵢ L
  refine div_nonneg ?_ (le_of_lt (hyb0Hyb1Bound_den_pos (U := U)))
  nlinarith

/-- `2T²/|Σ|^c ≤ hyb0Hyb1Bound`, since `4T² ≤ 7T² − 3T` for `T ≥ 1`. -/
theorem two_mul_sq_le_hyb0Hyb1Bound (tₕ tₚ tₚᵢ L : ℕ) :
    (2 * (hybridQueryBudget tₕ tₚ tₚᵢ L : ℝ) ^ 2) / ((Fintype.card U : ℕ) : ℝ) ^ (SpongeSize.C U)
      ≤ hyb0Hyb1Bound U tₕ tₚ tₚᵢ L := by
  rw [hyb0Hyb1Bound_eq]
  have hT : (1 : ℝ) ≤ (hybridQueryBudget tₕ tₚ tₚᵢ L : ℝ) := by
    exact_mod_cast one_le_hybridQueryBudget tₕ tₚ tₚᵢ L
  have hK2 := hyb0Hyb1Bound_den_pos (U := U)
  rw [show (2 * (hybridQueryBudget tₕ tₚ tₚᵢ L : ℝ) ^ 2)
        / ((Fintype.card U : ℕ) : ℝ) ^ (SpongeSize.C U)
      = (2 * (2 * (hybridQueryBudget tₕ tₚ tₚᵢ L : ℝ) ^ 2))
        / (2 * ((Fintype.card U : ℕ) : ℝ) ^ (SpongeSize.C U)) from
      (mul_div_mul_left _ _ (two_ne_zero)).symm]
  refine (div_le_div_iff_of_pos_right hK2).mpr ?_
  nlinarith

end Bounds

/-! ## The `Hyb₀` game body as a bind chain -/

section GameBody

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U] {δ : Nat}

/-- **`dsfsGame` as a bind chain**: the logged prover run, then the logged verifier run, then
`pure (some …)`; the game never aborts. -/
theorem dsfsGame_run_eq (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    (dsfsGame (δ := δ) (StmtOut := StmtOut) V P).run
      = (simulateQ loggingOracle P).run >>= fun pr =>
          (simulateQ loggingOracle (runForwardVerifierWide δ V pr.1.1 pr.1.2)).run >>=
            fun vr =>
              pure (some (pr.1.1, vr.1, pr.1.2,
                pr.2.map (fun e => (SourceTag.prover, e))
                  ++ vr.2.map (fun e => (SourceTag.verifier, e)))) := by
  simp only [dsfsGame, OracleComp.ProgramLogic.Relational.optionT_run_liftM_bind]
  rfl

end GameBody

/-! ## The `Hyb₀` distribution and its trace post-processing -/

section Hyb0

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]

/-- The post-processing of `mappedDSFSGameDist` ([CO25, §5.8] lines 4–6): re-encode the salt
and run the trace map; a trace-map abort gives the empty trace. -/
def dsfsPostProcess
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
      (pSpec := pSpec) (U := U) (duplexSpongeOracle StmtIn U))
    (outputDS : Option (DSFSGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (U := U) (δ := δ))) :
    ProbComp (Option <| BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)) :=
  match outputDS with
  | none => return none
  | some ⟨stmtIn, stmtOut, nargString, fullTraceDS⟩ => do
      let π : FSSaltedNARGString pSpec Salt :=
        (SaltCodec.encode (Salt := Salt) nargString.1, nargString.2)
      let outputFS? ←
        runHybridTraceMap (instSampleable := (SampleableType.ofFintype _))
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          traceMap fullTraceDS
      match outputFS? with
      | none => return some (stmtIn, stmtOut, π, [])
      | some fullTraceFS => return some (stmtIn, stmtOut, π, fullTraceFS)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [VCVCompatible Salt] [VCVCompatible StmtIn] codec [DecidableEq StmtIn] [DecidableEq U] in
/-- `dsfsPostProcess` on a game output, with trace component `tr?.getD []`. -/
lemma dsfsPostProcess_some
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
      (pSpec := pSpec) (U := U) (duplexSpongeOracle StmtIn U))
    (z : DSFSGameOutput (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
      (pSpec := pSpec) (U := U) (δ := δ)) :
    dsfsPostProcess (StmtOut := StmtOut) traceMap (some z)
      = (fun tr? => some (z.1, z.2.1,
            (SaltCodec.encode (Salt := Salt) z.2.2.1.1, z.2.2.1.2), tr?.getD []))
          <$> runHybridTraceMap (instSampleable := (SampleableType.ofFintype _))
            (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
            traceMap z.2.2.2 := by
  obtain ⟨x, b, π, tr⟩ := z
  rw [dsfsPostProcess, map_eq_bind_pure_comp]
  refine bind_congr fun tr? => ?_
  cases tr? <;> rfl

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [VCVCompatible Salt] [VCVCompatible U] [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] in
/-- `dsfsGameDist` is the carrier sample bound into the simulated game body. -/
theorem dsfsGameDist_eq_bind {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl (oSpec + duplexSpongeOracle StmtIn U) (StateT σ ProbComp))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    dsfsGameDist (StmtOut := StmtOut) (δ := δ) init impl V P
      = init >>= fun k => (simulateQ impl ((dsfsGame (δ := δ) V P).run)).run' k := rfl

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [VCVCompatible Salt] [DecidableEq StmtIn] [DecidableEq U] [VCVCompatible StmtIn] in
/-- `mappedDSFSGameDist` is the DSFS game distribution bound into `dsfsPostProcess`. -/
theorem mappedDSFSGameDist_eq_bind {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl (oSpec + duplexSpongeOracle StmtIn U) (StateT σ ProbComp))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
      (pSpec := pSpec) (U := U) (duplexSpongeOracle StmtIn U)) :
    mappedDSFSGameDist (instSampleable := (SampleableType.ofFintype _))
        (Salt := Salt) init impl V P traceMap
      = dsfsGameDist (StmtOut := StmtOut) (δ := δ) init impl V P >>=
          dsfsPostProcess (StmtOut := StmtOut) traceMap := rfl

end Hyb0

/-! ## The `Hyb₁` handler at a fixed carrier -/

section Hyb1

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- **[CO25, §5.8]** The hybrid handler at a fixed verifier-message table `k`. -/
def hybFlatImpl [instSampleable : SampleableType U] {κ : Type} {verifierMessageSpec : OracleSpec κ}
    (oSpecImpl : QueryImpl oSpec ProbComp) (k : QueryImpl verifierMessageSpec Id) :
    QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp :=
  ⟨fun q =>
    match q with
    | .inl (qShared : ι) => oSpecImpl qShared
    | .inr (.inl (qVMsg : κ)) => pure (k qVMsg)
    | .inr (.inr (.inl (qUnit : Unit))) =>
        d2sUnitSampleImpl (instSampleable := instSampleable) (U := U) qUnit
    | .inr (.inr (.inr (qUnif : ℕ))) =>
        (show ProbComp (unifSpec.Range qUnif) from query (spec := unifSpec) qUnif)⟩

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [VCVCompatible Salt] [SaltCodec U δ Salt] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] [SpongeUnit U] [SpongeSize U] [VCVCompatible U] in
/-- `hybVerifierMessageImpl` only reads its carrier: it is `hybFlatImpl` at the fixed
realization. -/
theorem hybVerifierMessageImpl_run_readOnly [instSampleable : SampleableType U]
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    (oSpecImpl : QueryImpl oSpec ProbComp) :
    ∀ q k, (hybVerifierMessageImpl (instSampleable := instSampleable) (oSpec := oSpec) (U := U)
        (verifierMessageSpec := verifierMessageSpec) oSpecImpl q).run k =
      (fun answer => (answer, k)) <$>
        hybFlatImpl (instSampleable := instSampleable) (U := U) oSpecImpl k q := by
  rintro (qShared | qVMsg | qUnit | qUnif) k <;>
    simp [hybVerifierMessageImpl, hybFlatImpl, map_eq_bind_pure_comp]

end Hyb1

/-! ## Verifier query accounting

At an arbitrary ambient `oSpec`, the honest verifier makes one hash query, at most
`L_totalRateBlocks δ pSpec` permutation queries and no inverse-permutation query. -/

section VerifierQueries

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U] {δ : Nat}

omit [SpongeUnit U] in
/-- The ambient tail of the honest narrow verifier (`V.verify`'s own `oSpec` queries, lifted
into the narrow DSFS surface) makes exactly one wide-spec query per ambient query, on the
ambient slot. -/
private lemma optionT_run_liftM_ambient_query_bind {α : Type} (t : ι)
    (K : oSpec.Range t →
      OptionT (OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U)) α) :
    (((liftM (liftM (OracleSpec.query t) : OracleComp oSpec (oSpec.Range t)) :
        OptionT (OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U)) (oSpec.Range t)) >>=
      K)).run
      = (liftM ((oSpec + duplexSpongeForwardOracle StmtIn U).query (Sum.inl t)) :
          OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) _) >>=
        fun u => (K u).run := rfl

omit [SpongeUnit U] in
/-- `V.verify`'s own computation makes no query outside the ambient slot. -/
private lemma isQueryBoundP_ambientTail
    {p : (oSpec + duplexSpongeForwardOracle StmtIn U).Domain → Prop} [DecidablePred p]
    (hp : ∀ t : ι, ¬ p (Sum.inl t)) (Y : OracleComp oSpec (Option StmtOut)) :
    IsQueryBoundP
      ((do
        let v ← (liftM Y :
          OptionT (OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U)) (Option StmtOut))
        v.getM).run) p 0 := by
  induction Y using OracleComp.inductionOn with
  | pure r => rcases r with _ | s <;> exact isQueryBoundP_pure _ _ 0
  | query_bind t f ih =>
      rw [liftM_bind, bind_assoc, optionT_run_liftM_ambient_query_bind]
      refine (isQueryBoundP_query_bind_iff p (Sum.inl t) _ 0).mpr ⟨Or.inl (hp t), fun u => ?_⟩
      rw [ite_eq_right (hp t)]
      exact ih u

/-- **The honest narrow verifier makes exactly one DS hash query**, at an arbitrary ambient
`oSpec`: the single `DuplexSponge.start` query of `deriveTranscriptDSFS`. -/
theorem isQueryBoundP_toDSFS_hash
    (V : Verifier oSpec StmtIn StmtOut pSpec) (stmtIn : StmtIn)
    (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    IsQueryBoundP
      (((V.duplexSpongeFiatShamirForward δ).run stmtIn
        (fun i => match i with | ⟨0, _⟩ => nargString)).run)
      (isDSFSVHashQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) 1 := by
  dsimp only [Verifier.run, Verifier.duplexSpongeFiatShamirForward,
    DuplexSpongeFS.verifyWithDerivedTranscript]
  rw [OracleComp.ProgramLogic.Relational.optionT_run_liftM_bind]
  refine (isQueryBoundP_bind (n := 1) (m := 0)
    (isQueryBoundP_deriveTranscriptDSFS_hash (pSpec := pSpec) (StmtIn := StmtIn) (U := U)
      stmtIn nargString.1 nargString.2) (fun x _ => ?_)).mono (by omega)
  exact isQueryBoundP_ambientTail (fun _ h => h) _

/-- **The honest narrow verifier makes at most `L_totalRateBlocks δ pSpec` permutation
queries**, at an arbitrary ambient `oSpec`: `⌈δ/R⌉` salt-absorption blocks plus the protocol's
`L = L_P + L_V` transcript blocks. -/
theorem isQueryBoundP_toDSFS_perm
    (V : Verifier oSpec StmtIn StmtOut pSpec) (stmtIn : StmtIn)
    (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    IsQueryBoundP
      (((V.duplexSpongeFiatShamirForward δ).run stmtIn
        (fun i => match i with | ⟨0, _⟩ => nargString)).run)
      (isDSFSVPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
      (L_totalRateBlocks (U := U) δ pSpec) := by
  dsimp only [Verifier.run, Verifier.duplexSpongeFiatShamirForward,
    DuplexSpongeFS.verifyWithDerivedTranscript]
  rw [OracleComp.ProgramLogic.Relational.optionT_run_liftM_bind]
  refine (isQueryBoundP_bind (n := L_totalRateBlocks (U := U) δ pSpec) (m := 0)
    (isQueryBoundP_deriveTranscriptDSFS_perm (pSpec := pSpec) (StmtIn := StmtIn) (U := U)
      stmtIn nargString.1 nargString.2) (fun x _ => ?_)).mono (by omega)
  exact isQueryBoundP_ambientTail (fun _ h => h) _

/-! ### Transport along the pinned narrow→wide lift -/

section PinnedLift

/-- Decidability of the wide hash-slot predicate. -/
instance : DecidablePred (isProverHashQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :=
  fun q => match q with
  | .inl _ => .isFalse fun h => h
  | .inr (.inl _) => .isTrue trivial
  | .inr (.inr _) => .isFalse fun h => h

/-- Decidability of the wide permutation-slot predicate. -/
instance : DecidablePred (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :=
  fun q => match q with
  | .inl _ => .isFalse fun h => h
  | .inr (.inl _) => .isFalse fun h => h
  | .inr (.inr (.inl _)) => .isTrue trivial
  | .inr (.inr (.inr _)) => .isFalse fun h => h

/-- Decidability of the wide inverse-permutation-slot predicate. -/
instance : DecidablePred (isProverPermInvQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :=
  fun q => match q with
  | .inl _ => .isFalse fun h => h
  | .inr (.inl _) => .isFalse fun h => h
  | .inr (.inr (.inl _)) => .isFalse fun h => h
  | .inr (.inr (.inr _)) => .isTrue trivial

omit [SpongeUnit U] [SpongeSize U] codec in
/-- `IsQueryBoundP` does not depend on the `DecidablePred` instance. -/
lemma isQueryBoundP_decidable_irrel {ι' : Type} {spec : OracleSpec ι'} {α : Type}
    {p : spec.Domain → Prop} (i₁ i₂ : DecidablePred p) (oa : OracleComp spec α) (m : ℕ) :
    @IsQueryBoundP _ _ _ oa p i₁ m ↔ @IsQueryBoundP _ _ _ oa p i₂ m := by
  rw [Subsingleton.elim i₁ i₂]

attribute [local instance] dsfsForwardToFullLift

omit [SpongeUnit U] in
/-- The pinned lift sends the ambient slot to the ambient slot, the hash slot to the hash slot,
and the **forward**-permutation slot to the **forward**-permutation slot (never `p⁻¹`). -/
lemma liftedIndex_dsfsForwardToFullLift
    (t : (oSpec + duplexSpongeForwardOracle StmtIn U).Domain) :
    liftedIndex (spec₁ := oSpec + duplexSpongeForwardOracle StmtIn U)
        (spec₂ := oSpec + duplexSpongeOracle StmtIn U) t
      = (match t with
        | .inl i => .inl i
        | .inr (.inl stmt) => .inr (.inl stmt)
        | .inr (.inr s) => .inr (.inr (.inl s))) := by
  rcases t with i | q
  · rfl
  · rcases q with stmt | s <;> rfl

omit [SpongeUnit U] in
/-- Hash-slot membership is preserved by the pinned lift. -/
lemma isProverHashQuery_liftedIndex_iff
    (t : (oSpec + duplexSpongeForwardOracle StmtIn U).Domain) :
    isProverHashQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (liftedIndex (spec₁ := oSpec + duplexSpongeForwardOracle StmtIn U)
          (spec₂ := oSpec + duplexSpongeOracle StmtIn U) t)
      ↔ isDSFSVHashQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U) t := by
  rw [liftedIndex_dsfsForwardToFullLift]
  rcases t with i | q
  · exact Iff.rfl
  · rcases q with stmt | s <;> exact Iff.rfl

omit [SpongeUnit U] in
/-- Permutation-slot membership is preserved by the pinned lift. -/
lemma isProverPermQuery_liftedIndex_iff
    (t : (oSpec + duplexSpongeForwardOracle StmtIn U).Domain) :
    isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (liftedIndex (spec₁ := oSpec + duplexSpongeForwardOracle StmtIn U)
          (spec₂ := oSpec + duplexSpongeOracle StmtIn U) t)
      ↔ isDSFSVPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U) t := by
  rw [liftedIndex_dsfsForwardToFullLift]
  rcases t with i | q
  · exact Iff.rfl
  · rcases q with stmt | s <;> exact Iff.rfl

omit [SpongeUnit U] in
/-- **No narrow verifier query lands on the `p⁻¹` slot** under the lift
`dsfsForwardToFullLift`. -/
lemma not_isProverPermInvQuery_liftedIndex
    (t : (oSpec + duplexSpongeForwardOracle StmtIn U).Domain) :
    ¬ isProverPermInvQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (liftedIndex (spec₁ := oSpec + duplexSpongeForwardOracle StmtIn U)
          (spec₂ := oSpec + duplexSpongeOracle StmtIn U) t) := by
  rw [liftedIndex_dsfsForwardToFullLift]
  rcases t with i | q
  · exact fun h => h
  · rcases q with stmt | s <;> exact fun h => h

/-- **`𝒱^{h,p}` makes exactly one DS hash query** on the wide Lemma 5.1 surface. -/
theorem isQueryBoundP_runForwardVerifierWide_hash
    (V : Verifier oSpec StmtIn StmtOut pSpec) (stmtIn : StmtIn)
    (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    IsQueryBoundP (runForwardVerifierWide (oSpec := oSpec) δ V stmtIn nargString)
      (isProverHashQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) 1 := by
  rw [runForwardVerifierWide, ← liftComp_dsfsForwardToFullLift]
  exact IsQueryBoundP.liftComp_of_iff (isProverHashQuery_liftedIndex_iff (U := U))
    (isQueryBoundP_toDSFS_hash V stmtIn nargString)

/-- **`𝒱^{h,p}` makes at most `L_totalRateBlocks δ pSpec` permutation queries** on the
wide Lemma 5.1 surface. -/
theorem isQueryBoundP_runForwardVerifierWide_perm
    (V : Verifier oSpec StmtIn StmtOut pSpec) (stmtIn : StmtIn)
    (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    IsQueryBoundP (runForwardVerifierWide (oSpec := oSpec) δ V stmtIn nargString)
      (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
      (L_totalRateBlocks (U := U) δ pSpec) := by
  rw [runForwardVerifierWide, ← liftComp_dsfsForwardToFullLift]
  exact IsQueryBoundP.liftComp_of_iff (isProverPermQuery_liftedIndex_iff (U := U))
    (isQueryBoundP_toDSFS_perm V stmtIn nargString)

/-- **`𝒱^{h,p}` makes no inverse-permutation query at all** — [CO25, Figure 4 line 3], enforced at
the type level by the narrow forward-only spec plus the pinned lift. -/
theorem isQueryBoundP_runForwardVerifierWide_permInv
    (V : Verifier oSpec StmtIn StmtOut pSpec) (stmtIn : StmtIn)
    (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    IsQueryBoundP (runForwardVerifierWide (oSpec := oSpec) δ V stmtIn nargString)
      (isProverPermInvQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) 0 := by
  rw [runForwardVerifierWide, ← liftComp_dsfsForwardToFullLift]
  exact isQueryBoundP_liftComp_of_forall_not (not_isProverPermInvQuery_liftedIndex (U := U)) _

/-! ### Combined prover-‖-verifier DS query budget `T` -/

omit [SpongeUnit U] [SpongeSize U] codec in
/-- **Additivity of `IsQueryBoundP`**: if every `r`-query is a `p`-query or a `q`-query, the
`r`-budget is the sum of the two. -/
theorem isQueryBoundP_of_cover {ι' : Type} {spec : OracleSpec ι'} {α : Type}
    {p q r : spec.Domain → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    {oa : OracleComp spec α} {a b : ℕ}
    (hp : IsQueryBoundP oa p a) (hq : IsQueryBoundP oa q b)
    (hcover : ∀ t, r t → p t ∨ q t) :
    IsQueryBoundP oa r (a + b) := by
  induction oa using OracleComp.inductionOn generalizing a b with
  | pure x => exact isQueryBoundP_pure _ _ _
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hp hq
      rw [isQueryBoundP_query_bind_iff]
      have hc := hcover t
      have hpPos := hp.1
      have hqPos := hq.1
      refine ⟨by grind, fun u => ?_⟩
      refine (ih u (hp.2 u) (hq.2 u)).mono ?_
      split_ifs <;> grind

omit codec in
/-- **The Lemma 5.1 prover budget in aggregate form**: a `(tₕ, tₚ, tₚᵢ)`-bounded malicious
argument prover makes at most `tₕ + tₚ + tₚᵢ` duplex-sponge queries of any kind. -/
theorem isQueryBoundP_dsQuery_of_isProverQueryBound
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {tₕ tₚ tₚᵢ : ℕ}
    (hBound : IsProverQueryBound P tₕ tₚ tₚᵢ) :
    IsQueryBoundP P (isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
      (tₕ + tₚ + tₚᵢ) := by
  classical
  obtain ⟨hh, hp, hpi⟩ := hBound
  have hh' : IsQueryBoundP P
      (isProverHashQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) tₕ :=
    (isQueryBoundP_decidable_irrel _ _ P tₕ).mp hh
  have hp' : IsQueryBoundP P
      (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) tₚ :=
    (isQueryBoundP_decidable_irrel _ _ P tₚ).mp hp
  have hpi' : IsQueryBoundP P
      (isProverPermInvQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) tₚᵢ :=
    (isQueryBoundP_decidable_irrel _ _ P tₚᵢ).mp hpi
  have hperm : IsQueryBoundP P
      (fun t => isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U) t ∨
        isProverPermInvQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U) t) (tₚ + tₚᵢ) :=
    isQueryBoundP_of_cover hp' hpi' (fun _ h => h)
  refine (isQueryBoundP_of_cover
    (r := isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) hh' hperm ?_).mono
    (by omega)
  rintro (t | t | t | t) h
  · exact absurd h (fun h => h)
  · exact Or.inl trivial
  · exact Or.inr (Or.inl trivial)
  · exact Or.inr (Or.inr trivial)

/-- **The honest verifier's aggregate DS query budget**: one hash query plus at most
`L_totalRateBlocks δ pSpec` permutation queries, and nothing else. -/
theorem isQueryBoundP_dsQuery_runForwardVerifierWide
    (V : Verifier oSpec StmtIn StmtOut pSpec) (stmtIn : StmtIn)
    (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    IsQueryBoundP (runForwardVerifierWide (oSpec := oSpec) δ V stmtIn nargString)
      (isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
      (1 + L_totalRateBlocks (U := U) δ pSpec) := by
  have hperm : IsQueryBoundP (runForwardVerifierWide (oSpec := oSpec) δ V stmtIn nargString)
      (fun t => isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U) t ∨
        isProverPermInvQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U) t)
      (L_totalRateBlocks (U := U) δ pSpec) :=
    (isQueryBoundP_of_cover
      (isQueryBoundP_runForwardVerifierWide_perm V stmtIn nargString)
      (isQueryBoundP_runForwardVerifierWide_permInv V stmtIn nargString)
      (fun _ h => h)).mono (by omega)
  refine (isQueryBoundP_of_cover
    (r := isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
    (isQueryBoundP_runForwardVerifierWide_hash V stmtIn nargString) hperm ?_).mono (by omega)
  rintro (t | t | t | t) h
  · exact absurd h (fun h => h)
  · exact Or.inl trivial
  · exact Or.inr (Or.inl trivial)
  · exact Or.inr (Or.inr trivial)

/-- If the prover makes at most `t` duplex-sponge queries, the prover followed by the honest
verifier makes at most `hybridQueryBudget 0 t 0 L`. -/
theorem isQueryBoundP_dsQuery_prover_bind_verifier_total
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (V : Verifier oSpec StmtIn StmtOut pSpec) {t : ℕ}
    (hBound : IsQueryBoundP P
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t) :
    IsQueryBoundP (P >>= fun z => runForwardVerifierWide (oSpec := oSpec) δ V z.1 z.2)
      (isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
      (hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec)) := by
  refine (isQueryBoundP_bind hBound
    (fun z _ => isQueryBoundP_dsQuery_runForwardVerifierWide V z.1 z.2)).mono ?_
  unfold hybridQueryBudget
  omega

end PinnedLift

end VerifierQueries

/-! ## The `Hyb₁` trace map is pure -/

section LogAlgebra

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U] {δ : Nat}

/-! ### `hyb1TraceTranslation` is a pure `filterMap` -/

variable {Salt : Type} [SaltCodec U δ Salt] [DecidableEq U] [∀ i, Fintype (pSpec.Message i)]

/-- `hyb1TraceTranslation` as a list function: decode each verifier-message answer, parse the
encoded prefix (dropping entries that do not parse) and re-key the salt; ambient entries and tags
are kept. -/
def hyb1TraceTranslationList
    (log : TaggedQueryLog (oSpec + gSpec (U := U) StmtIn pSpec δ)) :
    TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec) :=
  (log.map fun e => (e.1,
      gToELogEntry (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) e.2)
    ).filterMap fun e =>
      match e with
      | ⟨tg, ⟨.inl q, r⟩⟩ => some (tg, ⟨.inl q, r⟩)
      | ⟨tg, ⟨.inr ⟨roundIdx, (stmt, salt, encodedProverMessages)⟩, verifierMessage⟩⟩ =>
          match hybEncodedProverMessagesBefore?
              (pSpec := pSpec) (U := U) roundIdx encodedProverMessages with
          | some messagesBefore =>
              some (tg, ⟨.inr ⟨roundIdx,
                ((stmt, SaltCodec.encode (Salt := Salt) salt), messagesBefore)⟩, verifierMessage⟩)
          | none => none

variable [DecidableEq StmtIn]

omit [DecidableEq StmtIn] [SpongeSize U] in
/-- **`hyb1TraceTranslation` never aborts**: it is the pure list function
`hyb1TraceTranslationList`. -/
theorem hyb1TraceTranslation_eq_pure
    (log : TaggedQueryLog (oSpec + gSpec (U := U) StmtIn pSpec δ)) :
    hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
        (pSpec := pSpec) (U := U) log
      = pure (hyb1TraceTranslationList (Salt := Salt) log) := by
  rw [hyb1TraceTranslation_eq_hyb2TraceTranslation_map (Salt := Salt),
    hyb2TraceTranslation_eq_filterMap, hyb1TraceTranslationList]
  refine congrArg pure (List.filterMap_congr fun e _ => ?_)
  obtain ⟨tg, q, r⟩ := e
  rcases q with q | ⟨roundIdx, stmt, salt, ems⟩
  · rfl
  · rcases hparse : hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U) roundIdx ems with
      _ | msgs <;> simp [hparse]

omit [SpongeSize U] [DecidableEq StmtIn] in
/-- `hyb1TraceTranslationList` is a `++`-homomorphism. -/
@[simp] lemma hyb1TraceTranslationList_append
    (l₁ l₂ : TaggedQueryLog (oSpec + gSpec (U := U) StmtIn pSpec δ)) :
    hyb1TraceTranslationList (Salt := Salt) (l₁ ++ l₂)
      = hyb1TraceTranslationList (Salt := Salt) l₁ ++
        hyb1TraceTranslationList (Salt := Salt) l₂ := by
  rw [hyb1TraceTranslationList, List.map_append, List.filterMap_append]
  rfl

omit [SpongeSize U] codec [DecidableEq StmtIn] [DecidableEq U]
  [∀ i, Fintype (pSpec.Message i)] in
/-- Running a pure trace map is `pure`. -/
lemma runHybridTraceMap_of_pure [instSampleable : SampleableType U]
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
      (pSpec := pSpec) (U := U) verifierMessageSpec)
    (log : TaggedQueryLog (oSpec + verifierMessageSpec))
    (tr : TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec))
    (h : traceMap log = pure tr) :
    runHybridTraceMap (instSampleable := instSampleable) (oSpec := oSpec) (StmtIn := StmtIn)
        (pSpec := pSpec) (U := U) traceMap log
      = pure (some tr) := by
  rw [runHybridTraceMap, h]
  rfl

omit [DecidableEq StmtIn] [SpongeSize U] in
/-- **The `Hyb₁` trace map is deterministic**: it returns `some` of
`hyb1TraceTranslationList`. -/
theorem runHybridTraceMap_hyb1TraceTranslation [instSampleable : SampleableType U]
    (log : TaggedQueryLog (oSpec + gSpec (U := U) StmtIn pSpec δ)) :
    runHybridTraceMap (instSampleable := instSampleable) (oSpec := oSpec) (StmtIn := StmtIn)
        (pSpec := pSpec) (U := U) (Salt := Salt)
        (hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U)) log
      = pure (some (hyb1TraceTranslationList (Salt := Salt) log)) :=
  runHybridTraceMap_of_pure _ _ _ (hyb1TraceTranslation_eq_pure log)

end LogAlgebra

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
