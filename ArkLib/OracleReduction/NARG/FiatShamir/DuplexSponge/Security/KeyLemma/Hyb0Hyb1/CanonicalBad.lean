/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.CanonicalObserver
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.BadProbability

/-!
# The bad-event bound for the canonical observer

The canonical observer's bad event is the flag of the raw source computation, so the first-bad
count bounds it by `Q²/|Σ|^c`, for separate and for combined prover-query budgets.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleReduction
open scoped ENNReal

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.BadEventDS DuplexSpongeFS.AbortAnalysis

noncomputable section

section SharedBad

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local instance instSampleableUSEB : SampleableType U := (SampleableType.ofFintype _)

local notation "HybSpecₛ" =>
  oSpec + D2SVerifierMessagePlusUnitOracle (U := U) (gSpec (U := U) StmtIn pSpec δ)

variable (oSpecImpl : QueryImpl oSpec ProbComp)
  (V : Verifier oSpec StmtIn StmtOut pSpec)
  (P : MaliciousProver oSpec pSpec StmtIn U δ)

/-- **The bad-event flag, uninterpreted**: one source computation running the malicious prover
from `d2sInitState` and then the honest verifier on the prover's `D2SQuery` state. A prover abort
gives `none`. -/
def eagerSharedSyntactic : OracleComp HybSpecₛ (DSTraceFlag StmtIn U) := do
  let pr ← rawSyntacticRun (T_H := T_H) (T_P := T_P) P d2sInitState
  match pr.1 with
  | none => pure none
  | some xπ => do
      let sh ← rawSyntacticRun (T_H := T_H) (T_P := T_P)
        (runForwardVerifierWide (oSpec := oSpec) (StmtOut := StmtOut) δ V xπ.1 xπ.2) pr.2.1
      pure (rawFlag (T_H := T_H) (T_P := T_P) sh)

/-- The same flag at a fixed verifier-message table `g`. -/
def eagerSharedG (g : QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id) :
    ProbComp (DSTraceFlag StmtIn U) :=
  simulateQ (eagerBase (U := U) oSpecImpl g)
    (eagerSharedSyntactic (T_H := T_H) (T_P := T_P) (StmtOut := StmtOut) V P)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- The flag at a fixed table `g` is two consecutive raw runs. -/
theorem eagerSharedG_eq_rawLegs (g : QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id) :
    eagerSharedG (T_H := T_H) (T_P := T_P) (StmtOut := StmtOut) oSpecImpl V P g
      = (do
          let pr ← statefulRawRun (T_H := T_H) (T_P := T_P) oSpecImpl
            ((implG (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) oSpecImpl g).liftTarget
              (StateT Unit ProbComp)) P d2sInitState ()
          match pr.1 with
          | none => pure none
          | some xπ => do
              let sh ← statefulRawRun (T_H := T_H) (T_P := T_P) oSpecImpl
                ((implG (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) oSpecImpl g).liftTarget
                  (StateT Unit ProbComp))
                (runForwardVerifierWide (oSpec := oSpec) (StmtOut := StmtOut) δ V xπ.1 xπ.2)
                pr.2.1 ()
              pure (rawFlag (T_H := T_H) (T_P := T_P) sh)) := by
  rw [eagerSharedG, eagerSharedSyntactic, simulateQ_bind, simulateQ_rawSyntacticRun]
  refine bind_congr fun pr => ?_
  cases pr.1 with
  | none => simp
  | some xπ =>
      rw [simulateQ_bind, simulateQ_rawSyntacticRun]
      refine bind_congr fun sh => ?_
      simp

/-- Combined-query budget version: the prover contributes at most `t` counted calls. -/
theorem prEvent_eagerSharedG_bad_le_total (hRounds : NondegenerateRounds pSpec)
    (t : ℕ) (hBound : IsQueryBoundP P
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t)
    (g : QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id) :
    Pr{let z ← eagerSharedG (T_H := T_H) (T_P := T_P) (StmtOut := StmtOut) oSpecImpl V P g}[
        flagBad (StmtIn := StmtIn) (U := U) z]
      ≤ ((hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) *
          hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞)
          / capacitySpaceSize (U := U) := by
  classical
  refine le_trans ?_ (probEvent_saltedSharedRaw_terminalBad_le_total
    (T_H := T_H) (T_P := T_P) oSpecImpl
    (implG (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) oSpecImpl g)
    (implG_unit oSpecImpl g) V P t hBound)
  have hres : saltedTraceResidual (StmtIn := StmtIn) (StmtOut := StmtOut)
      (pSpec := pSpec) (U := U) (δ := δ) V P
      = P >>= fun xπ =>
          runForwardVerifierWide (oSpec := oSpec) (StmtOut := StmtOut) δ V xπ.1 xπ.2 := rfl
  rw [eagerSharedG_eq_rawLegs, hres, statefulRawRun_bind]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ (fun pr hpr => ?_)
  rcases pr with ⟨output, stP, privateState⟩
  cases privateState
  cases output with
  | none =>
      have hE : E stP.trace :=
        statefulRawRun_abort_implies_E hRounds oSpecImpl _ P d2sInitState () _ hpr rfl
      simp only [prEvent_pure, hE, ↓reduceIte]
      split_ifs <;> simp
  | some xπ =>
      refine prEvent_bind_le_head _ _ _ _ (fun sh hsh => ?_)
      by_cases hb : flagBad (rawFlag (T_H := T_H) (T_P := T_P) sh)
      · have hE := flagBad_rawFlag_imp_E oSpecImpl hRounds _ _ _ sh hsh hb
        simp only [prEvent_pure, hE, hb, ↓reduceIte, le_refl]
      · simp only [prEvent_pure, hb, ↓reduceIte, zero_le]

/-- **The first-bad bound at a fixed table `g`**: the flag is bad with probability at most
`T²/|Σ|^c`. -/
theorem prEvent_eagerSharedG_bad_le (hRounds : NondegenerateRounds pSpec)
    (tₕ tₚ tₚᵢ : ℕ) (hBound : IsProverQueryBound P tₕ tₚ tₚᵢ)
    (g : QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id) :
    Pr{let z ← eagerSharedG (T_H := T_H) (T_P := T_P) (StmtOut := StmtOut) oSpecImpl V P g}[
        flagBad (StmtIn := StmtIn) (U := U) z]
      ≤ ((hybridQueryBudget tₕ tₚ tₚᵢ (L_totalRateBlocks (U := U) δ pSpec) *
          hybridQueryBudget tₕ tₚ tₚᵢ (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞)
          / capacitySpaceSize (U := U) := by
  simpa only [hybridQueryBudget, Nat.zero_add, Nat.add_zero, Nat.add_assoc,
    Nat.add_left_comm, Nat.add_comm] using
    prEvent_eagerSharedG_bad_le_total oSpecImpl V P hRounds (tₕ + tₚ + tₚᵢ)
      (Hyb0Hyb1.isQueryBoundP_dsQuery_of_isProverQueryBound P hBound) g

/-- `T²/|Σ|^c` as an `ENNReal.ofReal`. -/
lemma sqDivCapacity_eq_ofReal (m : ℕ) :
    ((m * m : ℕ) : ℝ≥0∞) / capacitySpaceSize (U := U)
      = ENNReal.ofReal ((m : ℝ) ^ 2 / ((Fintype.card U : ℕ) : ℝ) ^ (SpongeSize.C U)) := by
  have hcard : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨0⟩
  have hc : (0 : ℝ) < ((Fintype.card U : ℕ) : ℝ) := by exact_mod_cast hcard
  have hpos : (0 : ℝ) < ((Fintype.card U : ℕ) : ℝ) ^ (SpongeSize.C U) := by positivity
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_pow (le_of_lt hc),
    ENNReal.ofReal_natCast,
    show ((m : ℝ)) ^ 2 = ((m * m : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]

end SharedBad

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal
namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Native
open DuplexSpongeFS DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.TraceTransform DuplexSpongeFS.Backtrack
open DuplexSpongeFS.KeyLemma.Hyb0Hyb1
noncomputable section
variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} [VCVCompatible StmtIn]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
local instance instSampleableUCanonicalBad : SampleableType U :=
  (SampleableType.ofFintype _)
local notation "GSpec" => gSpec (U := U) StmtIn pSpec δ
local notation "Wide" => oSpec + D2SVerifierMessagePlusUnitOracle (U := U) GSpec
local notation "Source" => oSpec + duplexSpongeOracle StmtIn U
local notation "QS" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Memo" => QS × PUnit
local notation "Cache" => QueryCache GSpec
local notation "Entry" => SourceTag × Sigma (oSpec + GSpec)
local notation "CS" => State Memo Cache Entry
local notation "NARG" => DSFSTypedNARGString pSpec U δ

/-- Forget the raw abort witness, keeping the live native state. -/
def rawOption {A : Type} (r : Option A × QS × Unit) : Option (A × Memo) :=
  r.1.map (fun a => (a, (r.2.1, ⟨⟩)))

/-- The native source and the raw source are the same oracle-query tree after erasing the abort
witness. -/
lemma sourceRun_eq_raw {A : Type} (P : OracleComp Source A) (st : QS) :
    sourceRun P (st, ⟨⟩) = rawOption <$> rawSyntacticRun P st := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure a => rfl
  | query_bind q next ih =>
    change sourceRun (OracleComp.queryBind q next) (st, ⟨⟩) =
      rawOption <$> rawSyntacticRun (OracleComp.queryBind q next) st
    cases q with
    | inl q =>
      rw [rawSyntacticRun_ambientBind, map_bind,
        show OracleComp.queryBind (.inl q) next =
          (liftM (OracleSpec.query (spec := Source) (.inl q)) >>= next) from rfl]
      simp only [sourceRun, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, OptionT.run_bind, source_ambient, Option.elimM, bind_assoc,
        pure_bind, Option.elim_some]
      apply bind_congr
      intro a
      exact ih a st
    | inr q =>
      rw [rawSyntacticRun_queryBind, map_bind,
        show OracleComp.queryBind (.inr q) next =
          (liftM (OracleSpec.query (spec := Source) (.inr q)) >>= next) from rfl]
      simp only [sourceRun, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, OptionT.run_bind, source_ds, Option.elimM, bind_assoc,
        map_eq_bind_pure_comp]
      apply bind_congr
      intro z
      cases z with
      | none => simp [rawOption]
      | some z =>
        simpa only [sourceRun, Function.comp_apply, Option.map_some, pure_bind,
          Option.elim_some, map_eq_bind_pure_comp] using ih z.1 z.2

open OracleComp.ProgramLogic.Relational

/-- The terminal trace flag of the prover-then-verifier source execution. -/
def nativeFlagSource (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) : OracleComp Wide (DSTraceFlag StmtIn U) := do
  let pr ← sourceRun (T_H := T_H) (T_P := T_P) P (default, ⟨⟩)
  match pr with
  | none => pure none
  | some pair => do
    let vr ← sourceRun (T_H := T_H) (T_P := T_P)
      (runForwardVerifierWide δ V pair.1.1 pair.1.2) pair.2
    pure (vr.map (fun z => z.2.1.trace))

/-- The native flag computation is the raw flag computation. -/
lemma nativeFlagSource_eq_raw (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    nativeFlagSource (T_H := T_H) (T_P := T_P) V P =
      eagerSharedSyntactic (T_H := T_H) (T_P := T_P) V P := by
  rw [nativeFlagSource, sourceRun_eq_raw, bind_map_left, eagerSharedSyntactic]
  apply bind_congr
  intro r
  cases h : r.1 with
  | none => simp only [rawOption, h, Option.map_none]
  | some pair =>
    simp only [rawOption, h, Option.map_some]
    rw [sourceRun_eq_raw, bind_map_left]
    apply bind_congr
    intro vr
    simp [rawOption, rawFlag, Function.comp_def]

omit [VCVCompatible StmtIn] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] in
private lemma simulateQ_bind_eq_logged {A B : Type} (impl : QueryImpl Wide (StateT Cache ProbComp))
    (P : OracleComp Wide A) (f : A → OracleComp Wide B) (c : Cache) :
    (simulateQ impl (P >>= f)).run c =
      loggedRun impl c P >>= fun r => (simulateQ impl (f r.1.1)).run r.2 := by
  rw [simulateQ_bind, StateT.run_bind, ← loggedRun_fst impl P c, bind_map_left]
  rfl

/-- The observer's flag is the raw flag computation under the verifier-message cache. -/
lemma nativeGame_flag (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    (fun r => r.2.live.map (fun memo => memo.1.trace)) <$>
      nativeGame (T_H := T_H) (T_P := T_P) impl V P =
      (simulateQ (hybVerifierMessageCacheImpl (U := U) impl)
        (eagerSharedSyntactic (T_H := T_H) (T_P := T_P) V P)).run' ∅ := by
  rw [← nativeFlagSource_eq_raw V P, StateT.run'_eq, nativeFlagSource,
    simulateQ_bind_eq_logged, nativeGame, map_bind, map_bind]
  apply bind_congr
  intro pr
  cases hp : pr.1.1 with
  | none => simp [hp, finish, simulateQ_pure]
  | some pair =>
    rw [simulateQ_bind_eq_logged, map_bind, map_bind]
    apply bind_congr
    intro vr
    simp [finish, simulateQ_pure, Function.comp_def]

/-- The terminal flag interpreted under the verifier-message cache. -/
def canonicalFlagged (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    ProbComp (DSTraceFlag StmtIn U) :=
  (simulateQ (hybVerifierMessageCacheImpl (U := U) impl)
    (eagerSharedSyntactic (T_H := T_H) (T_P := T_P) V P)).run' ∅

/-- Lazy caching and an eagerly sampled table give the same flag law. -/
lemma evalDist_canonicalFlagged_eq_bind_G (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    (letI : MeasurableSpace (DSTraceFlag StmtIn U) := ⊤;
    𝒟[canonicalFlagged (T_H := T_H) (T_P := T_P) impl V P] = 𝒟[do
      let g ← D_Sigma.sample (instSampleable := instSampleableTypeEncodedVerifierMessageOracle)
        (U := U) StmtIn pSpec δ
      eagerSharedG (T_H := T_H) (T_P := T_P) impl V P g]) := by
  let : MeasurableSpace (DSTraceFlag StmtIn U) := ⊤
  rw [canonicalFlagged, ← evalDist_hybVerifierMessageInit_bind_run'_eq_cacheImpl (U := U) impl]
  refine congrArg _ (bind_congr fun g => ?_)
  rw [StateT.run'_eq, simulateQ_readOnly_run _ _
    (hybVerifierMessageImpl_run_readOnly (instSampleable := (SampleableType.ofFintype _))
      (U := U) impl)]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, bind_pure]
  rfl

/-- The observer's bad event has the probability of the raw flag's bad event. -/
lemma prEvent_observerBad_eq_flagged (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    Pr{let r ← observerGame (T_H := T_H) (T_P := T_P) impl V P}[canonicalBad r.2] =
      Pr{let f ← canonicalFlagged (T_H := T_H) (T_P := T_P) impl V P}[flagBad f] := by
  rw [prEvent_of_evalDist_eq (observerGame_eq_nativeGame impl V P)]
  have event : ∀ (r : Option (StmtIn × Option StmtOut × NARG × List Entry) × CS),
      canonicalBad r.2 ↔
      flagBad (r.2.live.map (fun memo => memo.1.trace)) := by
    intro r
    cases h : r.2.live <;> simp [canonicalBad, flagBad, badOfOptionTrace, h]
  rw [prEvent_congr _ _ _ event, ← prEvent_map, nativeGame_flag]
  rfl

variable [∀ i, VCVCompatible (pSpec.Challenge i)]

/-- **The first-bad bound** `Pr[E] ≤ T²/|Σ|^c` for the canonical observer, with separate
prover query budgets. -/
theorem prEvent_observerBad_le_raw (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (hnd : NondegenerateRounds pSpec) (tₕ tₚ tₚᵢ : ℕ)
    (hBound : IsProverQueryBound P tₕ tₚ tₚᵢ) :
    Pr{let r ← observerGame (T_H := T_H) (T_P := T_P) impl V P}[canonicalBad r.2] ≤
      ((hybridQueryBudget tₕ tₚ tₚᵢ (L_totalRateBlocks (U := U) δ pSpec) *
        hybridQueryBudget tₕ tₚ tₚᵢ (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞) /
        BadEventDS.capacitySpaceSize (U := U) := by
  rw [prEvent_observerBad_eq_flagged, prEvent_of_evalDist_eq
    (evalDist_canonicalFlagged_eq_bind_G impl V P)]
  exact prEvent_bind_le_of_forall_le _ _ _ (fun g =>
    prEvent_eagerSharedG_bad_le impl V P hnd tₕ tₚ tₚᵢ hBound g)

/-- The same bound with one combined prover budget; ambient queries are not counted. -/
theorem prEvent_observerBad_le_raw_total (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (hnd : NondegenerateRounds pSpec) (t : ℕ)
    (hBound : IsQueryBoundP P
      (DuplexSpongeFS.KeyLemma.Hyb0Hyb1.isProverDSQuery
        (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t) :
    Pr{let r ← observerGame (T_H := T_H) (T_P := T_P) impl V P}[canonicalBad r.2] ≤
      ((hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) *
        hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞) /
        BadEventDS.capacitySpaceSize (U := U) := by
  rw [prEvent_observerBad_eq_flagged, prEvent_of_evalDist_eq
    (evalDist_canonicalFlagged_eq_bind_G impl V P)]
  exact prEvent_bind_le_of_forall_le _ _ _ (fun g =>
    prEvent_eagerSharedG_bad_le_total impl V P hnd t hBound g)

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Native
