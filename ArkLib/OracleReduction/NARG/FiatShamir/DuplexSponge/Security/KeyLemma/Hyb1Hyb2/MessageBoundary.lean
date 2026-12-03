/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.MessageRawBound
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.SimulateQ

/-!
# Fresh-key codec charge at a recognized verifier boundary

The bound retains the raw query log and final verifier message cache. Other codec keys are
excluded by the executable boundary theorem, not by changing the oracle wrapper.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleComp.ProgramLogic.Relational
namespace DuplexSpongeFS.KeyLemma

set_option backward.isDefEq.respectTransparency false in
private theorem logging_lift_right {ι κ α : Type}
    {ambient : OracleSpec ι} {spec : OracleSpec κ} (X : OracleComp spec α) :
    (simulateQ loggingOracle (liftComp X (ambient + spec))).run =
      (fun p => (p.1, QueryLog.inr p.2)) <$>
        liftComp ((simulateQ loggingOracle X).run) (ambient + spec) := by
  induction X using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t cont ih =>
    rw [liftComp_bind]
    change (simulateQ loggingOracle ((liftM (OracleSpec.query (spec := ambient + spec)
      (Sum.inr t)) : OracleComp (ambient + spec) (spec.Range t)) >>=
      fun a => liftComp (cont a) (ambient + spec))).run = _
    rw [run_simulateQ_loggingOracle_query_bind, run_simulateQ_loggingOracle_query_bind,
      liftComp_bind, map_bind]
    change ((query (spec := ambient + spec) (Sum.inr t)) >>= _) =
      ((query (spec := ambient + spec) (Sum.inr t)) >>= _)
    apply bind_congr
    intro a
    rw [ih, liftComp_map]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    rfl

private theorem tvDist_simulateQ_run_le_avoiding
    {ι S α : Type} {spec : OracleSpec ι}
    (impl₁ impl₂ : QueryImpl spec (StateT S ProbComp))
    (charged forbidden : ι → Prop) [DecidablePred charged] [DecidablePred forbidden]
    {ε : ℝ} (hε : 0 ≤ ε)
    (htv : ∀ q, ¬ forbidden q → charged q → ∀ s,
      discreteTVDist ((impl₁ q).run s) ((impl₂ q).run s) ≤ ε)
    (heq : ∀ q, ¬ forbidden q → ¬ charged q → impl₁ q = impl₂ q)
    (X : OracleComp spec α) (hbound : IsQueryBoundP X charged 1)
    (havoid : IsQueryBoundP X forbidden 0) (s : S) :
    discreteTVDist ((simulateQ impl₁ X).run s) ((simulateQ impl₂ X).run s) ≤ ε := by
  let restricted : QueryImpl spec (StateT S ProbComp) :=
    ⟨fun q => if forbidden q then impl₁ q else impl₂ q⟩
  have hrun : simulateQ restricted X = simulateQ impl₂ X :=
    simulateQ_eq_of_forbidden_zero restricted impl₂ forbidden
      (fun q hq => by simp only [restricted, hq, ↓reduceIte]) X havoid
  rw [← hrun]
  have h := discreteTVDist_simulateQ_run_le_queryBound_mul_slack impl₁ restricted hε charged
    (fun q hq s => by
      by_cases hf : forbidden q
      · simp only [restricted, hf, ↓reduceIte, discreteTVDist.self]; exact hε
      · simpa only [restricted, hf, ↓reduceIte] using htv q hf hq s)
    (fun q hq s => by
      by_cases hf : forbidden q
      · simp only [restricted, hf, ↓reduceIte]
      · simp only [restricted, hf, ↓reduceIte, heq q hf hq]) X hbound s
  simpa only [Nat.cast_one, one_mul] using h

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack
variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [codec : Codec pSpec U] {δ : ℕ}
  [VCVCompatible StmtIn] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {ι : Type} {oSpec : OracleSpec ι}

local notation "RawSpec" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "Cache" => OracleSpec.QueryCache (gSpec (U := U) StmtIn pSpec δ)

/-- Codec requests other than a fixed recovered key. -/
def isOtherCodecKey (key : (gSpec (U := U) StmtIn pSpec δ).Domain) : (RawSpec).Domain → Prop
  | .inl t => t ≠ key
  | .inr _ => False

instance (key : (gSpec (U := U) StmtIn pSpec δ).Domain) : DecidablePred (isOtherCodecKey key)
  | .inl t => inferInstanceAs (Decidable (t ≠ key))
  | .inr _ => isFalse id

omit [SpongeSize U] [VCVCompatible StmtIn]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- One allowed codec key costs at most its decoding bias, including the full log and cache. -/
theorem verifierMessageCacheRaw_logged_singleKey_le {α : Type}
    (decoderBias : Codec.DecoderBias codec)
    (ambient : QueryImpl oSpec ProbComp) (key : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (X : OracleComp RawSpec α) (cache : Cache)
    (hbound : IsQueryBoundP X isD2SCodecRequest 1)
    (hkey : IsQueryBoundP X (isOtherCodecKey key) 0) :
    discreteTVDist
      ((simulateQ (verifierMessageCacheRawImpl false ambient)
        ((simulateQ loggingOracle X).run)).run cache)
      ((simulateQ (verifierMessageCacheRawImpl true ambient)
        ((simulateQ loggingOracle X).run)).run cache) ≤
      (decoderBias.bound key.1 : ℝ) := by
  apply tvDist_simulateQ_run_le_avoiding _ _ isD2SCodecRequest (isOtherCodecKey key)
    NNReal.zero_le_coe
  · intro q hq hc c
    cases q with
    | inl t =>
      have ht : t = key := not_ne_iff.mp hq
      subst t
      exact tvDist_run_verifierMessageSlot_cacheImpl_fiberCacheImpl_le ambient decoderBias key c
    | inr q => exact hc.elim
  · intro q _ hc
    cases q with
    | inl t => exact False.elim (hc trivial)
    | inr q => cases q <;> rfl
  · exact (isQueryBoundP_iff_of_map_eq (loggingOracle.fst_map_run_simulateQ X)).mpr hbound
  · exact (isQueryBoundP_iff_of_map_eq (loggingOracle.fst_map_run_simulateQ X)).mpr hkey

omit [VCVCompatible StmtIn] in
/-- A recognized boundary costs its round's bias only if the recovered key is fresh.
The result includes the raw log and final cache, even when the raw step aborts. -/
theorem verifierMessageCacheRaw_logged_boundary_le_fresh
    (decoderBias : Codec.DecoderBias codec)
    (ambient : QueryImpl oSpec ProbComp) (state : CanonicalSpongeState U)
    (qs : D2SQueryState StmtIn pSpec U δ T_H T_P)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hb : backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv state
      (qs.trace.length + 1) = .some out)
    (hi : d2sInCodecImagePredicate (U := U) out = true) (cache : Cache) :
    discreteTVDist
      ((simulateQ (verifierMessageCacheRawImpl false ambient)
        ((simulateQ loggingOracle
          (((d2sQueryStep (dsPermQuery state)).run qs).run)).run)).run cache)
      ((simulateQ (verifierMessageCacheRawImpl true ambient)
        ((simulateQ loggingOracle
          (((d2sQueryStep (dsPermQuery state)).run qs).run)).run)).run cache) ≤
      if (cache ⟨out.roundIdx, (out.stmt, out.salt, out.encodedProverMessages)⟩).isNone
        then (decoderBias.bound out.roundIdx : ℝ) else 0 := by
  cases hc : cache ⟨out.roundIdx, (out.stmt, out.salt, out.encodedProverMessages)⟩ with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    apply verifierMessageCacheRaw_logged_singleKey_le decoderBias ambient
      ⟨out.roundIdx, (out.stmt, out.salt, out.encodedProverMessages)⟩ _ cache
      (d2sQueryStep_codec_bound_one _ qs)
    apply d2sQueryStep_some_codec_bound_zero_off_key state qs out hb hi
    · intro q hq
      cases q with
      | inl key => trivial
      | inr q => exact hq.elim
    · simp only [isOtherCodecKey, ne_eq, not_true_eq_false, not_false_eq_true]
  | some answer =>
    rw [verifierMessageCacheRaw_logged_eq_of_no_fresh ambient cache _
      (d2sQueryStep_cachedBoundary_fresh_bound_zero state qs out hb hi cache
        (by simp only [hc, ne_eq, reduceCtorEq, not_false_eq_true])), discreteTVDist.self]
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, le_refl]

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] in
/-- Exact public step, retaining the entire lifted query log as well as the cache. -/
theorem hyb1StackStep_duplex_eq_raw_logged
    (fiber : Bool) (ambient : QueryImpl oSpec ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (qs : D2SQueryState StmtIn pSpec U δ T_H T_P) (u : PUnit) (cache : Cache) :
    hyb3StackStep (T_H := T_H) (T_P := T_P) (verifierMessageCacheWideImpl fiber ambient)
      (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
      (.inr q) qs u cache =
    (fun r => ((r.1.1.map (fun pair => (pair, u)), QueryLog.inr r.1.2), r.2)) <$>
      (simulateQ (verifierMessageCacheRawImpl fiber ambient)
        ((simulateQ loggingOracle (((d2sQueryStep q).run qs).run)).run)).run cache := by
  rw [hyb3StackStep, d2fOuterImpl_hyb1_inr_eq_raw, logging_lift_right,
    simulateQ_map, StateT.run_map, simulateQ_verifierMessageCacheWide_lift]
  rw [simulateQ_map, WriterT.run_map, simulateQ_map, StateT.run_map]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

end DuplexSpongeFS.KeyLemma
