/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyCachePop

/-!
# Freezing a handler within a single state-changing query

These distributional equalities forget only the final private state. They do not
permit resetting private state between successive D2S queries.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma

/-- A computation restricted to queries that preserve one fixed state can be interpreted
by their answer laws at that state. Preservation is not required at unrelated states. -/
theorem simulateQ_run_eq_map_of_fixed_state
    {ι S α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT S ProbComp)) (answers : QueryImpl spec ProbComp)
    (forbidden : ι → Prop) [DecidablePred forbidden] (s : S)
    (hfree : ∀ q, ¬ forbidden q → (impl q).run s = (fun a => (a, s)) <$> answers q)
    (P : OracleComp spec α) (hP : IsQueryBoundP P forbidden 0) :
    (simulateQ impl P).run s = (fun a => (a, s)) <$> simulateQ answers P := by
  induction P using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hP
    have hn : ¬ forbidden q := hP.1.resolve_right (by omega)
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hfree q hn,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    apply bind_congr
    intro a
    simpa only [map_eq_bind_pure_comp] using
      ih a (by simpa only [ite_eq_right hn] using hP.2 a)

/-- If no state-changing query is made, a stateful interpreter is exactly the
fixed answer handler together with the unchanged initial state. -/
theorem simulateQ_run_eq_map_of_zero_changes
    {ι S α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT S ProbComp)) (answers : QueryImpl spec ProbComp)
    (changes : ι → Prop) [DecidablePred changes]
    (hfree : ∀ q, ¬ changes q → ∀ s, (impl q).run s = (fun a => (a, s)) <$> answers q)
    (P : OracleComp spec α) (hP : IsQueryBoundP P changes 0) (s : S) :
    (simulateQ impl P).run s = (fun a => (a, s)) <$> simulateQ answers P := by
  exact simulateQ_run_eq_map_of_fixed_state impl answers changes s
    (fun q hq => hfree q hq s) P hP

/-- Implementations may differ on forbidden queries when the program never makes them. -/
theorem simulateQ_eq_of_forbidden_zero
    {ι α : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl₁ impl₂ : QueryImpl spec m) (forbidden : ι → Prop) [DecidablePred forbidden]
    (heq : ∀ q, ¬ forbidden q → impl₁ q = impl₂ q)
    (P : OracleComp spec α) (hP : IsQueryBoundP P forbidden 0) :
    simulateQ impl₁ P = simulateQ impl₂ P := by
  induction P using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hP
    have hn : ¬ forbidden q := hP.1.resolve_right (by omega)
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query, heq q hn]
    exact bind_congr (fun a => ih a (by simpa only [ite_eq_right hn] using hP.2 a))

/-- With at most one state-changing request, freezing the handler at the initial
state preserves the entire answer distribution. The final state need not be preserved. -/
theorem simulateQ_run_fst_eq_frozen_of_one_change
    {ι S α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT S ProbComp)) (answers : QueryImpl spec ProbComp)
    (changes : ι → Prop) [DecidablePred changes]
    (hfree : ∀ q, ¬ changes q → ∀ s, (impl q).run s = (fun a => (a, s)) <$> answers q)
    (P : OracleComp spec α) (hP : IsQueryBoundP P changes 1) (s : S) :
    Prod.fst <$> (simulateQ impl P).run s =
      simulateQ ⟨fun q => Prod.fst <$> (impl q).run s⟩ P := by
  have hfrozen : ∀ q, ¬ changes q → ∀ t,
      (impl q).run t = (fun a => (a, t)) <$> (Prod.fst <$> (impl q).run s) := by
    intro q hn t
    simp only [hfree q hn, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
      pure_bind, bind_pure]
  induction P using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hP
    by_cases hc : changes q
    · have hz : ∀ a, IsQueryBoundP (cont a) changes 0 := by
        intro a
        simpa only [ite_eq_left hc, Nat.sub_self] using hP.2 a
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      apply bind_congr
      intro pair
      rw [simulateQ_run_eq_map_of_zero_changes impl
        ⟨fun q => Prod.fst <$> (impl q).run s⟩ changes hfrozen (cont pair.1) (hz pair.1)]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
        bind_pure]
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hfree q hc,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      apply bind_congr
      intro a
      simpa only [map_eq_bind_pure_comp] using
      ih a (by simpa only [ite_eq_right hc] using hP.2 a)

section D2S
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.Backtrack
variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ}

/-- Exactly the codec-source requests; unit and finite-uniform draws are not counted. -/
def isD2SCodecRequest :
    (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)).Domain → Prop
  | .inl _ => True
  | .inr _ => False

instance : DecidablePred (isD2SCodecRequest (StmtIn := StmtIn) (pSpec := pSpec)
    (U := U) (δ := δ))
  | .inl _ => isTrue trivial
  | .inr _ => isFalse id

omit [SpongeSize U] in
/-- Unit-vector sampling never calls the codec source. -/
theorem d2sSampleVector_codec_bound_zero (m : ℕ) :
    IsQueryBoundP (d2sSampleVector (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) m)
      isD2SCodecRequest 0 := by
  rw [d2sSampleVector_eq_d2sIidVector]
  induction m with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ m ih =>
    change IsQueryBoundP (liftM (OracleSpec.query (Sum.inr (Sum.inl ()))) >>= _)
      isD2SCodecRequest 0
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp [isD2SCodecRequest]), fun u => ?_⟩
    exact isQueryBoundP_bind_zero _ _ ih (fun v => isQueryBoundP_pure _ _ _)

/-- Rate-block padding makes no further codec call after the verifier message is supplied. -/
theorem d2sRateBlocksFromUnitsM_codec_bound_zero (m : ℕ) (units : List U) :
    IsQueryBoundP
      (d2sRateBlocksFromUnitsM (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) m units)
      isD2SCodecRequest 0 := by
  induction m generalizing units with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ m ih =>
    simp only [d2sRateBlocksFromUnitsM]
    split
    · refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_pure _ _ _) (fun _ => ?_)
      exact isQueryBoundP_bind_zero _ _ (ih _) (fun _ => isQueryBoundP_pure _ _ _)
    · refine isQueryBoundP_bind_zero _ _ (d2sSampleVector_codec_bound_zero _) (fun _ => ?_)
      refine isQueryBoundP_bind_zero _ _ (isQueryBoundP_pure _ _ _) (fun _ => ?_)
      exact isQueryBoundP_bind_zero _ _ (ih _) (fun _ => isQueryBoundP_pure _ _ _)

/-- Reshaping a sampled verifier message uses only auxiliary randomness. -/
theorem d2sRateBlocksFromVerifierMessage_codec_bound_zero
    {i : pSpec.ChallengeIdx} (rho : Vector U (verifierMessageSize (pSpec := pSpec) i)) :
    IsQueryBoundP
      (d2sRateBlocksFromVerifierMessage (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) rho)
      isD2SCodecRequest 0 := by
  exact isQueryBoundP_bind_zero _ _ (d2sRateBlocksFromUnitsM_codec_bound_zero _ _)
    (fun _ => isQueryBoundP_pure _ _ _)

variable [DecidableEq StmtIn] [DecidableEq U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  {T_H T_P : Type} [DSTraceStorage.LawfulTraceNablaImpl T_H T_P StmtIn U]
noncomputable local instance frozenStepSampleable : SampleableType U :=
  (SampleableType.ofFintype _)

local macro "finish_codec_bound" : tactic => `(tactic| (
  try simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
    OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, OptionT.run_failure,
    Option.elimM, Option.elim_some,
    bind_assoc, pure_bind, d2sSampleCapacity, d2sSampleState, d2sQueryG]
  repeat first
  | exact isQueryBoundP_pure _ _ _
  | exact d2sSampleVector_codec_bound_zero _
  | exact d2sRateBlocksFromVerifierMessage_codec_bound_zero _
  | (refine isQueryBoundP_bind (n := 0) (m := 1)
      (d2sSampleVector_codec_bound_zero _) (fun _ _ => ?_))
  | (refine isQueryBoundP_bind_zero _ _ (d2sRateBlocksFromVerifierMessage_codec_bound_zero _)
      (fun _ => ?_))
  | (refine isQueryBoundP_bind_zero _ _ (d2sSampleVector_codec_bound_zero _) (fun _ => ?_))
  | (change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) _ _
     rw [isQueryBoundP_query_bind_iff]; refine ⟨Or.inr (by decide), fun _ => ?_⟩)
  | (simp only [isD2SCodecRequest, if_true, Nat.sub_self])
  | split))

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible U] in
/-- Consuming a live rate-only tail makes no verifier message-source request. -/
theorem d2sQueryStep_cache_codec_bound_zero
    (state : CanonicalSpongeState U)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P)
    (tail rest) (hp : popRateOnlyTailByInput st.rateCacheP state = some (tail, rest)) :
    IsQueryBoundP (((d2sQueryStep (Sum.inr (Sum.inl state))).run st).run)
      isD2SCodecRequest 0 := by
  rw [d2sQueryStep_rateOnlyCache state tail rest st hp]
  finish_codec_bound

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible U] in
/-- A non-boundary scan makes no verifier message-source request, including table and cache hits. -/
theorem d2sQueryStep_noResult_codec_bound_zero
    (state : CanonicalSpongeState U)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P)
    (hb : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      st.trace st.trΔ st.h_inv state (st.trace.length + 1) = .noResult) :
    IsQueryBoundP (((d2sQueryStep (Sum.inr (Sum.inl state))).run st).run)
      isD2SCodecRequest 0 := by
  cases hp : popRateOnlyTailByInput st.rateCacheP state with
  | some pair => exact d2sQueryStep_cache_codec_bound_zero state st pair.1 pair.2 hp
  | none =>
    cases hl : DSTraceStorage.TraceTableOps.inlu st.trΔ.p state with
    | none =>
      rw [d2sQueryStep_perm_noResult_fresh_rateOnly state st hb hp hl]
      finish_codec_bound
    | some out =>
      rw [d2sQueryStep_perm_noResult_hit_rateOnly state out st hb hp hl]
      finish_codec_bound

set_option backward.isDefEq.respectTransparency false in
-- Each raw branch is reduced once to its sampling normal form.
omit [VCVCompatible U] in
/-- Hash queries never invoke the codec source, including inherited table hits. -/
theorem d2sQueryStep_hash_codec_bound_zero
    (stmt : StmtIn)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P) :
    IsQueryBoundP (((d2sQueryStep (dsHashQuery stmt)).run st).run) isD2SCodecRequest 0 := by
  cases hl : DSTraceStorage.TraceTableOps.inlu st.trΔ.h stmt with
  | none => rw [d2sQueryStep_hash_miss_rateOnly stmt st hl]; finish_codec_bound
  | some cap => rw [d2sQueryStep_hash_hit_rateOnly stmt cap st hl]; finish_codec_bound

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible U] in
/-- A single raw D2S query invokes the codec source at most once, including table hits. -/
theorem d2sQueryStep_codec_bound_one
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P) :
    IsQueryBoundP (((d2sQueryStep q).run st).run) isD2SCodecRequest 1 := by
  rcases q with stmt | sIn | sOut
  · cases hl : DSTraceStorage.TraceTableOps.inlu st.trΔ.h stmt with
    | none => rw [d2sQueryStep_hash_miss_rateOnly stmt st hl]; finish_codec_bound
    | some cap => rw [d2sQueryStep_hash_hit_rateOnly stmt cap st hl]; finish_codec_bound
  · cases hp : popRateOnlyTailByInput st.rateCacheP sIn with
    | some pair =>
      rcases pair with ⟨tail, rest⟩
      rw [d2sQueryStep_rateOnlyCache sIn tail rest st hp]
      finish_codec_bound
    | none =>
      cases hb : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          st.trace st.trΔ st.h_inv sIn (st.trace.length + 1) with
      | err => rw [d2sQueryStep_perm_err_rateOnly sIn st hb hp]; finish_codec_bound
      | noResult =>
        cases hl : DSTraceStorage.TraceTableOps.inlu st.trΔ.p sIn with
        | none => rw [d2sQueryStep_perm_noResult_fresh_rateOnly sIn st hb hp hl]; finish_codec_bound
        | some out =>
          rw [d2sQueryStep_perm_noResult_hit_rateOnly sIn out st hb hp hl]
          finish_codec_bound
      | some out =>
        cases hi : d2sInCodecImagePredicate (U := U) out with
        | false =>
          cases hl : DSTraceStorage.TraceTableOps.inlu st.trΔ.p sIn with
          | none =>
            rw [d2sQueryStep_perm_some_notImage_fresh_rateOnly sIn out st hb hp hi hl]
            finish_codec_bound
          | some ans =>
            rw [d2sQueryStep_perm_some_notImage_hit_rateOnly sIn ans out st hb hp hi hl]
            finish_codec_bound
        | true =>
          cases hl : DSTraceStorage.TraceTableOps.inlu st.trΔ.p sIn with
          | none =>
            rw [d2sQueryStep_perm_some_miss_rateOnly_run sIn out st hb hp hi hl]
            finish_codec_bound
          | some ans =>
            rw [d2sQueryStep_perm_some_codec_hit_rateOnly sIn ans out st hb hp hi hl]
            finish_codec_bound
  · cases hl : DSTraceStorage.TraceTableOps.outlu st.trΔ.p sOut with
    | none => rw [d2sQueryStep_permInv_miss_rateOnly sOut st hl]; finish_codec_bound
    | some inp => rw [d2sQueryStep_permInv_hit_rateOnly sOut inp st hl]; finish_codec_bound

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible U] in
/-- At a recognized codec boundary, no codec key other than the recovered key can be
queried. This includes inherited table hits and cached tails. -/
theorem d2sQueryStep_some_codec_bound_zero_off_key
    (state : CanonicalSpongeState U)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hb : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      st.trace st.trΔ st.h_inv state (st.trace.length + 1) = .some out)
    (hi : d2sInCodecImagePredicate (U := U) out = true)
    (p : (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)).Domain → Prop)
    [DecidablePred p] (hp : ∀ t, p t → isD2SCodecRequest t)
    (hk : ¬ p (.inl ⟨out.roundIdx, (out.stmt, out.salt, out.encodedProverMessages)⟩)) :
    IsQueryBoundP (((d2sQueryStep (Sum.inr (Sum.inl state))).run st).run) p 0 := by
  cases hc : popRateOnlyTailByInput st.rateCacheP state with
  | some pair =>
    exact IsQueryBoundP.of_imp hp (d2sQueryStep_cache_codec_bound_zero state st pair.1 pair.2 hc)
  | none =>
    cases hl : DSTraceStorage.TraceTableOps.inlu st.trΔ.p state with
    | none =>
      rw [d2sQueryStep_perm_some_miss_rateOnly_run state out st hb hc hi hl]
      unfold d2sQueryG
      change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) p 0
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl hk, fun rho => ?_⟩
      simp only [ite_eq_right hk]
      refine isQueryBoundP_bind_zero _ _
        (IsQueryBoundP.of_imp hp (d2sRateBlocksFromVerifierMessage_codec_bound_zero rho)) ?_
      intro blocks
      split
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_bind_zero _ _
          (IsQueryBoundP.of_imp hp (d2sSampleVector_codec_bound_zero _))
          (fun _ => isQueryBoundP_pure _ _ _)
    | some answer =>
      rw [d2sQueryStep_perm_some_codec_hit_rateOnly state answer out st hb hc hi hl]
      simp only [OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, Option.elimM,
        bind_assoc, pure_bind, Option.elim_some, d2sQueryG]
      change IsQueryBoundP (liftM (OracleSpec.query _) >>= _) p 0
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl hk, fun _ => isQueryBoundP_pure _ _ _⟩

omit [VCVCompatible U] in
/-- Freezing the private codec state is exact for one raw D2S step after projecting
away its final private state; successive steps must still use their updated states. -/
theorem d2sQueryStep_run_fst_eq_frozen
    {S : Type}
    (impl : QueryImpl
      (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
      (StateT S ProbComp))
    (answers : QueryImpl
      (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) ProbComp)
    (hfree : ∀ q, ¬ isD2SCodecRequest q → ∀ s,
      (impl q).run s = (fun a => (a, s)) <$> answers q)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P) (s : S) :
    Prod.fst <$> (simulateQ impl (((d2sQueryStep q).run st).run)).run s =
      simulateQ ⟨fun t => Prod.fst <$> (impl t).run s⟩ (((d2sQueryStep q).run st).run) :=
  simulateQ_run_fst_eq_frozen_of_one_change impl answers isD2SCodecRequest hfree _
    (d2sQueryStep_codec_bound_one q st) s

end D2S
end DuplexSpongeFS.KeyLemma
