/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.LazySampling
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.StatefulBadStep
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.LoggedRawBridge
import all Init.Control.State

/-!
# Raw first-bad bounds for the two Claim 5.22 verifier message handlers

Both handlers retain the verifier message cache across queries. Only their fresh verifier message
distribution differs; their auxiliary capacity draws are the same uniform distribution.
The raw interpreter is related to the public stack by an exact result-and-cache marginal.
This transports the bad-trace estimate to successful public executions; it does not yet
bound the statistical distance of the complete logged hybrid outputs.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ}
  [VCVCompatible StmtIn] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  {ι : Type} {oSpec : OracleSpec ι}

noncomputable local instance verifierMessageRawSampleable : SampleableType U :=
  (SampleableType.ofFintype _)
local notation "RawSpec" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "Cache" => OracleSpec.QueryCache (gSpec (U := U) StmtIn pSpec δ)

/-- Restrict the actual lazy handler to the raw oracle wrapper's verifier message and auxiliary
slots. -/
noncomputable def verifierMessageCacheRawImpl (fiber : Bool) (ambient : QueryImpl oSpec ProbComp) :
    QueryImpl RawSpec (StateT Cache ProbComp) :=
  ⟨fun q => if fiber then hybFiberCacheImpl ambient (.inr q)
    else hybVerifierMessageCacheImpl ambient (.inr q)⟩

noncomputable def verifierMessageRawAuxAnswers : QueryImpl RawSpec ProbComp := ⟨fun
  | .inl q => pure (Vector.replicate (verifierMessageSize (pSpec := pSpec) q.1) 0)
  | .inr (.inl _) => $ᵗ U
  | .inr (.inr k) => query (spec := unifSpec) k⟩

omit [SpongeSize U] [VCVCompatible StmtIn]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Both verifier message laws leave the cache unchanged on auxiliary queries. -/
theorem verifierMessageCacheRawImpl_aux (fiber : Bool) (ambient : QueryImpl oSpec ProbComp)
    (q : (RawSpec).Domain) (hq : ¬ isD2SCodecRequest q) (cache : Cache) :
    (verifierMessageCacheRawImpl fiber ambient q).run cache =
      (fun a => (a, cache)) <$> verifierMessageRawAuxAnswers q := by
  rcases q with q | u | k
  · exact False.elim (hq trivial)
  · cases fiber <;>
      simp [verifierMessageCacheRawImpl, verifierMessageRawAuxAnswers, hybFiberCacheImpl,
        hybVerifierMessageCacheImpl, d2sUnitSampleImpl, StateT.run_lift,
        map_eq_bind_pure_comp, Function.comp_def, -bind_pure_comp]
  · cases fiber <;>
      simp [verifierMessageCacheRawImpl, verifierMessageRawAuxAnswers, hybFiberCacheImpl,
        hybVerifierMessageCacheImpl, StateT.run_lift,
        map_eq_bind_pure_comp, Function.comp_def, -bind_pure_comp]

/-- A codec request whose answer is absent from the inherited verifier message cache. -/
def isFreshCodecRequest (cache : Cache) : (RawSpec).Domain → Prop
  | .inl key => cache key = none
  | .inr _ => False

instance (cache : Cache) : DecidablePred (isFreshCodecRequest cache)
  | .inl key => inferInstanceAs (Decidable (cache key = none))
  | .inr _ => isFalse id

omit [SpongeSize U] [VCVCompatible StmtIn]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Without a fresh key, both handlers preserve the inherited cache and use the same
answer law. This includes any number of repeated codec requests. -/
theorem verifierMessageCacheRawImpl_cached
    (fiber : Bool) (ambient : QueryImpl oSpec ProbComp) (cache : Cache)
    (q : (RawSpec).Domain) (hq : ¬ isFreshCodecRequest cache q) :
    (verifierMessageCacheRawImpl fiber ambient q).run cache =
      (fun a => (a, cache)) <$> (Prod.fst <$>
        (verifierMessageCacheRawImpl false ambient q).run cache) := by
  cases q with
  | inl key =>
    cases hc : cache key with
    | none => exact False.elim (hq hc)
    | some answer =>
      cases fiber <;> simp [verifierMessageCacheRawImpl, hybFiberCacheImpl,
        hybVerifierMessageCacheImpl, hc, StateT.run_bind, StateT.run_get, StateT.run_pure]
  | inr q =>
    rw [verifierMessageCacheRawImpl_aux fiber ambient _ (by simp [isD2SCodecRequest]),
      verifierMessageCacheRawImpl_aux false ambient _ (by simp [isD2SCodecRequest])]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- A recognized boundary whose codec key is already cached incurs no fresh-key request. -/
theorem d2sQueryStep_cachedBoundary_fresh_bound_zero
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (state : CanonicalSpongeState U)
    (qs : D2SQueryState StmtIn pSpec U δ T_H T_P)
    (out : Backtrack.BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hb : Backtrack.backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv state
      (qs.trace.length + 1) = .some out)
    (hi : d2sInCodecImagePredicate (U := U) out = true) (cache : Cache)
    (hk : cache ⟨out.roundIdx, (out.stmt, out.salt, out.encodedProverMessages)⟩ ≠ none) :
    IsQueryBoundP (((d2sQueryStep (dsPermQuery state)).run qs).run)
      (isFreshCodecRequest cache) 0 := by
  apply d2sQueryStep_some_codec_bound_zero_off_key state qs out hb hi
  · intro t ht
    cases t with
    | inl key => trivial
    | inr q => exact ht.elim
  · exact hk

omit [SpongeSize U] [VCVCompatible StmtIn]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Repeating already cached keys is free even for the complete logged computation.
The equality preserves the final cache as well as the value and query log. -/
theorem verifierMessageCacheRaw_logged_eq_of_no_fresh {α : Type}
    (ambient : QueryImpl oSpec ProbComp) (cache : Cache) (X : OracleComp RawSpec α)
    (hX : IsQueryBoundP X (isFreshCodecRequest cache) 0) :
    (simulateQ (verifierMessageCacheRawImpl false ambient)
        ((simulateQ loggingOracle X).run)).run cache =
      (simulateQ (verifierMessageCacheRawImpl true ambient)
        ((simulateQ loggingOracle X).run)).run cache := by
  have hlog : IsQueryBoundP ((simulateQ loggingOracle X).run) (isFreshCodecRequest cache) 0 :=
    (isQueryBoundP_iff_of_map_eq (loggingOracle.fst_map_run_simulateQ X)).mpr hX
  rw [simulateQ_run_eq_map_of_fixed_state _
      (⟨fun q => Prod.fst <$> (verifierMessageCacheRawImpl false ambient q).run cache⟩)
      (isFreshCodecRequest cache) cache
      (verifierMessageCacheRawImpl_cached false ambient cache) _ hlog,
    simulateQ_run_eq_map_of_fixed_state _
      (⟨fun q => Prod.fst <$> (verifierMessageCacheRawImpl false ambient q).run cache⟩)
      (isFreshCodecRequest cache) cache
      (verifierMessageCacheRawImpl_cached true ambient cache) _ hlog]

omit [SpongeSize U] [VCVCompatible StmtIn]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Computations with no codec requests have identical logged laws under both cache
handlers. The equality retains the final cache, not just the returned value. -/
theorem verifierMessageCacheRaw_logged_eq_of_zero {α : Type}
    (ambient : QueryImpl oSpec ProbComp) (X : OracleComp RawSpec α)
    (hX : IsQueryBoundP X isD2SCodecRequest 0) (cache : Cache) :
    (simulateQ (verifierMessageCacheRawImpl false ambient)
        ((simulateQ loggingOracle X).run)).run cache =
      (simulateQ (verifierMessageCacheRawImpl true ambient)
        ((simulateQ loggingOracle X).run)).run cache := by
  have hlog : IsQueryBoundP ((simulateQ loggingOracle X).run) isD2SCodecRequest 0 :=
    (isQueryBoundP_iff_of_map_eq (loggingOracle.fst_map_run_simulateQ X)).mpr hX
  rw [simulateQ_run_eq_map_of_zero_changes _ verifierMessageRawAuxAnswers isD2SCodecRequest
      (verifierMessageCacheRawImpl_aux false ambient) _ hlog,
    simulateQ_run_eq_map_of_zero_changes _ verifierMessageRawAuxAnswers isD2SCodecRequest
      (verifierMessageCacheRawImpl_aux true ambient) _ hlog]

omit [VCVCompatible StmtIn] in
/-- The same quadratic first-bad estimate holds for either stateful verifier message law. -/
theorem probEvent_verifierMessageCacheRawRun_terminalBad_le
    {T_H T_P α : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (fiber : Bool) (ambient : QueryImpl oSpec ProbComp)
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    {p : (oSpec + duplexSpongeOracle StmtIn U).Domain → Prop} [DecidablePred p]
    (hp : ∀ q, p (.inr q)) (fuel : ℕ)
    (observer : D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (cache : Cache) (j : ℕ)
    (hlen : (getBaseTrace observer.normal.state.trace).length ≤ j)
    (hbound : IsQueryBoundP P p fuel) :
    Pr{let r ← statefulRawRun ambient (verifierMessageCacheRawImpl fiber ambient) P
                observer.normal.state cache}[BadEventDS.E r.2.1.trace] ≤
      ((fuel * (2 * j + fuel) : ℕ) : ℝ≥0∞) / BadEventDS.capacitySpaceSize (U := U) := by
  apply probEvent_statefulRawRun_terminalBad_le ambient _ verifierMessageRawAuxAnswers
    (verifierMessageCacheRawImpl_aux fiber ambient) _ P hp fuel observer cache j hlen hbound
  intro c
  exact verifierMessageCacheRawImpl_aux fiber ambient _ (by simp [isD2SCodecRequest]) c

/-- The auxiliary part of the H1 bridge is a pure passthrough. -/
noncomputable def hyb1RawAuxImpl :
    QueryImpl ((Unit →ₒ U) + unifSpec) (StateT PUnit (OptionT (OracleComp RawSpec))) :=
  ⟨fun q => query (spec := RawSpec) (.inr q)⟩

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- The H1 bridge adds only a trivial memo and a successful outer option; it does
not change the raw computation or introduce a further abort. -/
theorem simulateQ_hyb1Bridge_run {α : Type} (X : OracleComp RawSpec α) (u : PUnit) :
    ((simulateQ (show QueryImpl RawSpec (StateT PUnit (OptionT (OracleComp RawSpec))) from
      hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) +
        hyb1RawAuxImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) X).run u).run =
      (fun a => some (a, u)) <$> X := by
  induction X using OracleComp.inductionOn generalizing u with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [simulateQ_bind, StateT.run_bind, OptionT.run_bind, simulateQ_spec_query]
    have hq : (((show QueryImpl RawSpec (StateT PUnit (OptionT (OracleComp RawSpec))) from
        hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) +
          hyb1RawAuxImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) q).run u).run =
        (query (spec := RawSpec) q >>= fun a => pure (some (a, u))) := by
      cases q <;> rfl
    rw [hq]
    simp only [Option.elimM, bind_assoc, pure_bind, Option.elim_some, ih, map_bind]
    rfl

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- The H1 public DS step is exactly the raw step with a trivial memo attached.
The raw step's own abort remains an abort on both sides. -/
theorem d2sQueryImpl_hyb1_eq_raw
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (state : D2SQueryState StmtIn pSpec U δ T_H T_P) (u : PUnit) :
    (((d2sQueryImpl
      (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
      (hyb1RawAuxImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) q).run
      state).run u).run =
      (fun result => result.map (fun pair => (pair, u))) <$>
        (((d2sQueryStep q).run state).run) := by
  rw [d2sQueryImpl_run]
  unfold d2sQueryImplRunRhs
  rw [StateT.run_bind, OptionT.run_bind, simulateQ_hyb1Bridge_run]
  simp only [Option.elimM, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
    Option.elim_some]
  apply bind_congr
  intro result
  cases result <;> rfl

/-- The wide Claim 5.22 handler, with either uniform or fiber fresh-cache draws. -/
noncomputable def verifierMessageCacheWideImpl (fiber : Bool) (ambient : QueryImpl oSpec ProbComp) :
    QueryImpl (oSpec + RawSpec) (StateT Cache ProbComp) :=
  if fiber then hybFiberCacheImpl ambient else hybVerifierMessageCacheImpl ambient

omit [SpongeSize U] [VCVCompatible StmtIn]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Injecting raw queries into the wide handler preserves their exact stateful law. -/
theorem simulateQ_verifierMessageCacheWide_lift (fiber : Bool) (ambient : QueryImpl oSpec ProbComp)
    {α : Type} (X : OracleComp RawSpec α) :
    simulateQ (verifierMessageCacheWideImpl fiber ambient) (liftComp X (oSpec + RawSpec)) =
      simulateQ (verifierMessageCacheRawImpl fiber ambient) X := by
  apply QueryImpl.simulateQ_liftComp_right_eq_of_apply
  intro q
  cases fiber <;> rfl

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- The actual wide H1 dispatcher on a DS query is a lifted raw step. -/
theorem d2fOuterImpl_hyb1_inr_eq_raw
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (state : D2SQueryState StmtIn pSpec U δ T_H T_P) (u : PUnit) :
    ((((d2fOuterImpl (oSpec := oSpec)
      (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
      (.inr q)).run state).run u).run) =
      liftComp ((fun result => result.map (fun pair => (pair, u))) <$>
        (((d2sQueryStep q).run state).run)) (oSpec + RawSpec) := by
  change liftComp
    ((((d2sQueryImpl
      (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
      (hyb1RawAuxImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) q).run
      state).run u).run) (oSpec + RawSpec) = _
  rw [d2sQueryImpl_hyb1_eq_raw]

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] in
/-- Ambient queries preserve the oracle-wrapper state and verifier message cache in both cache
laws. -/
theorem hyb1StackStep_ambient_eq
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (fiber : Bool) (ambient : QueryImpl oSpec ProbComp) (q : oSpec.Domain)
    (state : D2SQueryState StmtIn pSpec U δ T_H T_P) (u : PUnit) (cache : Cache) :
    hyb3StackStep (T_H := T_H) (T_P := T_P) (verifierMessageCacheWideImpl fiber ambient)
      (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
      (.inl q) state u cache =
      (fun a => ((some ((a, state), u), [⟨Sum.inl q, a⟩]), cache)) <$> ambient q := by
  have hstep : (((d2fOuterImpl (T_H := T_H) (T_P := T_P) (oSpec := oSpec)
      (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) (.inl q)).run
        state).run u).run =
      (liftM (OracleSpec.query (spec := oSpec + RawSpec) (Sum.inl q)) : OracleComp _ _) >>=
        fun r => pure (some ((r, state), u)) := rfl
  rw [hyb3StackStep, hstep]
  simp [simulateQ_query, loggingOracle, StateT.run_bind,
    map_eq_bind_pure_comp, Function.comp_def, -bind_pure_comp]
  cases fiber <;> simp [verifierMessageCacheWideImpl, hybFiberCacheImpl,
    hybVerifierMessageCacheImpl, StateT.run_lift]

end DuplexSpongeFS.KeyLemma
