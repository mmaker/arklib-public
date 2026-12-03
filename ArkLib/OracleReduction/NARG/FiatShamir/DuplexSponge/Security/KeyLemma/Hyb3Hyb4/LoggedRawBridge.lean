/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.LoggedRun
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.StatefulCodec
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.TerminalObserver
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.GlobalWalkFailure
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GameNormalForms

/-!
# Exact marginals from the logged hybrid to the stateful raw interpreter

Logging is removed only by exact computation equalities. Codec memo state and the
sampled carrier are retained on successful outcomes, and ordinary aborts remain aborts.
-/

@[expose] public section

open OracleComp.ProgramLogic.Relational (loggedRun_fst)
open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {StmtIn U Salt : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ} [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  {ι : Type} {oSpec : OracleSpec ι}

noncomputable local instance loggedRawSampleable : SampleableType U :=
  (SampleableType.ofFintype _)
local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Memo" => D2SAlgoMemo StmtIn U δ Salt pSpec
local notation "Bridge" => d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Exact unlogged marginal of a public hybrid DS query, including the abort case. -/
theorem hyb3StackStep_duplex_eq_total
    (ambient : QueryImpl oSpec ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (qs : QState) (memo : Memo)
      (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :
    (fun z => (z.1.1, z.2)) <$>
      hyb3StackStep (T_H := T_H) (T_P := T_P)
        (hybVerifierMessageImpl (oSpec := oSpec) (U := U) ambient) Bridge
        (Sum.inr q) qs memo kc =
      (fun result => (result.1.map (fun pair => (pair, result.2.1)), result.2.2)) <$>
        (simulateQ (codecStatefulImpl ambient) (((d2sQueryStep q).run qs).run)).run (memo, kc) := by
  rw [rateOnlyHyb3StackStep_inr, rateOnlyBridgeStack, loggedRun_fst,
    simulateQ_hybVerifierMessageImpl_liftComp, d2sQueryImpl_memo_run_eq_total,
    simulateQ_codecStatefulImpl_run]
  simp [map_eq_bind_pure_comp, Function.comp_def, -bind_pure_comp]

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Ambient queries leave both private states untouched. -/
theorem hyb3StackStep_ambient_eq
    (ambient : QueryImpl oSpec ProbComp) (q : oSpec.Domain)
    (qs : QState) (memo : Memo)
      (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :
    hyb3StackStep (T_H := T_H) (T_P := T_P)
      (hybVerifierMessageImpl (oSpec := oSpec) (U := U) ambient) Bridge
      (Sum.inl q) qs memo kc =
    (fun a => ((some ((a, qs), memo), [⟨Sum.inl q, a⟩]), kc)) <$> ambient q := by
  rw [hyb3StackStep_inl]
  change (fun r => ((some ((r.1.1, qs), memo), r.1.2), r.2)) <$>
    wideStack (hybVerifierMessageImpl (oSpec := oSpec) (U := U) ambient)
      (liftM ((oSpec + D2SVerifierMessagePlusUnitOracle
        (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec)).query (Sum.inl q))) kc = _
  rw [wideStack_query, map_bind, hybVerifierMessageImpl_run_inl]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- The logged hybrid and raw interpreter have exactly the same terminal D2S state. -/
theorem hyb3TerminalObserver_terminal_eq_raw
    (ambient : QueryImpl oSpec ProbComp) {α : Type}
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (memo : Memo)
      (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :
    Prod.snd <$> hyb3TerminalObserver ambient P qs memo kc =
      (fun r => r.2.1) <$>
        statefulRawRun ambient (codecStatefulImpl ambient) P qs (memo, kc) := by
  induction P using OracleComp.inductionOn generalizing qs memo kc with
  | pure a => rfl
  | query_bind t cont ih =>
    rw [hyb3TerminalObserver_query_bind, map_bind]
    cases t with
    | inl a =>
      rw [hyb3StackStep_ambient_eq]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
      change (ambient a >>= fun answer =>
        hyb3TerminalObserver ambient (cont answer) qs memo kc >>= fun x => pure x.2) =
        (ambient a >>= fun answer =>
          statefulRawRun ambient (codecStatefulImpl ambient) (cont answer) qs (memo, kc)) >>=
          fun x => pure x.2.1
      rw [bind_assoc]
      refine bind_congr fun answer => ?_
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih answer qs memo kc
    | inr q =>
      let continuation := fun r : Option (((duplexSpongeOracle StmtIn U).Range q ×
          QState) × Memo) × (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) =>
        match r.1 with
        | none => (pure qs : ProbComp QState)
        | some ((a, state), m) =>
          Prod.snd <$> hyb3TerminalObserver ambient (cont a) state m r.2
      trans (hyb3StackStep (T_H := T_H) (T_P := T_P)
        (hybVerifierMessageImpl (oSpec := oSpec) (U := U) ambient) Bridge
        (Sum.inr q) qs memo kc >>= fun z => continuation (z.1.1, z.2))
      · apply bind_congr
        intro z
        cases z.1.1 <;>
          simp [continuation, map_eq_bind_pure_comp, Function.comp_def,
            bind_assoc, -bind_pure_comp]
      rw [← bind_map_left]
      rw [hyb3StackStep_duplex_eq_total]
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
      change (_ >>= _) =
        ((simulateQ (codecStatefulImpl ambient) (((d2sQueryStep q).run qs).run)).run
          (memo, kc) >>= fun result => match result.1 with
          | none => pure (none, qs, result.2)
          | some (a, state) =>
            statefulRawRun ambient (codecStatefulImpl ambient) (cont a) state result.2) >>=
          fun (r : Option α × QState × Memo ×
            (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)) => pure r.2.1
      rw [bind_assoc]
      apply bind_congr
      intro r
      rcases r with ⟨result, m, k⟩
      cases result with
      | none => simp only [pure_bind]; rfl
      | some pair =>
        simpa only [continuation, Option.map_some, map_eq_bind_pure_comp, Function.comp_def]
          using ih pair.1 pair.2 m k

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- The actual logged hybrid inherits the quadratic terminal bad-event bound. -/
theorem probEvent_hyb3TerminalObserver_terminalBad_le
    (ambient : QueryImpl oSpec ProbComp) {α : Type}
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    {p : (oSpec + duplexSpongeOracle StmtIn U).Domain → Prop} [DecidablePred p]
    (hp : ∀ q, p (.inr q)) (fuel : ℕ)
    (observer : D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (memo : Memo) (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) (j : ℕ)
    (hlen : (getBaseTrace observer.normal.state.trace).length ≤ j)
    (hbound : IsQueryBoundP P p fuel) :
    Pr{let z ← hyb3TerminalObserver ambient P observer.normal.state memo kc}[BadEventDS.E
        z.2.trace] ≤
      ((fuel * (2 * j + fuel) : ℕ) : ℝ≥0∞) / BadEventDS.capacitySpaceSize (U := U) := by
  have heq := congrArg
    (fun dist : ProbComp QState => Pr{let qs ← dist}[BadEventDS.E qs.trace])
    (hyb3TerminalObserver_terminal_eq_raw ambient P observer.normal.state memo kc)
  simp only [prEvent_map] at heq
  rw [heq]
  exact probEvent_codecStatefulRawRun_terminalBad_le ambient P hp fuel observer memo kc
    j hlen hbound

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Verifier disagreement is charged to the terminal trace of the combined execution,
including bad histories already produced by the prover. -/
theorem probEvent_prover_walkFailure_le_terminalBad
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :
    Pr{let b ← hyb3Stack (T_H := T_H) (T_P := T_P)
         (hybVerifierMessageImpl (oSpec := oSpec) (U := U) ambient) Bridge
         P default [] kc >>= hyb34WalkFailure (Salt := Salt) ambient}[b = true] ≤
    Pr{let z ← hyb3TerminalObserver ambient (P >>= fun sp => hyb3WalkComp sp.1 sp.2)
         (default : QState) [] kc}[BadEventDS.E z.2.trace] := by
  rw [← hyb3TerminalObserver_fst ambient P, bind_map_left,
    hyb3TerminalObserver_bind]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz => ?_
  have hs : z.1 ∈ support (hyb3Stack (T_H := T_H) (T_P := T_P)
      (hybVerifierMessageImpl (oSpec := oSpec) (U := U) ambient) Bridge
      P default [] kc) := by
    rw [← hyb3TerminalObserver_fst ambient P, support_map]
    exact ⟨z, hz, rfl⟩
  cases he : z.1.1.1 with
  | none =>
    simp only [hyb34WalkFailure, he]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun b hb => ?_) zero_le
    rw [support_pure, Set.mem_singleton_iff] at hb
    simp [hb]
  | some pair =>
    obtain ⟨⟨sp, state⟩, memo⟩ := pair
    have history := (hyb3Stack_success_certificate ambient P (default : QState) [] kc
      z.1 hs sp state memo he).1
    simp only [hyb34WalkFailure, he]
    have hmap : (do
        let q ← hyb3TerminalObserver ambient (hyb3WalkComp sp.1 sp.2) state memo z.1.2
        pure (((q.1.1.1, z.1.1.2 ++ q.1.1.2), q.1.2), q.2)) =
        (fun q => (((q.1.1.1, z.1.1.2 ++ q.1.1.2), q.1.2), q.2)) <$>
          hyb3TerminalObserver ambient (hyb3WalkComp sp.1 sp.2) state memo z.1.2 := by
      simp only [map_eq_bind_pure_comp, Function.comp_def]
    rw [hmap]
    simpa only [hyb34WalkFailure, he, bind_assoc, pure_bind,
      prEvent_map, Function.comp_def, d2sAlgoRepackage, saltedHybImpl,
      decide_eq_true_eq] using
      (probEvent_hyb3Walk_failure_le_terminalBad ambient hnd sp.1 sp.2 state memo
        kc z.1.2 history)

/-- The unconditional verifier failure is bounded by the combined terminal bad event. -/
theorem probEvent_globalWalkFailure_le_terminalBad
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    Pr{let b ← hyb34GlobalWalkFailure (Salt := Salt) (T_H := T_H) (T_P :=
            T_P) ambient P}[b = true] ≤
    Pr{let z ← D_IP_salted.sample (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) >>= fun kc =>
         hyb3TerminalObserver ambient (P >>= fun sp => hyb3WalkComp sp.1 sp.2)
           (default : QState) [] kc}[BadEventDS.E z.2.trace] := by
  change Pr{let b ← D_IP_salted.sample (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) >>= fun
                kc =>
              hyb3Stack (T_H := T_H) (T_P := T_P)
                (hybVerifierMessageImpl (oSpec := oSpec) (U := U) ambient) Bridge
                P default [] kc >>= hyb34WalkFailure (Salt := Salt) ambient}[b = true] ≤ _
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun kc =>
    probEvent_prover_walkFailure_le_terminalBad ambient hnd P kc

omit [SpongeSize U] in
/-- Removing a continuation cannot increase the number of counted queries. -/
private theorem queryBound_prefix {κ α β : Type} {spec : OracleSpec κ}
    (P : OracleComp spec α) (cont : α → OracleComp spec β)
    (p : κ → Prop) [DecidablePred p] (budget : ℕ)
    (h : IsQueryBoundP (P >>= cont) p budget) : IsQueryBoundP P p budget := by
  induction P using OracleComp.inductionOn generalizing budget with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t next ih =>
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨h.1, fun a => ih a _ (h.2 a)⟩

omit [DecidableEq StmtIn] [DecidableEq U] [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- The verifier walk consumes the hash-plus-rate-block budget, before its ambient epilogue. -/
theorem isQueryBoundP_hyb3WalkComp_ds
    {StmtOut : Type} (V : Verifier oSpec StmtIn StmtOut pSpec)
    (stmt : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    IsQueryBoundP (hyb3WalkComp (oSpec := oSpec) stmt π)
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
      (1 + L_totalRateBlocks (U := U) δ pSpec) := by
  have h := Hyb0Hyb1.isQueryBoundP_dsQuery_runForwardVerifierWide V stmt π
  rw [runForwardVerifierWide_eq_ambientWide, ← bind_assoc, ← bind_assoc] at h
  exact queryBound_prefix _ _ _ _ h

omit [DecidableEq StmtIn] [DecidableEq U] [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Combined-query budget version: the prover contributes at most `t` counted calls. -/
theorem isQueryBoundP_prover_hyb3Walk_ds_total
    {StmtOut : Type} (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {t : ℕ}
    (h : IsQueryBoundP P
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t) :
    IsQueryBoundP (P >>= fun sp => hyb3WalkComp sp.1 sp.2)
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
      (Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec)) := by
  refine (isQueryBoundP_bind h
    (fun sp _ => isQueryBoundP_hyb3WalkComp_ds V sp.1 sp.2)).mono ?_
  unfold Hyb0Hyb1.hybridQueryBudget
  omega

/-- Combined-query budget version: the prover contributes at most `t` counted calls. -/
theorem probEvent_globalWalkFailure_le_quadratic_total
    {StmtOut : Type} (ambient : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {t : ℕ}
    (h : IsQueryBoundP P
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t) (hnd :
        NondegenerateRounds pSpec) :
    Pr{let b ← hyb34GlobalWalkFailure (Salt := Salt) (T_H := T_H) (T_P :=
            T_P) ambient P}[b = true] ≤
      ((Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) *
        Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞) /
          BadEventDS.capacitySpaceSize (U := U) := by
  classical
  refine (probEvent_globalWalkFailure_le_terminalBad ambient hnd P).trans ?_
  apply prEvent_bind_le_of_forall_le
  intro kc
  have hb := probEvent_hyb3TerminalObserver_terminalBad_le ambient
    (P >>= fun sp => hyb3WalkComp sp.1 sp.2)
    (p := Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
    (fun _ => trivial) (Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec))
    (D2SRateOnlyObserverState.initial (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) [] kc 0
    (by simpa using Nat.le_of_eq (D2SRateOnlyObserverState.initial_baseTrace_length
      (δ := δ) (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    (isQueryBoundP_prover_hyb3Walk_ds_total V P h)
  simp only [Nat.mul_zero, Nat.zero_add] at hb
  exact hb

/-- Supporting lemma for **[CO25, Claim 5.24]**. The unconditional failure bound for the actual
inherited-state verifier walk. -/
theorem probEvent_globalWalkFailure_le_quadratic
    {StmtOut : Type} (ambient : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) {th tp tpi : ℕ}
    (h : IsProverQueryBound P th tp tpi) (hnd : NondegenerateRounds pSpec) :
    Pr{let b ← hyb34GlobalWalkFailure (Salt := Salt) (T_H := T_H) (T_P :=
            T_P) ambient P}[b = true] ≤
      ((Hyb0Hyb1.hybridQueryBudget th tp tpi (L_totalRateBlocks (U := U) δ pSpec) *
        Hyb0Hyb1.hybridQueryBudget th tp tpi (L_totalRateBlocks (U := U) δ pSpec) : ℕ) : ℝ≥0∞) /
          BadEventDS.capacitySpaceSize (U := U) := by
  simpa only [Hyb0Hyb1.hybridQueryBudget, Nat.zero_add, Nat.add_zero, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using
    probEvent_globalWalkFailure_le_quadratic_total ambient V P
      (Hyb0Hyb1.isQueryBoundP_dsQuery_of_isProverQueryBound P h) hnd

end DuplexSpongeFS.KeyLemma
