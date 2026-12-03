/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.ProverQueryBound

/-!
# Lemma 5.1: basic-FS query accounting

This module specializes the generic Claim-5.22 `gSpec`-slot accounting to the concrete,
memoized codec bridge used by `D2SAlgo`.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec
open OracleComp.UniformPreimage DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage

namespace DuplexSpongeFS.KeyLemma

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U]
  [codec : Codec pSpec U] {δ : Nat}
  [DecidableEq StmtIn] [DecidableEq U] [Fintype U]
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [∀ i, Fintype (pSpec.Challenge i)] [∀ i, DecidableEq (pSpec.Challenge i)]
  {Salt : Type} [SaltCodec U δ Salt]

omit [SpongeUnit U] [SpongeSize U] codec [DecidableEq StmtIn] [DecidableEq U] [Fintype U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [∀ i, Fintype (pSpec.Challenge i)] [∀ i, DecidableEq (pSpec.Challenge i)] in
/-- The `unifSpec` branch used to choose a decoder preimage is not a basic-FS verifier message
query. -/
private theorem isQueryBoundP_verifierMessageNarrow_sampleFromList
    {α : Type} (l : List α) (hl : l ≠ []) :
    IsQueryBoundP
      (sampleFromList (U := U)
        (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec) l hl)
      (isVerifierMessageQueryNarrow (U := U)
        (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec)) 0 := by
  unfold sampleFromList
  refine isQueryBoundP_bind (n := 0) (m := 0) ?_ fun _ _ => ?_
  · exact isQueryBoundP_liftM_query' _ fun h =>
      (not_isVerifierMessageQueryNarrow_inr (U := U)
        (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec) _ h).elim
  · exact isQueryBoundP_pure _ _ _

omit [DecidableEq StmtIn] [DecidableEq U] [∀ i, DecidableEq (pSpec.Message i)]
  [∀ i, Fintype (pSpec.Message i)] [SpongeUnit U] [SpongeSize U] in
/-- Sampling a `ψ`-preimage only uses the private `unifSpec` branch. -/
private theorem isQueryBoundP_verifierMessageNarrow_uniformDeserializePreimage
    {i : pSpec.ChallengeIdx} (verifierMessage : pSpec.Challenge i) :
    IsQueryBoundP
      (uniformDeserializePreimage (pSpec := pSpec) (U := U)
        (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec) verifierMessage)
      (isVerifierMessageQueryNarrow (U := U)
        (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec)) 0 := by
  unfold uniformDeserializePreimage
  dsimp
  exact isQueryBoundP_verifierMessageNarrow_sampleFromList
    (pSpec := pSpec) (StmtIn := StmtIn) (U := U) (Salt := Salt) _ _

omit [SpongeUnit U] [SpongeSize U] [DecidableEq StmtIn] [Fintype U]
  [∀ i, DecidableEq (pSpec.Message i)] [∀ i, Fintype (pSpec.Challenge i)]
  [∀ i, DecidableEq (pSpec.Challenge i)] in
/-- The parsing/`f` portion of a codec call contributes exactly one charged query on success,
and none on a malformed prefix. -/
private theorem isQueryBoundP_verifierMessageNarrow_parseAndQueryF
    (roundIdx : pSpec.ChallengeIdx) (stmt : StmtIn) (encodedSalt : Salt)
    (encodedProverMessages : pSpec.EncodedProverMessagesBefore U roundIdx.1.castSucc) :
    IsQueryBoundP
      (d2sCodecBridgeParseAndQueryF (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
        (Salt := Salt) roundIdx stmt encodedSalt encodedProverMessages).run
      (isVerifierMessageQueryNarrow (U := U)
        (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec)) 1 := by
  unfold d2sCodecBridgeParseAndQueryF
  cases hparse : hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
      roundIdx encodedProverMessages with
  | none =>
      simp
  | some messagesBefore =>
      change IsQueryBoundP
        (some <$> query (spec := D2SVerifierMessagePlusUnitOracle (U := U)
          (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
          (.inl ⟨roundIdx, ((stmt, encodedSalt), messagesBefore)⟩)) _ 1
      rw [isQueryBoundP_map_iff]
      exact isQueryBoundP_liftM_query' _ fun _ => Nat.zero_lt_succ _

omit [SpongeSize U] in
/-- Lifting an aborting oracle computation into a state transformer only pairs its successful
answer with the untouched state, hence preserves a query bound. -/
private theorem isQueryBoundP_stateT_lift_optionT
    {κ : Type} {spec : OracleSpec κ} {σ α : Type}
    {p : κ → Prop} [DecidablePred p]
    (z : OptionT (OracleComp spec) α) (s : σ) {n : ℕ}
    (h : IsQueryBoundP z.run p n) :
    IsQueryBoundP (((StateT.lift z : StateT σ (OptionT (OracleComp spec)) α).run s).run) p n := by
  simpa only [StateT.run_lift, bind_pure_comp, OptionT.run_map, isQueryBoundP_map_iff]
    using h

omit [DecidableEq StmtIn] [∀ i, DecidableEq (pSpec.Message i)] [SpongeSize U] in
/-- The non-memoized codec bridge is one basic-FS query plus private preimage sampling. -/
private theorem isQueryBoundP_verifierMessageNarrow_run_d2sCodecBridgeImpl
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain) :
    IsQueryBoundP (((d2sCodecBridgeImpl (U := U) (StmtIn := StmtIn)
      (pSpec := pSpec) (δ := δ) (Salt := Salt) q)).run)
      (isVerifierMessageQueryNarrow (U := U)
        (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec)) 1 := by
  unfold d2sCodecBridgeImpl
  rw [OptionT.run_bind]
  refine isQueryBoundP_bind (n := 1) (m := 0)
    (isQueryBoundP_verifierMessageNarrow_parseAndQueryF
      (U := U) (Salt := Salt) q.1 q.2.1
      (SaltCodec.encode (Salt := Salt) q.2.2.1) q.2.2.2) ?_
  rintro (_ | verifierMessage) _
  · exact isQueryBoundP_pure _ _ _
  · simp only [Option.elim_some]
    refine isQueryBoundP_bind (n := 0) (m := 0)
      (isQueryBoundP_verifierMessageNarrow_uniformDeserializePreimage
        (U := U) (Salt := Salt) verifierMessage) fun _ _ => ?_
    exact isQueryBoundP_pure _ _ _

omit [∀ i, DecidableEq (pSpec.Message i)] [SpongeSize U] in
/-- One invocation of the memoized codec bridge performs at most one basic-FS verifier message
query. The memo hit still performs that query (to preserve Section-5 trace multiplicity); the miss
does the same query followed only by private preimage sampling. -/
theorem isQueryBoundP_verifierMessageNarrow_run_d2sCodecBridgeImplMemo
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (m : D2SAlgoMemo StmtIn U δ Salt pSpec) :
    IsQueryBoundP (((d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn)
      (pSpec := pSpec) (δ := δ) (Salt := Salt) q).run m).run)
      (isVerifierMessageQueryNarrow (U := U)
        (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec)) 1 := by
  classical
  unfold d2sCodecBridgeImplMemo
  refine (isQueryBoundP_stateT_optionT_run_bind (n := 0) (m := 1) ?_ ?_).mono
    (Nat.zero_add _).le
  · exact isQueryBoundP_pure _ _ _
  · intro memo s
    split
    · refine isQueryBoundP_stateT_optionT_run_bind (n := 1) (m := 0) ?_ ?_
      · exact isQueryBoundP_stateT_lift_optionT _ s
          (isQueryBoundP_verifierMessageNarrow_parseAndQueryF
            (U := U) (Salt := Salt) q.1 q.2.1
            (SaltCodec.encode (Salt := Salt) q.2.2.1) q.2.2.2)
      · intro _ _
        exact isQueryBoundP_pure _ _ _
    · refine isQueryBoundP_stateT_optionT_run_bind (n := 1) (m := 0) ?_ ?_
      · exact isQueryBoundP_stateT_lift_optionT _ s
          (isQueryBoundP_verifierMessageNarrow_run_d2sCodecBridgeImpl
            (U := U) (Salt := Salt) q)
      · intro _ _
        simp

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- Supporting lemma for **[CO25, Lemma 5.1]**. The concrete D2S prover transform makes no more
basic-FS verifier message queries than the malicious argument prover made permutation
queries. The two post-processing projections discard private states and re-encode the salt, so
they cannot introduce queries. -/
theorem isQueryBoundP_verifierMessage_d2sAlgo
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (tₚ : ℕ)
    (hBound : by
      classical
      exact maliciousProver.IsQueryBoundP
        (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) tₚ) :
    IsQueryBoundP
      (d2sAlgo (T_H := T_H) (T_P := T_P) (Salt := Salt) maliciousProver)
      (isVerifierMessageQuery (oSpec := oSpec) (U := U)
        (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec)) tₚ := by
  classical
  let _ : DecidablePred
      (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :=
    Classical.decPred _
  have hraw := isQueryBoundP_verifierMessage_run_d2fRaw (T_H := T_H) (T_P := T_P)
    (d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      (Salt := Salt))
    (fun q m => isQueryBoundP_verifierMessageNarrow_run_d2sCodecBridgeImplMemo
      (U := U) (Salt := Salt) q m)
    maliciousProver hBound
    (default : D2SAlgoMemo StmtIn U δ Salt pSpec)
  have hD2F : IsQueryBoundP
      ((D2FQueryProver (T_H := T_H) (T_P := T_P) (Salt := Salt) maliciousProver).run)
      (isVerifierMessageQuery (oSpec := oSpec) (U := U)
        (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec)) tₚ := by
    unfold D2FQueryProver
    rw [OptionT.run_map, OptionT.run_map]
    rw [OracleComp.isQueryBoundP_map_iff]
    rw [OracleComp.isQueryBoundP_map_iff]
    exact hraw
  unfold d2sAlgo
  refine (isQueryBoundP_bind (n := tₚ) (m := 0) ?_ ?_).mono (Nat.add_zero _).le
  · exact hD2F
  · rintro (_ | value) _
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

end DuplexSpongeFS.KeyLemma
