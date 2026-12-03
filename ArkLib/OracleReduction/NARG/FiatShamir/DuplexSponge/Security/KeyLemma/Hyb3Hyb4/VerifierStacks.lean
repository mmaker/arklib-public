/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Coupling

/-!
# Verifier stacks for [CO25, Claim 5.24]

Definitions and normal forms for the `Hyb₃` and `Hyb₄` verifier stacks, including the
shared ambient segment and the factored `Hyb₄` run.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

open scoped NNReal ENNReal

namespace DuplexSpongeFS.KeyLemma

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

noncomputable local instance verifierStacksSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

-- Statement shorthands for this file's pinned spellings (see `Security/KeyLemma/README.md`).
-- Never used inside a `variable` command (the expansion would capture the wrong fvars).
local notation "QState" => ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "AlgoMemo" => D2SAlgoMemo StmtIn U δ Salt pSpec
local notation "WideSpec" => oSpec + duplexSpongeOracle StmtIn U
local notation "FwdSpec" => oSpec + duplexSpongeForwardOracle StmtIn U
local notation "FSVMsg" => fsVerifierMessageOracle (StmtIn × Salt) pSpec
local notation "DIPCarrier" => QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id
local notation "CodecBridgeMemo" => d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn)
  (pSpec := pSpec) (δ := δ) (Salt := Salt)
local notation "AuxImplC" => d2fAuxImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
  (Salt := Salt)
local notation "GImplₚ" => GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "d2fOuterImplₚ" => d2fOuterImpl (T_H := T_H) (T_P := T_P)
local notation "hybVerifierMessageImplₚ" => hybVerifierMessageImpl (oSpec := oSpec) (U := U)
local notation "hybVerifierMessageImplFS" => hybVerifierMessageImpl (oSpec := oSpec) (U := U)
  (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec)
local notation "d2sQueryGₚ" => d2sQueryG (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "d2sIidVectorₚ" => d2sIidVector (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
  (δ := δ)
local notation "lookupMemoₚ" => lookupD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ)
  (Salt := Salt) (pSpec := pSpec)
local notation "insertMemoₚ" => insertD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ)
  (Salt := Salt) (pSpec := pSpec)
local notation "d2sQueryImplₚ" => d2sQueryImpl (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "d2sQueryStepₚ" => d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
/-! ## 1. The two verifier stacks -/

section Stacks

variable {κ : Type} {verifierMessageSpec : OracleSpec κ}

/-- The full `Hyb_3`-side verifier stack, as a function of an arbitrary wide-DSFS
computation `Z` (the instance `Z := runForwardVerifierWide δ V stmtIn proof` recovers
`hyb3VerifierRun`): compile `Z` through `D2SQuery^{gImpl}` starting at `D2SQueryState` `qs`
and inner memo `m`, log the resulting wide-spec queries, and simulate at carrier state `s`. -/
noncomputable def hyb3Stack {α : Type} {M : Type} [Inhabited M] {σ : Type}
    (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
    (StateT σ ProbComp)) (gImpl : GImplₚ verifierMessageSpec M) (Z : OracleComp (WideSpec) α)
    (qs : QState) (m : M) (s : σ) : ProbComp ((Option ((α × QState) × M) ×
    QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)) × σ) :=
  (simulateQ impl
    ((simulateQ loggingOracle
      (((((simulateQ (d2fOuterImplₚ gImpl) Z).run qs).run m)).run)).run)).run s

local notation "hyb3Stackₚ" => hyb3Stack (T_H := T_H) (T_P := T_P)

/-- The full `Hyb_4`-side verifier stack, as a function of an arbitrary salted-FS
computation `Z` (the instance `Z := (fsSaltedVerify V stmtIn proof).run` recovers
`hyb4VerifierRun`): relabel `Z`'s queries into the wide spec, log them, and simulate at
carrier state `s`. -/
noncomputable def hyb4Stack {α : Type} {σ : Type} (impl : QueryImpl (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (FSVMsg)) (StateT σ ProbComp))
    (Z : OracleComp (oSpec + FSVMsg) α) (s : σ) : ProbComp ((α × QueryLog (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (FSVMsg))) × σ) :=
  (simulateQ impl
    ((simulateQ loggingOracle
      (simulateQ (liftFSSaltedQueriesToD2SVerifierMessagePlusUnit
        (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
        Z)).run)).run s

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U] [VCVCompatible Salt]
  [SaltCodec U δ Salt] [VCVCompatible StmtIn] in
/-- `hyb3VerifierRun` is `hyb3Stack` at the honest wide verifier, with both post-prover
oracle-wrapper states threaded. -/
lemma hyb3VerifierRun_eq_stack {M : Type} [Inhabited M] {σ : Type} (impl : QueryImpl (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (FSVMsg)) (StateT σ ProbComp))
    (gImpl : GImplₚ (FSVMsg) M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (stmtIn : StmtIn) (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (d2sState₁ : QState) (memo₁ : M) (s : σ) :
    hyb3VerifierRun (T_H := T_H) (T_P := T_P) impl gImpl V stmtIn nargString d2sState₁ memo₁ s
    = hyb3Stackₚ impl gImpl (runForwardVerifierWide δ V stmtIn nargString) d2sState₁ memo₁ s := rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec [DecidableEq StmtIn]
  [DecidableEq U]  [VCVCompatible Salt] in
/-- `hyb4VerifierRun` is `hyb4Stack` at the salted-FS verifier. -/
lemma hyb4VerifierRun_eq_stack {σ : Type} (impl : QueryImpl (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (FSVMsg)) (StateT σ ProbComp))
    (V : Verifier oSpec StmtIn StmtOut pSpec) (sp : StmtIn × FSSaltedNARGString pSpec Salt)
    (s : σ) :
    hyb4VerifierRun impl V sp s
    = hyb4Stack impl ((fsSaltedVerify (Salt := Salt) V sp.1 sp.2).run) s := rfl

end Stacks

local notation "hyb3Stackₚ" => hyb3Stack (T_H := T_H) (T_P := T_P)

/-! ## 2. `hyb4Stack` normal forms -/

section Hyb4Stack

variable {σ : Type}
  (impl : QueryImpl (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
    (StateT σ ProbComp))

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt]
  [DecidableEq StmtIn] [DecidableEq U] in
lemma hyb4Stack_pure {α : Type} (a : α) (s : σ) :
    hyb4Stack (Salt := Salt) (U := U) impl (pure a) s = pure ((a, []), s) := by
  simp [hyb4Stack]

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt]
  [DecidableEq StmtIn] [DecidableEq U] in
lemma hyb4Stack_bind {α β : Type} (Z : OracleComp (oSpec + FSVMsg) α)
    (f : α → OracleComp (oSpec + FSVMsg) β) (s : σ) : hyb4Stack (U := U) impl (Z >>= f) s
    = hyb4Stack (U := U) impl Z s >>= fun q =>
    (fun r => ((r.1.1, q.1.2 ++ r.1.2), r.2)) <$> hyb4Stack (U := U) impl (f q.1.1) q.2 := by
  simp only [hyb4Stack, simulateQ_bind, WriterT.run_bind, StateT.run_bind]
  refine bind_congr fun q => ?_
  simp only [simulateQ_map, StateT.run_map]

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt]
  [DecidableEq StmtIn] [DecidableEq U] in
lemma hyb4Stack_query_inr (f : (FSVMsg).Domain) (s : σ) : hyb4Stack (U := U) impl
    (query (Sum.inr f) : OracleComp (oSpec + FSVMsg) ((oSpec + FSVMsg).Range (Sum.inr f))) s
    = (impl (Sum.inr (Sum.inl f))).run s >>= fun r =>
    pure ((r.1, [⟨Sum.inr (Sum.inl f), r.1⟩]), r.2) := by
  simp [hyb4Stack, liftFSSaltedQueriesToD2SVerifierMessagePlusUnit, loggingOracle,
    QueryImpl.withLogging_apply, WriterT.run_bind]

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt]
  [DecidableEq StmtIn] [DecidableEq U] in
/-- Variant of `hyb4Stack_query_inr` in the narrow-`HasQuery` form that
`deriveTranscriptSRAux`'s compiled verifier message queries actually take. -/
lemma hyb4Stack_query_fsCh (f : (FSVMsg).Domain) (s : σ) : hyb4Stack (U := U) impl
    (query (spec := FSVMsg) f : OracleComp (oSpec + FSVMsg) ((FSVMsg).Range f)) s
    = (impl (Sum.inr (Sum.inl f))).run s >>= fun r =>
    pure ((r.1, [⟨Sum.inr (Sum.inl f), r.1⟩]), r.2) := by
  rw [show (query (spec := FSVMsg) f :
        OracleComp (oSpec + FSVMsg)
          ((FSVMsg).Range f))
      = (query (Sum.inr f) : OracleComp (oSpec + FSVMsg)
          ((oSpec + FSVMsg).Range (Sum.inr f))) from rfl]
  exact hyb4Stack_query_inr impl f s

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt]
  [DecidableEq StmtIn] [DecidableEq U] in
/-- Stack normal form for the named canonical verifier message-query wrapper. -/
lemma hyb4Stack_getChallengeSR (i : pSpec.ChallengeIdx)
    (input : (StmtIn × Salt) × pSpec.MessagesUpTo i.1.castSucc) (s : σ) :
    hyb4Stack (U := U) impl
      (getChallengeSR (oSpec := oSpec) i input : OracleComp (oSpec + FSVMsg) _) s =
      (impl (Sum.inr (Sum.inl ⟨i, input⟩))).run s >>= fun r =>
        pure ((r.1, [⟨Sum.inr (Sum.inl ⟨i, input⟩), r.1⟩]), r.2) := by
  unfold getChallengeSR
  exact hyb4Stack_query_fsCh impl ⟨i, input⟩ s

end Hyb4Stack

/-! ## 3. `hyb3Stack` normal forms -/

section Hyb3Stack

variable {κ : Type} {verifierMessageSpec : OracleSpec κ}
  {M : Type} [Inhabited M]
  {σ : Type}
  (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
    (StateT σ ProbComp))
  (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U] in
lemma hyb3Stack_pure {α : Type} (a : α) (qs : QState) (m : M) (s : σ) :
    hyb3Stackₚ impl gImpl (pure a) qs m s = pure ((some ((a, qs), m), []), s) := by
  simp [hyb3Stack]

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U] in
lemma hyb3Stack_bind {α β : Type}
    (Z : OracleComp (WideSpec) α)
    (f : α → OracleComp (WideSpec) β)
    (qs : QState)
    (m : M) (s : σ) :
    hyb3Stackₚ impl gImpl (Z >>= f) qs m s
      = hyb3Stackₚ impl gImpl Z qs m s >>= fun q =>
          match q.1.1 with
          | none => pure ((none, q.1.2), q.2)
          | some ((a, qs'), m') =>
              (fun r => ((r.1.1, q.1.2 ++ r.1.2), r.2)) <$>
                hyb3Stackₚ impl gImpl (f a) qs' m' q.2 := by
  simp only [hyb3Stack, simulateQ_bind, StateT.run_bind, OptionT.run_bind, Option.elimM,
    WriterT.run_bind]
  refine bind_congr fun q => ?_
  rcases q with ⟨⟨o, log⟩, s'⟩
  rcases o with _ | ⟨⟨a, qs'⟩, m'⟩
  · simp
  · simp only [Option.elim_some, simulateQ_map, StateT.run_map]

/-- One-step handler form of the `Hyb_3` stack: the whole stack applied to a single wide-DSFS
query is the `d2fOuterImpl` dispatch, logged and simulated. -/
noncomputable def hyb3StackStep (q : (WideSpec).Domain) (qs : QState) (m : M) (s : σ) :
    ProbComp ((Option (((WideSpec).Range q × QState) × M) ×
    QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)) × σ) :=
  (simulateQ impl
    ((simulateQ loggingOracle
      (((((d2fOuterImplₚ gImpl q).run qs).run m)).run)).run)).run s

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U] in
lemma hyb3Stack_query (q : (WideSpec).Domain) (qs : QState) (m : M) (s : σ) : hyb3Stackₚ impl gImpl
    (query q : OracleComp (WideSpec) ((WideSpec).Range q)) qs m s
    = hyb3StackStep (T_H := T_H) (T_P := T_P) impl gImpl q qs m s := by
  rw [show (query q : OracleComp (WideSpec)
        ((WideSpec).Range q))
      = liftM ((WideSpec).query q) from rfl]
  simp only [hyb3Stack, hyb3StackStep, simulateQ_spec_query]

end Hyb3Stack

/-! ## 4. One-query forms of the concrete verifier message handler

`hybVerifierMessageImpl oSpecImpl` at a fixed carrier: ambient queries run `oSpecImpl`
(carrier untouched), verifier message queries are **deterministic table reads** `pure (k fq, k)`,
auxiliary unit / `unifSpec` queries are fresh uniform samples (carrier untouched). -/

section VerifierMessageImplSteps

variable (oSpecImpl : QueryImpl oSpec ProbComp)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt] [DecidableEq StmtIn]
  [DecidableEq U] in
@[simp]
lemma hybVerifierMessageImpl_run_inl {κ : Type} {verifierMessageSpec : OracleSpec κ}
    (i : ι) (k : QueryImpl verifierMessageSpec Id) :
    ((hybVerifierMessageImpl (oSpec := oSpec) (U := U)
        (verifierMessageSpec := verifierMessageSpec) oSpecImpl)
      (Sum.inl i)).run k
    = oSpecImpl i >>= fun r => pure (r, k) :=
  rfl

omit [SpongeUnit U] [SpongeSize U] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] [VCVCompatible Salt] in
@[simp]
lemma hybVerifierMessageImpl_DIP_run_verifierMessage (fq : (FSVMsg).Domain) (k : DIPCarrier) :
    ((hybVerifierMessageImplFS oSpecImpl) (Sum.inr (Sum.inl fq))).run k = pure (k fq, k) :=
  hybVerifierMessageImplR_verifierMessage_run (oSpec := oSpec) (U := U) oSpecImpl fq k

omit [SpongeUnit U] [SpongeSize U] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] [VCVCompatible Salt] in
@[simp]
lemma hybVerifierMessageImpl_DIP_run_unit (u : Unit) (k : DIPCarrier) :
    ((hybVerifierMessageImplFS oSpecImpl) (Sum.inr (Sum.inr (Sum.inl u)))).run k
    = (d2sUnitSampleImpl (U := U) u) >>= fun r => pure (r, k) :=
  hybVerifierMessageImplR_unit_run (oSpec := oSpec) (U := U) oSpecImpl u k

omit [SpongeUnit U] [SpongeSize U] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] [VCVCompatible Salt] in
@[simp]
lemma hybVerifierMessageImpl_DIP_run_unif (m : ℕ) (k : DIPCarrier) :
    ((hybVerifierMessageImplFS oSpecImpl) (Sum.inr (Sum.inr (Sum.inr m)))).run k
    = (query (spec := unifSpec) m : ProbComp _) >>= fun r => pure (r, k) :=
  hybVerifierMessageImplR_unif_run (oSpec := oSpec) (U := U) oSpecImpl m k

end VerifierMessageImplSteps

/-! ## 5. The `Hyb_4` transcript derivation is a deterministic table read

Under `hybVerifierMessageImpl oSpecImpl` at carrier `kc`, `deriveTranscriptFS` reads
its verifier messages straight off the table: the whole derivation collapses to `pure` of the
mirror value `fsDerivedAux` (transcript together with the verifier message-slot query log). -/

section Hyb4Derive

variable (oSpecImpl : QueryImpl oSpec ProbComp)

/-- Pure mirror of `deriveTranscriptSRAux` at a fixed verifier message table `kc`: the derived
transcript prefix together with the verifier message-slot query log (in the wide spec). -/
noncomputable def fsDerivedAux (kc : DIPCarrier)
    (stmt : StmtIn × Salt) (kk : Fin (n + 1)) (messages : pSpec.MessagesUpTo kk)
    (j : Fin (kk + 1)) : pSpec.Transcript (j.castLE (by omega)) × QueryLog (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (FSVMsg)) :=
  Fin.induction
    ((fun i => i.elim0), [])
    (fun i ih =>
      match hDir : pSpec.dir (i.castLE (by omega)) with
      | .V_to_P =>
          (ih.1.concat (kc ⟨⟨i.castLE (by omega), hDir⟩, (stmt, messages.take i.castSucc)⟩),
            ih.2 ++ [⟨Sum.inr (Sum.inl ⟨⟨i.castLE (by omega), hDir⟩,
              (stmt, messages.take i.castSucc)⟩),
              kc ⟨⟨i.castLE (by omega), hDir⟩, (stmt, messages.take i.castSucc)⟩⟩])
      | .P_to_V => (ih.1.concat (messages ⟨i, hDir⟩), ih.2))
    j

local notation "fsDerivedAuxₚ" => fsDerivedAux (oSpec := oSpec) (U := U)

omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] [VCVCompatible Salt] in
/-- Unfold `fsDerivedAux` at a prover-message round. -/
lemma fsDerivedAux_succ_proverMessage (kc : DIPCarrier)
    (stmt : StmtIn × Salt) (kk : Fin (n + 1)) (messages : pSpec.MessagesUpTo kk) (i : Fin kk)
    (hDir : pSpec.dir (Fin.castLE (by omega) i) = .P_to_V) :
    fsDerivedAuxₚ kc stmt kk messages i.succ
    = ((fsDerivedAuxₚ kc stmt kk messages i.castSucc).1.concat (messages ⟨i, hDir⟩),
    (fsDerivedAuxₚ kc stmt kk messages i.castSucc).2) := by
  conv_lhs => rw [fsDerivedAux]
  rw [Fin.induction_succ]
  split
  case _ h => exact absurd (h.symm.trans hDir) (by simp)
  case _ h => rfl

omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] [VCVCompatible Salt] in
/-- Unfold `fsDerivedAux` at a verifier message round: one table read, one log entry. -/
lemma fsDerivedAux_succ_verifierMessage (kc : DIPCarrier)
    (stmt : StmtIn × Salt) (kk : Fin (n + 1)) (messages : pSpec.MessagesUpTo kk) (i : Fin kk)
    (hDir : pSpec.dir (Fin.castLE (by omega) i) = .V_to_P) :
    fsDerivedAuxₚ kc stmt kk messages i.succ
    = ((fsDerivedAuxₚ kc stmt kk messages i.castSucc).1.concat
    (kc ⟨⟨Fin.castLE (by omega) i, hDir⟩, (stmt, messages.take i.castSucc)⟩),
    (fsDerivedAuxₚ kc stmt kk messages i.castSucc).2 ++
    [⟨Sum.inr (Sum.inl ⟨⟨Fin.castLE (by omega) i, hDir⟩, (stmt, messages.take i.castSucc)⟩),
    kc ⟨⟨Fin.castLE (by omega) i, hDir⟩, (stmt, messages.take i.castSucc)⟩⟩]) := by
  conv_lhs => rw [fsDerivedAux]
  rw [Fin.induction_succ]
  split
  case _ h => rfl
  case _ h => exact absurd (h.symm.trans hDir) (by simp)

omit [SpongeUnit U] [SpongeSize U] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] [VCVCompatible Salt] in
lemma hyb4Stack_deriveTranscriptSRAux (kc : DIPCarrier)
    (stmt : StmtIn × Salt) (kk : Fin (n + 1)) (messages : pSpec.MessagesUpTo kk)
    (j : Fin (kk + 1)) : hyb4Stack (U := U) (hybVerifierMessageImplFS oSpecImpl)
    (ProtocolSpec.MessagesUpTo.deriveTranscriptSRAux (oSpec := oSpec) stmt kk messages j) kc
    = pure (fsDerivedAuxₚ kc stmt kk messages j, kc) := by
  induction j using Fin.induction with
  | zero =>
      rw [ProtocolSpec.MessagesUpTo.deriveTranscriptSRAux, fsDerivedAux]
      simp only [Fin.induction_zero]
      exact hyb4Stack_pure _ _ _
  | succ i ih =>
      rw [ProtocolSpec.MessagesUpTo.deriveTranscriptSRAux] at ih ⊢
      simp only [Fin.induction_succ]
      rw [hyb4Stack_bind, ih, pure_bind]
      split
      case _ hDir =>
        rw [fsDerivedAux_succ_verifierMessage (oSpec := oSpec) (U := U) kc stmt kk messages i hDir,
          hyb4Stack_bind, hyb4Stack_getChallengeSR]
        simp only [hybVerifierMessageImpl_DIP_run_verifierMessage, hyb4Stack_pure, map_pure]
        simp only [List.append_nil]
        rfl
      case _ hDir =>
        rw [hyb4Stack_pure,
          fsDerivedAux_succ_proverMessage (oSpec := oSpec) (U := U) kc stmt kk messages i hDir]
        simp
        rfl

end Hyb4Derive

local notation "fsDerivedAuxₚ" => fsDerivedAux (oSpec := oSpec) (U := U)

/-! ## 6. The shared ambient segment

Both verifier runs end with the *same* `V.verify`-style ambient computation (an
`OracleComp oSpec` computation lifted into each side's spec).  Under either stack it reduces
to the same `ambientStack`: run the queries through `impl`'s ambient slot, logging them —
the `Hyb_3` state and memo ride along untouched, and no abort can occur.  This is what makes
the epilogue of the run coupling a *diagonal*: on transcript agreement the two sides can
share the ambient randomness outright. -/

section AmbientSegment

variable {κ : Type} {verifierMessageSpec : OracleSpec κ}

/-- The common ambient segment: an `oSpec`-only computation, lifted to the wide spec,
logged, and simulated at carrier state `s`. -/
noncomputable def ambientStack {γ : Type} {σ : Type}
    (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
    (StateT σ ProbComp)) (Z : OracleComp oSpec γ) (s : σ) : ProbComp ((γ ×
    QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)) × σ) :=
  (simulateQ impl
    ((simulateQ loggingOracle
      (liftComp Z
        (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec))).run)).run s

/-- The common bottom half of both stacks: a wide-spec computation, logged and simulated at
carrier state `s`. -/
noncomputable def wideStack {α : Type} {σ : Type}
    (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
    (StateT σ ProbComp))
    (W : OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) α)
    (s : σ) :
    ProbComp
      ((α × QueryLog
        (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)) × σ) :=
  (simulateQ impl ((simulateQ loggingOracle W).run)).run s

variable {σ : Type}
  (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
    (StateT σ ProbComp))

omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U] in
lemma wideStack_bind {α β : Type}
    (W : OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) α)
    (f : α → OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) β)
    (s : σ) :
    wideStack (U := U) impl (W >>= f) s = wideStack (U := U) impl W s >>= fun q =>
    (fun r => ((r.1.1, q.1.2 ++ r.1.2), r.2)) <$> wideStack (U := U) impl (f q.1.1) q.2 := by
  simp only [wideStack, simulateQ_bind, WriterT.run_bind, StateT.run_bind]
  refine bind_congr fun q => ?_
  simp only [simulateQ_map, StateT.run_map]

omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U] in
lemma wideStack_query
    (t : (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec).Domain) (s : σ) :
    wideStack (U := U) impl
    (liftM ((oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec).query t)) s
    = (impl t).run s >>= fun r => pure ((r.1, [⟨t, r.1⟩]), r.2) := by
  simp [wideStack, loggingOracle, QueryImpl.withLogging_apply, WriterT.run_bind]

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt]
  [DecidableEq StmtIn] [DecidableEq U] in
/-- The `Hyb_4` stack passes ambient computations through to the shared segment. -/
lemma hyb4Stack_liftM_ambient {γ : Type} {σ : Type} (impl : QueryImpl (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (FSVMsg)) (StateT σ ProbComp))
    (Z : OracleComp oSpec γ) (s : σ) : hyb4Stack (U := U) impl
    (liftM Z : OracleComp (oSpec + FSVMsg) γ) s = ambientStack impl Z s := by
  simp only [hyb4Stack, ambientStack]
  rw [QueryImpl.simulateQ_liftM_eq_of_query
    (liftFSSaltedQueriesToD2SVerifierMessagePlusUnit (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (⟨fun t => liftM (oSpec.query t)⟩ : QueryImpl oSpec
      (OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) FSVMsg)))
    (fun t => by
      rw [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_query]
      simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
      rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query,
        simulateQ_spec_query]
      rfl) Z]
  rfl

variable {M : Type} [Inhabited M]

/-- The ambient slot of the `d2fOuterImpl` layer, as a named handler over `oSpec`. -/
noncomputable def d2fAmbientImpl (gImpl : GImplₚ verifierMessageSpec M) :
    QueryImpl oSpec (StateT (QState)
    (StateT M
    (OptionT
      (OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec))))) :=
  ⟨fun t => d2fOuterImplₚ gImpl (Sum.inl t)⟩

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [Inhabited M] in
/-- One ambient query through the `d2fOuterImpl` layer: state and memo unchanged, no abort,
the query re-emitted on the wide ambient slot. -/
lemma d2fAmbientImpl_run (gImpl : GImplₚ verifierMessageSpec M) (t : ι) (qs : QState) (m : M) :
    (((d2fAmbientImpl (T_H := T_H) (T_P := T_P) gImpl t).run qs).run m).run
    = (fun u => some ((u, qs), m)) <$>
    (liftM ((oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec).query
      (Sum.inl t)) :
    OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (oSpec.Range t)) := rfl

/-! ### The ambient collapse, robust to the lift chain

**HAZARD (measured).**  The source text `(liftM Z : OracleComp (oSpec + duplexSpongeOracle
StmtIn U) γ)` does *not* denote a single term: instance search picks an intermediate spec for the
`MonadLiftT` chain, and it picks a **different one in different files** — here it routes through
`oSpec + ((StmtIn →ₒ Vector U Σ^c) + (forwardPermutationOracle _ + []ₒ))`, while in `SpongeSteps`
(which is where the honest verifier's *actual* ambient tail is produced, by
`narrowWide_liftM_ambient` / `runForwardVerifierWide_eq_ambientTail`) it routes through
`FwdSpec`.  The two are **not** definitionally equal, so
`hyb3Stack_liftM_ambient` above does not apply to the walk's tail — `rw`, `simp only`, `show`,
`congrArg` and `exact` all fail, each with the instance mismatch on display.

The fix is to take the lift as an *instance argument* and characterize it by what it does to a
query (`hlift`), rather than by which chain produced it.  Unification then instantiates it with
whatever chain the goal carries, and `hlift` is `fun _ => rfl` at every concrete call site,
because every one of these chains sends an ambient query `t` to the slot `Sum.inl t`.
Downstream files must use the `_of_query` forms. -/

/-! ### The pinned ambient embedding

The lift-agnostic forms above still require the *call site* to synthesize a chain matching the
goal's, which two different `variable` contexts need not do (they do not, even within one file).
The durable fix is to stop letting search decide at all: `ambientWide` fixes the embedding once,
as a **definition**, so every mention of it anywhere is the same term.  It is a single
query-level `liftComp` (`t ↦ Sum.inl t`) — the same discipline `SpongeSteps.narrowWide` /
`permWide` already use for the sponge slots.

**Any statement whose ambient tail has to compose across files must be phrased with
`ambientWide`, never with a bare `liftM`.** -/

section AmbientWide

variable {γ : Type}

/-- **The pinned ambient embedding** into the wide sponge spec: every ambient query `t` is
re-emitted on the wide spec's ambient slot `Sum.inl t`, spelled out rather than left to
instance search, so that this is one fixed term everywhere. -/
def ambientWide (Z : OracleComp oSpec γ) : OracleComp (WideSpec) γ :=
  simulateQ ⟨fun t => (liftM ((WideSpec).query
    (Sum.inl t)) : OracleComp (WideSpec)
      (oSpec.Range t))⟩ Z

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [Inhabited M] [VCVCompatible StmtIn]
  [VCVCompatible U] in
/-- The `d2fOuterImpl` layer passes the pinned ambient embedding through. -/
lemma d2fLayer_ambientWide (gImpl : GImplₚ verifierMessageSpec M) (Z : OracleComp oSpec γ)
    (qs : QState)
    (m : M) : (((simulateQ (d2fOuterImplₚ gImpl)
    (ambientWide (StmtIn := StmtIn) (U := U) Z)).run qs).run m).run
    = (fun a => some ((a, qs), m)) <$>
    liftComp Z (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) := by
  have hcomp : simulateQ (d2fOuterImplₚ gImpl)
      (ambientWide (StmtIn := StmtIn) (U := U) Z)
      = simulateQ (d2fAmbientImpl (T_H := T_H) (T_P := T_P) gImpl) Z := by
    rw [ambientWide, ← QueryImpl.simulateQ_compose]
    congr 1
  rw [hcomp]
  clear hcomp
  induction Z using OracleComp.inductionOn generalizing qs m with
  | pure a => simp
  | query_bind t k ih =>
      rw [liftComp_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind,
        OptionT.run_bind, Option.elimM, liftComp_query, map_bind]
      simp only [monadLift_self, d2fAmbientImpl_run, bind_map_left, Option.elim_some]
      refine bind_congr fun u => ?_
      exact ih u qs m

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible StmtIn] [VCVCompatible U] in
/-- **`hyb3Stack` collapses the pinned ambient embedding to the shared segment.**  This is the
form downstream files must use. -/
lemma hyb3Stack_ambientWide {σ : Type}
    (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
    (StateT σ ProbComp)) (gImpl : GImplₚ verifierMessageSpec M) (Z : OracleComp oSpec γ)
    (qs : QState)
    (m : M) (s : σ) : hyb3Stackₚ impl gImpl (ambientWide (StmtIn := StmtIn) (U := U) Z) qs m s
    = (fun r => ((some ((r.1.1, qs), m), r.1.2), r.2)) <$> ambientStack impl Z s := by
  simp only [hyb3Stack, ambientStack, d2fLayer_ambientWide]
  simp only [simulateQ_map, WriterT.run_map, StateT.run_map]

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible StmtIn] [VCVCompatible U] in
/-- An ambient step preserves the D2S state and codec memo. Its answer, log and carrier
state are exactly those of the shared ambient segment. -/
lemma hyb3StackStep_inl {σ : Type}
    (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT σ ProbComp)) (gImpl : GImplₚ verifierMessageSpec M) (t : ι)
    (qs : QState) (m : M) (s : σ) :
    hyb3StackStep (T_H := T_H) (T_P := T_P) impl gImpl (.inl t) qs m s =
      (fun r => ((some ((r.1.1, qs), m), r.1.2), r.2)) <$>
        ambientStack impl (query (spec := oSpec) t : OracleComp oSpec (oSpec.Range t)) s := by
  rw [← hyb3Stack_query]
  have hquery : (query (spec := oSpec + duplexSpongeOracle StmtIn U) (Sum.inl t) :
      OracleComp _ (oSpec.Range t)) = ambientWide (StmtIn := StmtIn) (U := U)
        (query (spec := oSpec) t : OracleComp oSpec (oSpec.Range t)) :=
    by simp only [ambientWide]; rfl
  rw [hquery, hyb3Stack_ambientWide]
  rfl

end AmbientWide

end AmbientSegment

/-! ## 6b. The `Hyb_4` verifier run, factored

At a fixed carrier the `Hyb_4` verifier is *deterministic up to its ambient verify*: §5 shows
the whole transcript derivation collapses to the table read `fsDerivedAux`, and §6 shows the
trailing `V.verify` is the shared `ambientStack`.  So `hyb4VerifierRun` is exactly

  `<derivation log> ++ <ambient log>` over `ambientStack (V.verify 𝕩 tr₄)`,

with `tr₄ = hyb4Derived kc sp` fixed by the carrier.  This is the right-hand marginal the run
coupling has to reproduce — and it is what makes the coupling's agreement branch a *diagonal*:
once the `Hyb_3` walk derives the same transcript, the two sides are two post-maps of one
computation (`Coupling.isCoupling_map_diag`). -/

section Hyb4Factor

variable (oSpecImpl : QueryImpl oSpec ProbComp)

/-- The transcript the `Hyb_4` verifier derives at carrier `kc`, paired with the verifier
message-slot
log entries its derivation emits.  Deterministic: the verifier messages are table reads. -/
noncomputable def hyb4Derived (kc : DIPCarrier) (sp : StmtIn × FSSaltedNARGString pSpec Salt) :=
  fsDerivedAuxₚ kc (sp.1, sp.2.1) (Fin.last n) (Messages.asUpTo sp.2.2)
    (Fin.last (Fin.last n))

omit [SpongeUnit U] [SpongeSize U] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)]  [VCVCompatible Salt] in
/-- **The `Hyb_4` verifier run, factored.**  Derivation (deterministic, contributing only its
log) followed by the shared ambient segment on the derived transcript. -/
lemma hyb4VerifierRun_eq_ambient (V : Verifier oSpec StmtIn StmtOut pSpec)
    (sp : StmtIn × FSSaltedNARGString pSpec Salt) (kc : DIPCarrier) :
    hyb4VerifierRun (hybVerifierMessageImplFS oSpecImpl) V sp kc = (fun r => ((r.1.1,
    (hyb4Derived (oSpec := oSpec) (U := U) kc sp).2 ++ r.1.2), r.2)) <$>
    ambientStack (hybVerifierMessageImplFS oSpecImpl)
    ((V.verify sp.1 (hyb4Derived (oSpec := oSpec) (U := U) kc sp).1).run) kc := by
  rw [hyb4VerifierRun_eq_stack]
  -- `𝒱_std^f` is, definitionally, "derive the transcript, then run `V.verify` on it";
  -- the ambient `liftComp` and `liftM` agree here (both route through `Sum.inl`)
  rw [show ((fsSaltedVerify (Salt := Salt) V sp.1 sp.2).run)
      = (ProtocolSpec.Messages.deriveTranscriptFS (oSpec := oSpec)
            (StmtIn := StmtIn × Salt) (sp.1, sp.2.1) sp.2.2) >>= fun tr =>
          (liftM ((V.verify sp.1 tr).run) :
            OracleComp (oSpec + FSVMsg) (Option StmtOut))
    from by
      simp only [fsSaltedVerify, Verifier.verifyFiatShamir]
      simp only [← OracleComp.monadLift_liftM_OptionT]
      simp only [OptionT.run_bind, OptionT.run_monadLift, liftM, monadLift_self, Option.elimM,
        bind_map_left, Option.elim_some]
      refine bind_congr fun tr => (bind_congr fun o => ?_).trans (bind_pure _)
      cases o <;> rfl]
  rw [hyb4Stack_bind]
  rw [show hyb4Stack (U := U) (hybVerifierMessageImplFS oSpecImpl)
      (ProtocolSpec.Messages.deriveTranscriptFS (oSpec := oSpec)
        (StmtIn := StmtIn × Salt) (sp.1, sp.2.1) sp.2.2) kc
      = pure (hyb4Derived (oSpec := oSpec) (U := U) kc sp, kc) from
    hyb4Stack_deriveTranscriptSRAux oSpecImpl kc _ _ _ _]
  refine (pure_bind _ _).trans ?_
  exact congrArg _ (hyb4Stack_liftM_ambient _ _ _)

end Hyb4Factor

end DuplexSpongeFS.KeyLemma
