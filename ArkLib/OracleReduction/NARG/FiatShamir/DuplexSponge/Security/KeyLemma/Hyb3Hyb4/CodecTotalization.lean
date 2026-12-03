/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyStackBase

/-!
# A total proof interpreter for guarded codec requests

The public codec bridge remains abortable. The auxiliary interpreter below supplies an
arbitrary fallback only on malformed requests; the D2S query guard excludes those requests.
Exact computation equalities, rather than support equivalence, justify its use in bounds.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform

/-- Pointwise agreement on guarded queries lifts to exact stateful simulation, retaining
all private state and the possible abort result of the original interpreter. -/
theorem simulateQ_abort_eq_total_of_guard
    {ι κ S α : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (partialImpl : QueryImpl spec (StateT S (OptionT (OracleComp target))))
    (totalImpl : QueryImpl spec (StateT S (OracleComp target)))
    (guard : ι → Prop) [DecidablePred guard]
    (himpl : ∀ q, guard q → ∀ s,
      ((partialImpl q).run s).run = some <$> (totalImpl q).run s)
    (P : OracleComp spec α) (hP : IsQueryBoundP P (fun q => ¬ guard q) 0) (s : S) :
    ((simulateQ partialImpl P).run s).run = some <$> (simulateQ totalImpl P).run s := by
  induction P using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hP
    have hg : guard q := Classical.not_not.mp (hP.1.resolve_right (by omega))
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      OptionT.run_bind, himpl q hg, map_eq_bind_pure_comp, bind_assoc,
      Function.comp_apply, pure_bind, Option.elimM, Option.elim_some]
    apply bind_congr
    intro pair
    simpa only [map_eq_bind_pure_comp] using
      ih pair.1 (by simpa only [ite_eq_right (not_not_intro hg)] using hP.2 pair.1) pair.2

variable {StmtIn U Salt : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ} [SaltCodec U δ Salt]
  [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]

local notation "Memo" => D2SAlgoMemo StmtIn U δ Salt pSpec
local notation "FS" => fsVerifierMessageOracle (StmtIn × Salt) pSpec
local notation "Target" => D2SVerifierMessagePlusUnitOracle (U := U)
  (fsVerifierMessageOracle (StmtIn × Salt) pSpec)
local notation "Bridge" => d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

/-- The private response to a parsed callback. Memo hits reuse their response, while
misses sample one preimage and insert exactly that returned response. The public query
is sequenced before this continuation on both branches. -/
noncomputable def codecMemoReply
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain) (memo : Memo)
    (verifierMessage : pSpec.Challenge q.1) :
    OracleComp Target (Vector U (verifierMessageSize (pSpec := pSpec) q.1) × Memo) :=
  match lookupD2SAlgoMemo memo q.1 q.2.1 (SaltCodec.encode q.2.2.1) q.2.2.2 with
  | some response => pure (response, memo)
  | none => do
    let response ← uniformDeserializePreimage (U := U) (verifierMessageSpec := FS) verifierMessage
    pure (response, insertD2SAlgoMemo memo
      ⟨q.1, q.2.1, SaltCodec.encode q.2.2.1, q.2.2.2, response⟩)

set_option backward.isDefEq.respectTransparency false in
omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
theorem codecMemo_run_eq_query_reply
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain) (memo : Memo)
    (messages : pSpec.MessagesUpTo q.1.1.castSucc)
    (parse : DuplexSpongeFS.TraceTransform.hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
      q.1 q.2.2.2 = some messages) :
    (((d2sCodecBridgeImplMemo (Salt := Salt) q).run memo).run) =
      (query (spec := Target) (.inl ⟨q.1,
        ((q.2.1, SaltCodec.encode q.2.2.1), messages)⟩) >>= fun verifierMessage =>
        some <$> codecMemoReply q memo verifierMessage) := by
  rcases q with ⟨i, stmt, salt, encoded⟩
  cases lookup : lookupD2SAlgoMemo memo i stmt (SaltCodec.encode salt) encoded with
  | none =>
    rw [d2sCodecBridgeImplMemo_run_of_lookup_eq_none _ memo lookup]
    dsimp only [d2sCodecBridgeImpl]
    rw [d2sCodecBridgeParseAndQueryF_of_parse_eq_some (U := U) (Salt := Salt)
      i stmt _ encoded messages parse]
    simp only [OptionT.run_bind, OptionT.run_mk, OptionT.run_lift, Option.elimM,
      bind_assoc, pure_bind, Option.elim_some, OptionT.run_pure, codecMemoReply, lookup,
      map_eq_bind_pure_comp]
    rfl
  | some response =>
    rw [d2sCodecBridgeImplMemo_run_of_lookup_eq_some _ memo response lookup,
      d2sCodecBridgeParseAndQueryF_of_parse_eq_some (U := U) (Salt := Salt)
        i stmt _ encoded messages parse]
    simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, bind_assoc,
      pure_bind, Option.elim_some, OptionT.run_pure, codecMemoReply, lookup, map_pure]

omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
theorem codecMemoReply_auxiliary
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain) (memo : Memo)
    (verifierMessage : pSpec.Challenge q.1) :
    AllQueriesSatisfy (codecMemoReply q memo verifierMessage)
      (fun q => match q with | .inl _ => False | .inr _ => True) := by
  unfold codecMemoReply
  split
  · exact allQueriesSatisfy_pure _ _
  · refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
    unfold uniformDeserializePreimage sampleFromList
    refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
    exact (allQueriesSatisfy_query_iff _ _).mpr trivial


/-- Proof-only completion of the memoized bridge. Its fallback is unreachable for
queries issued by D2SQuery, and it does not alter the public hybrid definitions. -/
noncomputable def totalCodecMemoImpl :
    QueryImpl (gSpec (U := U) StmtIn pSpec δ) (StateT Memo (OracleComp Target)) :=
  ⟨fun q memo => do
    let result ← ((Bridge q).run memo).run
    pure (result.getD (Vector.replicate _ 0, memo))⟩

set_option backward.isDefEq.respectTransparency false in
omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- On a parseable query, totalization preserves the exact bridge computation,
including its public queries and memo update. -/
theorem codecMemo_eq_total_of_parse
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (hg : (hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U) q.1 q.2.2.2).isSome = true)
    (memo : Memo) :
    ((Bridge q).run memo).run = some <$> (totalCodecMemoImpl q).run memo := by
  obtain ⟨msgs, hparse⟩ := Option.isSome_iff_exists.mp hg
  change ((Bridge q).run memo).run =
    some <$> (((Bridge q).run memo).run >>= fun r =>
      pure (r.getD (Vector.replicate _ 0, memo)))
  rw [codecMemo_run_eq_query_reply q memo msgs hparse]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
    pure_bind, Option.getD_some]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
theorem totalCodecMemo_run_eq_query_reply
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain) (memo : Memo)
    (messages : pSpec.MessagesUpTo q.1.1.castSucc)
    (parse : DuplexSpongeFS.TraceTransform.hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
      q.1 q.2.2.2 = some messages) :
    (totalCodecMemoImpl (Salt := Salt) q).run memo =
      (query (spec := Target) (.inl ⟨q.1,
        ((q.2.1, SaltCodec.encode q.2.2.1), messages)⟩) >>= codecMemoReply q memo) := by
  rcases q with ⟨i, stmt, salt, encoded⟩
  change (((d2sCodecBridgeImplMemo (Salt := Salt) ⟨i, (stmt, salt, encoded)⟩).run memo).run >>=
    fun result => pure (result.getD (Vector.replicate _ 0, memo))) = _
  rw [codecMemo_run_eq_query_reply ⟨i, (stmt, salt, encoded)⟩ memo messages parse]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Option.getD_some, bind_pure,
    Function.comp_apply]


/-- The total codec interpreter plus unchanged auxiliary unit and finite-uniform queries. -/
noncomputable def totalRawCodecImpl :
    QueryImpl (d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
      (StateT Memo (OracleComp Target)) :=
  ⟨fun t => match t with
    | .inl q => totalCodecMemoImpl q
    | .inr aux => query (spec := Target) (Sum.inr aux)⟩

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- The source guard already proved for raw D2SQuery makes totalization exact over
the entire raw step, not just over one isolated codec request. -/
theorem d2sQueryStep_memo_eq_total
    {T_H T_P : Type} [DSTraceStorage.LawfulTraceNablaImpl T_H T_P StmtIn U]
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (qs : D2SQueryState StmtIn pSpec U δ T_H T_P) (memo : Memo) :
    ((simulateQ (Bridge + d2fAuxImpl (δ := δ) (Salt := Salt)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      (((d2sQueryStep q).run qs).run)).run memo).run =
      some <$> (simulateQ (totalRawCodecImpl (Salt := Salt))
        (((d2sQueryStep q).run qs).run)).run memo := by
  apply simulateQ_abort_eq_total_of_guard _ _ d2sGoodQuery _ _
    (isQueryBoundP_d2sQueryStep_not_goodQuery q qs)
  intro t ht m
  cases t with
  | inl key => exact codecMemo_eq_total_of_parse key ht m
  | inr aux =>
    change ((d2fAuxImpl (δ := δ) (Salt := Salt) (StmtIn := StmtIn)
      (pSpec := pSpec) (U := U) aux).run m).run = _
    change ((StateT.lift (OptionT.lift
      (query (spec := Target) (Sum.inr aux) : OracleComp Target _))).run m).run = _
    simp [totalRawCodecImpl, StateT.run_lift, OptionT.run_bind, OptionT.run_lift,
      Option.elimM, map_eq_bind_pure_comp, Function.comp_def, -bind_pure_comp]

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- The literal public D2S implementation is recovered from the total raw interpreter
by propagating the raw D2S abort and retaining the memo on success. -/
theorem d2sQueryImpl_memo_run_eq_total
    {T_H T_P : Type} [DSTraceStorage.LawfulTraceNablaImpl T_H T_P StmtIn U]
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (qs : D2SQueryState StmtIn pSpec U δ T_H T_P) (memo : Memo) :
    ((((d2sQueryImpl (gImpl := Bridge)
        (auxImpl := d2fAuxImpl (δ := δ) (Salt := Salt)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) q).run qs).run memo).run) =
      (fun result => result.1.map (fun pair => (pair, result.2))) <$>
        (simulateQ (totalRawCodecImpl (Salt := Salt))
          (((d2sQueryStep q).run qs).run)).run memo := by
  rw [d2sQueryImpl_bridge_run, StateT.run_bind, OptionT.run_bind,
    d2sQueryStep_memo_eq_total]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
    pure_bind, Option.elimM, Option.elim_some]
  apply bind_congr
  rintro ⟨result, m⟩
  cases result with
  | none =>
    dsimp only [Function.comp_apply, Option.map_none]
    exact congrArg OptionT.run (congrFun StateT.run_failure' _)
  | some pair => rfl

set_option backward.isDefEq.respectTransparency false in
omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A malformed codec request reaches only the proof interpreter's existing fallback,
which retains the original memo. It cannot insert an unparsed entry. -/
theorem totalCodecMemo_run_of_parse_none
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain) (memo : Memo)
    (hp : DuplexSpongeFS.TraceTransform.hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
      q.1 q.2.2.2 = none) :
    (totalCodecMemoImpl (Salt := Salt) q).run memo =
      pure (Vector.replicate _ 0, memo) := by
  rcases q with ⟨i, stmt, salt, encoded⟩
  change ((((d2sCodecBridgeImplMemo (Salt := Salt) ⟨i, (stmt, salt, encoded)⟩).run memo).run) >>=
    fun result => pure (result.getD (Vector.replicate _ 0, memo))) = _
  cases hl : lookupD2SAlgoMemo memo i stmt (SaltCodec.encode salt) encoded with
  | none =>
    rw [d2sCodecBridgeImplMemo_run_of_lookup_eq_none _ _ hl]
    simp only [d2sCodecBridgeImpl,
      d2sCodecBridgeParseAndQueryF_of_parse_eq_none _ _ _ _ hp,
      failure_bind, OptionT.run_failure, pure_bind, Option.getD_none]
  | some response =>
    rw [d2sCodecBridgeImplMemo_run_of_lookup_eq_some _ _ _ hl]
    rw [d2sCodecBridgeParseAndQueryF_of_parse_eq_none _ _ _ _ hp]
    simp


end DuplexSpongeFS.KeyLemma
