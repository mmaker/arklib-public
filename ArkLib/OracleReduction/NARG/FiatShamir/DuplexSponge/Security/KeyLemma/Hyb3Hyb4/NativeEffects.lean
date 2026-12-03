/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.CodecTotalization
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.FrozenStep
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.LoggedRun

/-!
# Native source execution and public query effects

The raw dispatcher, memoized codec bridge and logged native handler are composed by
one exact execution equality. Its state retains the memo, complete chronological log
and fixed carrier, including private queries and logs produced before a semantic abort.

The private source invariant then handles capacity draws, preimage sampling and rate
padding uniformly. A parsed callback makes one public query even on a memo hit; its
private suffix is obtained from the existing one-codec-request source bound. Neither
empty caches nor fresh memo entries are assumed. Unrelated pending tails may remain:
only lookup failure at the queried input disables the lazy-tail branch.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleComp.ProgramLogic.Relational
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack

section SourceSuccess
variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ}
  [DecidableEq StmtIn] [DecidableEq U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
local notation "QS" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Raw" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)

omit [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
private theorem rateBlocks_nonempty
    (hnd : NondegenerateRounds pSpec) (i : pSpec.ChallengeIdx)
    (blocks : Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) i)) :
    ∃ first rest, blocks.toList = first :: rest := by
  cases hblocks : blocks.toList with
  | cons first rest => exact ⟨first, rest, rfl⟩
  | nil =>
    have hzero : pSpec.Lᵥᵢ (U := U) i = 0 := by
      have hlen := blocks.length_toList
      rw [hblocks] at hlen
      exact hlen.symm
    have hle : verifierMessageSize (pSpec := pSpec) i ≤ 0 := by
      simpa [hzero] using
        (Lookahead.verifierMessageSize_le_Lvi_mul_R (pSpec := pSpec) (U := U) i)
    exact (Nat.not_le_of_gt (hnd.verifierMessagePos i) hle).elim

omit [∀ i, DecidableEq (pSpec.Message i)] in
private theorem d2sQueryStep_hash_isSome (stmt : StmtIn) (qs : QS) {result}
    (run : result ∈ support (((d2sQueryStep (dsHashQuery stmt)).run qs).run)) :
    result.isSome = true := by
  cases lookup : TraceTableOps.inlu qs.trΔ.h stmt with
  | some cap =>
    rw [d2sQueryStep_hash_hit_rateOnly stmt cap qs lookup] at run
    simp only [OptionT.run_pure, mem_support_pure_iff] at run
    exact run ▸ rfl
  | none =>
    rw [d2sQueryStep_hash_miss_rateOnly stmt qs lookup] at run
    simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc,
      pure_bind, Option.elim_some, OptionT.run_pure] at run
    obtain ⟨cap, _, heq⟩ := (mem_support_bind_iff _ _ _).mp run
    exact (mem_support_pure_iff _ _).mp heq ▸ rfl

omit [∀ i, DecidableEq (pSpec.Message i)] in
private theorem d2sQueryStep_cache_isSome (state : CanonicalSpongeState U) (qs : QS)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U)))
    (pop : popRateOnlyTailByInput qs.rateCacheP state = some (tail, rest)) {result}
    (run : result ∈ support (((d2sQueryStep (dsPermQuery state)).run qs).run)) :
    result.isSome = true := by
  rw [d2sQueryStep_rateOnlyCache state tail rest qs pop] at run
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
    OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, Option.elimM,
    bind_assoc, pure_bind, Option.elim_some] at run
  obtain ⟨cap, _, heq⟩ := (mem_support_bind_iff _ _ _).mp run
  exact (mem_support_pure_iff _ _).mp heq ▸ rfl

omit [∀ i, DecidableEq (pSpec.Message i)] in
private theorem d2sQueryStep_noResult_isSome (state : CanonicalSpongeState U) (qs : QS)
    (bt : backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv state
      (qs.trace.length + 1) = .noResult) {result}
    (run : result ∈ support (((d2sQueryStep (dsPermQuery state)).run qs).run)) :
    result.isSome = true := by
  cases pop : popRateOnlyTailByInput qs.rateCacheP state with
  | some pair => exact d2sQueryStep_cache_isSome state qs pair.1 pair.2 pop run
  | none =>
    cases lookup : TraceTableOps.inlu qs.trΔ.p state with
    | some answer =>
      rw [d2sQueryStep_perm_noResult_hit_rateOnly state answer qs bt pop lookup] at run
      exact (mem_support_pure_iff _ _).mp run ▸ rfl
    | none =>
      rw [d2sQueryStep_perm_noResult_fresh_rateOnly state qs bt pop lookup] at run
      simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc,
        pure_bind, Option.elim_some, OptionT.run_pure] at run
      obtain ⟨answer, _, heq⟩ := (mem_support_bind_iff _ _ _).mp run
      exact (mem_support_pure_iff _ _).mp heq ▸ rfl

omit [∀ i, DecidableEq (pSpec.Message i)] in
private theorem d2sQueryStep_codec_isSome (hnd : NondegenerateRounds pSpec)
    (state : CanonicalSpongeState U) (qs : QS)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (bt : backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv state
      (qs.trace.length + 1) = .some out)
    (image : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    {result} (run : result ∈ support (((d2sQueryStep (dsPermQuery state)).run qs).run)) :
    result.isSome = true := by
  cases pop : popRateOnlyTailByInput qs.rateCacheP state with
  | some pair => exact d2sQueryStep_cache_isSome state qs pair.1 pair.2 pop run
  | none =>
    cases lookup : TraceTableOps.inlu qs.trΔ.p state with
    | some answer =>
      rw [d2sQueryStep_perm_some_codec_hit_rateOnly state answer out qs bt pop image lookup]
        at run
      simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc,
        pure_bind, Option.elim_some, OptionT.run_pure] at run
      obtain ⟨rho, _, heq⟩ := (mem_support_bind_iff _ _ _).mp run
      exact (mem_support_pure_iff _ _).mp heq ▸ rfl
    | none =>
      rw [d2sQueryStep_perm_some_miss_rateOnly_run state out qs bt pop image lookup] at run
      obtain ⟨rho, _, run⟩ := (mem_support_bind_iff _ _ _).mp run
      obtain ⟨blocks, _, run⟩ := (mem_support_bind_iff _ _ _).mp run
      obtain ⟨first, rest, shape⟩ := rateBlocks_nonempty hnd out.roundIdx blocks
      rw [shape] at run
      obtain ⟨cap, _, heq⟩ := (mem_support_bind_iff _ _ _).mp run
      exact (mem_support_pure_iff _ _).mp heq ▸ rfl

end SourceSuccess

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn U Salt : Type} [SpongeUnit U] [SpongeSize U] [Codec pSpec U]
  [∀ i, VCVCompatible (pSpec.Message i)] [∀ i, VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible U] [VCVCompatible StmtIn] [VCVCompatible Salt]
  {δ : ℕ} [SaltCodec U δ Salt] [DecidableEq StmtIn] [DecidableEq U]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
local notation "Raw" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "FS" => fsVerifierMessageOracle (StmtIn × Salt) pSpec
local notation "Backend" => D2SVerifierMessagePlusUnitOracle (U := U) FS
local notation "Wide" => oSpec + Backend
local notation "Memo" => D2SAlgoMemo StmtIn U δ Salt pSpec
local notation "Carrier" => QueryImpl FS Id
local notation "QS" => D2SQueryState StmtIn pSpec U δ T_H T_P
noncomputable local instance nativeFusionSampleable : SampleableType U :=
  (SampleableType.ofFintype _)

/-- Inject the total raw-source interpreter into the wide native oracle,
retaining its memo. -/
noncomputable def wideTotalCodecImpl : QueryImpl Raw (StateT Memo (OracleComp Wide)) :=
  QueryImpl.mapStateTBase ⟨fun q => query (spec := Wide) (.inr q)⟩
    (totalRawCodecImpl (Salt := Salt))

omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
private theorem liftComp_totalRawCodec_run {α : Type} (P : OracleComp Raw α) (memo : Memo) :
    liftComp ((simulateQ (totalRawCodecImpl (Salt := Salt)) P).run memo) Wide =
      (simulateQ (wideTotalCodecImpl (oSpec := oSpec)) P).run memo := by
  exact QueryImpl.simulateQ_mapStateTBase_run _ _ P memo

/-- A proof interpreter retaining the exact memo, full native log and fixed carrier jointly. -/
noncomputable def hyb3RawImpl (ambient : QueryImpl oSpec ProbComp) :
    QueryImpl Raw (StateT (Memo × QueryLog Wide × Carrier) ProbComp) :=
  composeLogged (wideTotalCodecImpl (oSpec := oSpec)) (hybVerifierMessageImpl (U := U) ambient)

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Exact native/raw equality, including all state, log occurrences and semantic aborts. -/
theorem hyb3StackStep_eq_raw (ambient : QueryImpl oSpec ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (qs : QS) (memo : Memo) (carrier : Carrier) :
    hyb3StackStep (T_H := T_H) (T_P := T_P)
      (hybVerifierMessageImpl (U := U) ambient)
      (d2sCodecBridgeImplMemo (Salt := Salt)) (.inr q) qs memo carrier =
      (fun r => ((r.1.map (fun p => (p, r.2.1)), r.2.2.1), r.2.2.2)) <$>
        (simulateQ (hyb3RawImpl ambient) (((d2sQueryStep q).run qs).run)).run
          (memo, [], carrier) := by
  rw [rateOnlyHyb3StackStep_inr, d2sQueryImpl_memo_run_eq_total]
  unfold hyb3RawImpl
  rw [simulateQ_composeLogged_run]
  simp only [List.nil_append, Functor.map_map]
  rw [← liftComp_totalRawCodec_run]
  unfold rateOnlyBridgeStack loggedRun
  simp only [liftComp_map, simulateQ_map, WriterT.run_map, StateT.run_map]


set_option backward.isDefEq.respectTransparency false in
omit [SpongeUnit U] [SpongeSize U] [Codec pSpec U]
  [∀ i, VCVCompatible (pSpec.Message i)] [∀ i, VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible StmtIn] [VCVCompatible Salt] [DecidableEq StmtIn] [DecidableEq U] in
private theorem bridge_public_then_private {A : Type}
    (ambient : QueryImpl oSpec ProbComp) (key : (FS).Domain)
    (cont : (FS).Range key → OracleComp Backend A)
    (hprivate : ∀ response, AllQueriesSatisfy (cont response)
      (fun q => match q with | .inl _ => False | .inr _ => True))
    (carrier : Carrier) (z)
    (run : z ∈ support (rateOnlyBridgeStack (U := U) FS
      (hybVerifierMessageImpl (U := U) ambient)
      (query (spec := Backend) (.inl key) >>= cont) carrier)) :
    filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.2 =
      [⟨Sum.inr key, carrier key⟩] := by
  rw [rateOnlyBridgeStack_bind] at run
  erw [rateOnlyBridgeStack_query, hybVerifierMessageImpl_DIP_run_verifierMessage] at run
  simp only [pure_bind, support_map, Set.mem_image] at run
  obtain ⟨result, hresult, rfl⟩ := run
  have hlog := rateOnlyBridgeStack_log_of_auxiliary (U := U) (oSpec := oSpec) FS
    (hybVerifierMessageImpl (U := U) ambient) (cont (carrier key))
    (by
      convert hprivate (carrier key) using 1
      funext q
      cases q <;> rfl) carrier result hresult
  change [⟨Sum.inr key, carrier key⟩] ++
    filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) result.1.2 = _
  rw [hlog, List.append_nil]

omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
private theorem hyb3RawImpl_run (ambient : QueryImpl oSpec ProbComp)
    (q : (Raw).Domain) (memo : Memo) (log : QueryLog Wide) (carrier : Carrier) :
    (hyb3RawImpl ambient q).run (memo, log, carrier) =
      (fun r => (r.1.1.1, r.1.1.2, log ++ r.1.2, r.2)) <$>
        rateOnlyBridgeStack (U := U) FS (hybVerifierMessageImpl (U := U) ambient)
          ((totalRawCodecImpl (Salt := Salt) q).run memo) carrier := by
  unfold hyb3RawImpl composeLogged
  dsimp only [StateT.run_mk]
  have lift := liftComp_totalRawCodec_run (oSpec := oSpec) (query (spec := Raw) q) memo
  simp only [simulateQ_HasQuery_query] at lift
  rw [← lift]
  simp only [rateOnlyBridgeStack, loggedRun, map_eq_bind_pure_comp, Function.comp_def]

set_option backward.isDefEq.respectTransparency false in
omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
private theorem hyb3RawImpl_codec (ambient : QueryImpl oSpec ProbComp)
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain) (memo : Memo)
    (messages : pSpec.MessagesUpTo q.1.1.castSucc)
    (parse : DuplexSpongeFS.TraceTransform.hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
      q.1 q.2.2.2 = some messages) (log : QueryLog Wide) (carrier : Carrier) {z}
    (run : z ∈ support ((hyb3RawImpl ambient (.inl q)).run (memo, log, carrier))) :
    z.2.2.2 = carrier ∧
      filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.2.2.1 =
        filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log ++
          [⟨Sum.inr ⟨q.1, ((q.2.1, SaltCodec.encode q.2.2.1), messages)⟩,
            carrier ⟨q.1, ((q.2.1, SaltCodec.encode q.2.2.1), messages)⟩⟩] := by
  rw [hyb3RawImpl_run] at run
  simp only [totalRawCodecImpl, totalCodecMemo_run_eq_query_reply q memo messages parse,
    support_map, Set.mem_image] at run
  obtain ⟨result, hresult, rfl⟩ := run
  refine ⟨?_, ?_⟩
  · exact snd_eq_of_mem_support_simulateQ_hybVerifierMessageImpl ambient _ carrier result hresult
  · rw [filterD2SVerifierMessagePlusUnitQueryLog, List.filterMap_append,
      ← filterD2SVerifierMessagePlusUnitQueryLog, ← filterD2SVerifierMessagePlusUnitQueryLog]
    congr 1
    exact bridge_public_then_private (U := U) (Salt := Salt) (pSpec := pSpec) ambient
      ⟨q.1, ((q.2.1, SaltCodec.encode q.2.2.1), messages)⟩ (codecMemoReply q memo)
      (by
        intro response
        convert codecMemoReply_auxiliary q memo response using 1
        funext key
        cases key <;> rfl) carrier result hresult

omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
private theorem hyb3RawImpl_aux_run (ambient : QueryImpl oSpec ProbComp)
    (aux : ((Unit →ₒ U) + unifSpec).Domain) (memo : Memo) (log : QueryLog Wide)
    (carrier : Carrier) :
    (hyb3RawImpl ambient (.inr aux)).run (memo, log, carrier) =
      ((hybVerifierMessageImpl (U := U) ambient) (.inr (.inr aux))).run carrier >>=
        fun r => pure (r.1, memo, log ++ [⟨.inr (.inr aux), r.1⟩], r.2) := by
  simp [hyb3RawImpl, composeLogged, wideTotalCodecImpl, totalRawCodecImpl, QueryImpl.mapStateTBase,
    loggedRun]
  simp only [loggingOracle, QueryImpl.run_withLogging_apply, QueryImpl.id'_apply,
    simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, simulateQ_spec_query,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
private theorem hyb3RawImpl_aux (ambient : QueryImpl oSpec ProbComp)
    (aux : ((Unit →ₒ U) + unifSpec).Domain) (memo : Memo) (log : QueryLog Wide)
    (carrier : Carrier) {z}
    (run : z ∈ support ((hyb3RawImpl ambient (.inr aux)).run (memo, log, carrier))) :
    z.2.1 = memo ∧ z.2.2.2 = carrier ∧
      filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.2.2.1 =
        filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log := by
  rw [hyb3RawImpl_aux_run] at run
  obtain ⟨result, hresult, eq⟩ := (mem_support_bind_iff _ _ _).mp run
  obtain rfl := (mem_support_pure_iff _ _).mp eq
  refine ⟨rfl, hybVerifierMessageImpl_statePreserving ambient _ carrier _ hresult, ?_⟩
  simp only [filterD2SVerifierMessagePlusUnitQueryLog, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil, List.append_nil]


/- The executable rate-only reshaper cannot manufacture a rate-block vector outside the
support of the corresponding verifier message-plus-unit program.  It is the precise bridge needed by
the verifier-round readback: private padding is sampled in `ProbComp`, but the resulting first
`verifierMessageSize` units are still a valid programmed preimage. -/

/- The same support bridge at the public verifier message interface.  This is the form used
by `rateOnly_headAndTail_squeeze_eq_rho`: the live reshaper's blocks are a legal output of the
programmed rate-block construction for the exact preimage selected by the codec fibre. -/

/- Every log produced while evaluating the rate-only private unit sampler disappears under the
public verifier message-log filter.  This is the support form used by the verifier-round proof after
the verifier message reshaper pads its final rate block. -/

/- The full lazy verifier message reshaper is invisible to the public verifier message-log filter.
Its only random step is padding the last partial rate block with
`rateOnlyD2SVerifierMessageIidVector`; every such sample is a private unit query. -/

/- Repackaging private rate blocks into the verifier's verifier message vector adds no public log
entry.  This is the directly usable form for a single `hvmsg` round. -/

omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
private theorem hyb3RawRun_private {A : Type} (ambient : QueryImpl oSpec ProbComp)
    (P : OracleComp Raw A) (privateOnly : IsQueryBoundP P isD2SCodecRequest 0)
    (memo : Memo) (log : QueryLog Wide) (carrier : Carrier) {z}
    (run : z ∈ support ((simulateQ (hyb3RawImpl ambient) P).run (memo, log, carrier))) :
    z.2.1 = memo ∧ z.2.2.2 = carrier ∧
      filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.2.2.1 =
        filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log := by
  induction P using OracleComp.inductionOn generalizing memo log carrier with
  | pure answer =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run
    obtain rfl := run
    exact ⟨rfl, rfl, rfl⟩
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at privateOnly
    have privateQuery : ¬ isD2SCodecRequest q :=
      privateOnly.1.resolve_right (by omega)
    cases q with
    | inl key => exact (privateQuery trivial).elim
    | inr aux =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at run
      obtain ⟨step, hstep, run⟩ := (mem_support_bind_iff _ _ _).mp run
      have first := hyb3RawImpl_aux ambient aux memo log carrier hstep
      have rest := ih step.1
        (by simpa only [ite_eq_right privateQuery] using privateOnly.2 step.1)
        step.2.1 step.2.2.1 step.2.2.2 run
      exact ⟨rest.1.trans first.1, rest.2.1.trans first.2.1, rest.2.2.trans first.2.2⟩

set_option backward.isDefEq.respectTransparency false in
omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
private theorem hyb3RawRun_callback {A : Type} (ambient : QueryImpl oSpec ProbComp)
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain) (memo : Memo)
    (messages : pSpec.MessagesUpTo q.1.1.castSucc)
    (parse : DuplexSpongeFS.TraceTransform.hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
      q.1 q.2.2.2 = some messages)
    (cont : (Raw).Range (.inl q) → OracleComp Raw A)
    (privateOnly : ∀ response, IsQueryBoundP (cont response) isD2SCodecRequest 0)
    (log : QueryLog Wide) (carrier : Carrier) {z}
    (run : z ∈ support ((simulateQ (hyb3RawImpl ambient)
      (query (spec := Raw) (.inl q) >>= cont)).run (memo, log, carrier))) :
    z.2.2.2 = carrier ∧
      filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.2.2.1 =
        filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log ++
          [⟨Sum.inr ⟨q.1, ((q.2.1, SaltCodec.encode q.2.2.1), messages)⟩,
            carrier ⟨q.1, ((q.2.1, SaltCodec.encode q.2.2.1), messages)⟩⟩] := by
  rw [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind] at run
  obtain ⟨step, hstep, run⟩ := (mem_support_bind_iff _ _ _).mp run
  have first := hyb3RawImpl_codec ambient q memo messages parse log carrier hstep
  have rest := hyb3RawRun_private ambient (cont step.1) (privateOnly step.1)
    step.2.1 step.2.2.1 step.2.2.2 run
  exact ⟨rest.2.1.trans first.1, rest.2.2.trans first.2⟩

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A recognized uncached boundary emits one actual callback occurrence, even on memo hits. -/
theorem hyb3StackStep_codec_public (ambient : QueryImpl oSpec ProbComp)
    (state : CanonicalSpongeState U) (qs : QS) (memo : Memo) (carrier : Carrier)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (messages : pSpec.MessagesUpTo out.roundIdx.1.castSucc)
    (bt : backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv state
      (qs.trace.length + 1) = .some out)
    (pop : popRateOnlyTailByInput qs.rateCacheP state = none)
    (image : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (parse : DuplexSpongeFS.TraceTransform.hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
      out.roundIdx out.encodedProverMessages = some messages)
    {z} (run : z ∈ support (hyb3StackStep (T_H := T_H) (T_P := T_P)
      (hybVerifierMessageImpl (U := U) ambient)
      (d2sCodecBridgeImplMemo (Salt := Salt)) (.inr (dsPermQuery state)) qs memo carrier)) :
    z.2 = carrier ∧
      filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.2 =
      [⟨Sum.inr ⟨out.roundIdx, ((out.stmt, SaltCodec.encode out.salt), messages)⟩,
        carrier ⟨out.roundIdx, ((out.stmt, SaltCodec.encode out.salt), messages)⟩⟩] := by
  rw [hyb3StackStep_eq_raw] at run
  simp only [support_map, Set.mem_image] at run
  obtain ⟨raw, hraw, rfl⟩ := run
  have budget := d2sQueryStep_codec_bound_one (dsPermQuery state) qs
  cases lookup : TraceTableOps.inlu qs.trΔ.p state with
  | none =>
    rw [d2sQueryStep_perm_some_miss_rateOnly_run state out qs bt pop image lookup] at hraw budget
    unfold d2sQueryG at hraw budget
    erw [isQueryBoundP_query_bind_iff] at budget
    exact (hyb3RawRun_callback ambient ⟨out.roundIdx, (out.stmt, out.salt,
      out.encodedProverMessages)⟩ memo messages parse _
      (by simpa only [isD2SCodecRequest, ite_true, Nat.sub_self] using budget.2)
      [] carrier hraw)
  | some answer =>
    rw [d2sQueryStep_perm_some_codec_hit_rateOnly state answer out qs bt pop image lookup]
      at hraw budget
    simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc,
      pure_bind, Option.elim_some, OptionT.run_pure, d2sQueryG] at hraw budget
    erw [isQueryBoundP_query_bind_iff] at budget
    exact (hyb3RawRun_callback ambient ⟨out.roundIdx, (out.stmt, out.salt,
      out.encodedProverMessages)⟩ memo messages parse _
      (by simpa only [isD2SCodecRequest, ite_true, Nat.sub_self] using budget.2)
      [] carrier hraw)

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Ordinary forward steps return while preserving the memo, carrier and public log. -/
theorem hyb3StackStep_noResult_returns (ambient : QueryImpl oSpec ProbComp)
    (state : CanonicalSpongeState U) (qs : QS) (memo : Memo) (carrier : Carrier)
    (bt : backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv state
      (qs.trace.length + 1) = .noResult) {z}
    (run : z ∈ support (hyb3StackStep (T_H := T_H) (T_P := T_P)
      (hybVerifierMessageImpl (U := U) ambient)
      (d2sCodecBridgeImplMemo (Salt := Salt)) (.inr (dsPermQuery state)) qs memo carrier)) :
    ∃ answer next, z.1.1 = some ((answer, next), memo) ∧ z.2 = carrier ∧
      filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.2 = [] := by
  rw [hyb3StackStep_eq_raw] at run
  simp only [support_map, Set.mem_image] at run
  obtain ⟨raw, hraw, rfl⟩ := run
  have source := mem_support_of_mem_support_simulateQ_run _ _ _ hraw
  have success := d2sQueryStep_noResult_isSome state qs bt source
  obtain ⟨⟨answer, next⟩, shape⟩ := Option.isSome_iff_exists.mp success
  have fixed := hyb3RawRun_private ambient _
    (d2sQueryStep_noResult_codec_bound_zero state qs bt) memo [] carrier hraw
  refine ⟨answer, next, ?_, fixed.2.1, fixed.2.2⟩
  simp only [shape, Option.map_some, fixed.1]

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Hash steps return while preserving the memo, carrier and public log. -/
theorem hyb3StackStep_hash_returns (ambient : QueryImpl oSpec ProbComp)
    (stmt : StmtIn) (qs : QS) (memo : Memo) (carrier : Carrier) {z}
    (run : z ∈ support (hyb3StackStep (T_H := T_H) (T_P := T_P)
      (hybVerifierMessageImpl (U := U) ambient)
      (d2sCodecBridgeImplMemo (Salt := Salt)) (.inr (dsHashQuery stmt)) qs memo carrier)) :
    ∃ cap next, z.1.1 = some ((cap, next), memo) ∧ z.2 = carrier ∧
      filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.2 = [] := by
  rw [hyb3StackStep_eq_raw] at run
  simp only [support_map, Set.mem_image] at run
  obtain ⟨raw, hraw, rfl⟩ := run
  have source := mem_support_of_mem_support_simulateQ_run _ _ _ hraw
  have success := d2sQueryStep_hash_isSome stmt qs source
  obtain ⟨⟨cap, next⟩, shape⟩ := Option.isSome_iff_exists.mp success
  have fixed := hyb3RawRun_private ambient _
    (d2sQueryStep_hash_codec_bound_zero stmt qs) memo [] carrier hraw
  refine ⟨cap, next, ?_, fixed.2.1, fixed.2.2⟩
  simp only [shape, Option.map_some, fixed.1]

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Nondegenerate recognized source calls return, including inherited table and live-tail hits. -/
theorem hyb3StackStep_codec_returns (ambient : QueryImpl oSpec ProbComp)
    (hnd : NondegenerateRounds pSpec) (state : CanonicalSpongeState U) (qs : QS)
    (memo : Memo) (carrier : Carrier)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (bt : backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv state
      (qs.trace.length + 1) = .some out)
    (image : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    {z} (run : z ∈ support (hyb3StackStep (T_H := T_H) (T_P := T_P)
      (hybVerifierMessageImpl (U := U) ambient)
      (d2sCodecBridgeImplMemo (Salt := Salt)) (.inr (dsPermQuery state)) qs memo carrier)) :
    z.1.1.isSome = true := by
  rw [hyb3StackStep_eq_raw] at run
  simp only [support_map, Set.mem_image] at run
  obtain ⟨raw, hraw, rfl⟩ := run
  have source := mem_support_of_mem_support_simulateQ_run _ _ _ hraw
  have success := d2sQueryStep_codec_isSome hnd state qs out bt image source
  simpa only [Option.isSome_map] using success

set_option backward.isDefEq.respectTransparency false in
omit [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- The native handler's full memo/log/carrier state preserves memo consistency. -/
private theorem hyb3RawImpl_memo_consistent (ambient : QueryImpl oSpec ProbComp)
    (q : (Raw).Domain) (memo : Memo) (log : QueryLog Wide) (carrier : Carrier)
    (hm : MemoConsistent (U := U) carrier memo) {z}
    (run : z ∈ support ((hyb3RawImpl ambient q).run (memo, log, carrier))) :
    MemoConsistent (U := U) z.2.2.2 z.2.1 := by
  rw [hyb3RawImpl_run, support_map] at run
  obtain ⟨r, hr, rfl⟩ := run
  have hs := mem_support_strip_logging (hybVerifierMessageImpl (U := U) ambient)
    (liftComp ((totalRawCodecImpl (Salt := Salt) q).run memo) Wide) carrier r hr
  rw [simulateQ_hybVerifierMessageImpl_liftComp] at hs
  have fixed := snd_eq_of_mem_support_simulateQ_hybVerifierMessageImpl
    ambient _ carrier r hr
  change MemoConsistent (U := U) r.2 r.1.1.2
  rw [fixed]
  cases q with
  | inl key =>
    cases parse : DuplexSpongeFS.TraceTransform.hybEncodedProverMessagesBefore?
        (pSpec := pSpec) (U := U) key.1 key.2.2.2 with
    | none =>
      change (r.1.1, r.2) ∈ support ((simulateQ
        (hybVerifierMessageImplR (oSpec := oSpec) (U := U) ambient)
        ((totalCodecMemoImpl (Salt := Salt) key).run memo)).run carrier) at hs
      rw [totalCodecMemo_run_of_parse_none key memo parse, simulateQ_pure,
        StateT.run_pure, mem_support_pure_iff] at hs
      exact (congrArg (fun v => v.1.2) hs) ▸ hm
    | some messages =>
      change (r.1.1, r.2) ∈ support ((simulateQ
        (hybVerifierMessageImplR (oSpec := oSpec) (U := U) ambient)
        ((totalCodecMemoImpl (Salt := Salt) key).run memo)).run carrier) at hs
      rw [totalCodecMemo_run_eq_query_reply key memo messages parse] at hs
      simp only [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind,
        hybVerifierMessageImplR_verifierMessage_run, pure_bind] at hs
      unfold codecMemoReply at hs
      cases hl : lookupD2SAlgoMemo memo key.1 key.2.1 (SaltCodec.encode key.2.2.1)
          key.2.2.2 with
      | some response =>
        simp only [hl, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hs
        exact (congrArg (fun v => v.1.2) hs) ▸ hm
      | none =>
        simp only [hl, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure] at hs
        obtain ⟨value, hvalue, hfinal⟩ := (mem_support_bind_iff ..).mp hs
        obtain heq := (mem_support_pure_iff ..).mp hfinal
        rw [congrArg (fun v => v.1.2) heq]
        intro entry hentry
        rw [insertD2SAlgoMemo, List.mem_append, List.mem_singleton] at hentry
        rcases hentry with hentry | rfl
        · exact hm entry hentry
        · refine ⟨messages, parse, ?_⟩
          apply deserialize_of_mem_support_uniformDeserializePreimage
          exact (mem_support_of_mem_support_simulateQ_run
              (hybVerifierMessageImplR (oSpec := oSpec) (U := U) ambient) _ carrier hvalue)
  | inr aux =>
    change (r.1.1, r.2) ∈ support
      (((hybVerifierMessageImplR (oSpec := oSpec) (U := U) ambient) (.inr aux)).run carrier >>=
        fun p => pure ((p.1, memo), p.2)) at hs
    obtain ⟨p, _, hfinal⟩ := (mem_support_bind_iff ..).mp hs
    have heq := (mem_support_pure_iff ..).mp hfinal
    exact (congrArg (fun v => v.1.2) heq.symm) ▸ hm


omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Every successful public step inherits memo consistency from its full native execution,
including the actual callback response and final carrier. -/
theorem hyb3StackStep_memo_consistent (ambient : QueryImpl oSpec ProbComp)
    (t : (oSpec + duplexSpongeOracle StmtIn U).Domain)
    (qs : QS) (memo : Memo) (carrier : Carrier)
    (hm : MemoConsistent (U := U) carrier memo) {z}
    (run : z ∈ support (hyb3StackStep
      (hybVerifierMessageImpl (U := U) ambient) (d2sCodecBridgeImplMemo (Salt := Salt))
      t qs memo carrier))
    (answer : (oSpec + duplexSpongeOracle StmtIn U).Range t) (next : QS) (after : Memo)
    (success : z.1.1 = some ((answer, next), after)) :
    MemoConsistent (U := U) z.2 after := by
  cases t with
  | inl q =>
    rw [hyb3StackStep_inl, support_map] at run
    obtain ⟨r, hr, rfl⟩ := run
    have fixed := snd_eq_of_mem_support_simulateQ_hybVerifierMessageImpl ambient _ carrier r hr
    have me : after = memo := (congrArg Prod.snd (Option.some.inj success)).symm
    simpa only [fixed, me] using hm
  | inr q =>
    rw [hyb3StackStep_eq_raw, support_map] at run
    obtain ⟨r, hr, rfl⟩ := run
    have hInv := OracleComp.simulateQ_run_preservesInv (hyb3RawImpl ambient)
      (fun state => MemoConsistent (U := U) state.2.2 state.1)
      (fun t state ht r hr => hyb3RawImpl_memo_consistent ambient t
        state.1 state.2.1 state.2.2 ht hr) _ (memo, [], carrier) hm _ hr
    cases he : r.1 with
    | none => simp only [he, Option.map_none] at success; contradiction
    | some pair =>
      have me : after = r.2.1 :=
        (congrArg Prod.snd (Option.some.inj
          (by simpa only [he, Option.map_some] using success))).symm
      exact me ▸ hInv


end DuplexSpongeFS.KeyLemma
