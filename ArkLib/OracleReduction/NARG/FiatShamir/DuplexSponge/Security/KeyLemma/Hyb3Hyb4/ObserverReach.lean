/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.D2SRateOnlyMonitor.RawStep
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Agreement
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.CacheReachable
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.GlobalScanStep
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyVMsgRound

/-!
# Observer certificates for supported good histories

The raw step directly retains the lookup and cache certificates on good successors.
These support facts apply to arbitrary handlers, including the stateful hybrid implementation.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {StmtIn U Salt : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ} [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Memo" => D2SAlgoMemo StmtIn U δ Salt pSpec
local notation "DIPCarrier" => QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id
local notation "hybVerifierMessageImplₚ" => hybVerifierMessageImpl (U := U)
local notation "CodecBridgeMemo" => d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "hyb3StackStepₚ" => hyb3StackStep (T_H := T_H) (T_P := T_P)
local notation "hyb3Stackₚ" => hyb3Stack (T_H := T_H) (T_P := T_P)

noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)


omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- A certified live cache key has no recorded outgoing edge in either orientation.
Its forward origin excludes an inverse-first edge on a good trace. -/
theorem observer_cache_no_edge
    (observer : D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hgood : ¬ BadEventDS.E observer.normal.state.trace)
    (entry : RateOnlyCacheEntry (U := U))
    (he : entry ∈ observer.normal.state.rateCacheP)
    (answer : CanonicalSpongeState U) :
    ¬ DuplexSpongeFS.Hyb0Hyb1.HasPermEdge observer.normal.state.trace entry.stateIn answer := by
  intro hedge
  obtain ⟨source, horigin⟩ := observer.cacheInvariant.origin entry he
  have hcap := Hyb0Hyb1.capAnchored_of_permutationForwardFirst
    (DuplexSpongeFS.Hyb0Hyb1.permutationForwardFirst_of_mem_getBaseTrace horigin)
  exact observer.cacheInvariant.forwardUnseen entry he answer
    (Hyb0Hyb1.mem_getBaseTrace_permFwd_of_capAnchored hgood hcap hedge)

omit [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Once a covered answer has been fully traversed from its recognized boundary, its
readback is exact. A surviving live-tail alternative contradicts observer cache freshness. -/
theorem covered_response_readback
    (observer : D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hnd : NondegenerateRounds pSpec) (hgood : ¬ BadEventDS.E observer.normal.state.trace)
    (hh : DuplexSpongeFS.Hyb0Hyb1.HashLogFunctional observer.normal.state.trace)
    (expected : Backtrack.BacktrackOutput (δ := δ) (StmtIn := StmtIn)
      (pSpec := pSpec) (U := U))
    (response : Vector U (verifierMessageSize (pSpec := pSpec) expected.roundIdx))
    (boundary finish : CanonicalSpongeState U) (rates : List (Vector U (SpongeSize.R U)))
    (hcoverage : SourceResponseCovered T_H T_P (sourceMemoEntry (Salt := Salt) expected response)
      observer.normal.state.trace observer.normal.state.rateCacheP)
    (hbt : Backtrack.backTrackFwd (δ := δ) (pSpec := pSpec) observer.normal.state.trace
      observer.normal.state.trΔ observer.normal.state.h_inv boundary
      (observer.normal.state.trace.length + 1) = .some expected)
    (hpath : RateOnlySourcePath observer.normal.state.trace boundary rates finish)
    (hlen : rates.length = pSpec.Lᵥᵢ (U := U) expected.roundIdx) :
    (rates.map Vector.toList).flatten.take (verifierMessageSize (pSpec := pSpec) expected.roundIdx)
      = response.toList := by
  have hc := DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover.of_mirrorsQueryLog observer.normal.mirror
  rcases hcoverage with hcomplete | ⟨entry, he, htail⟩
  · exact hcomplete.readback_at_boundary hnd hgood hh observer.normal.state.h_inv hc
      hbt hpath hlen
  · have hp := htail.path_from_boundary hnd hgood hh observer.normal.state.h_inv hc hbt
    obtain ⟨blocks, _, consumed, _, hsplit, hshort⟩ := hp
    have hlength := congrArg List.length hsplit
    rw [Vector.length_toList] at hlength
    simp only [List.length_append, RateOnlyTail.blocks,
      List.length_cons, sourceMemoEntry] at hlength
    have hlt : consumed.length < rates.length := by omega
    obtain ⟨next, hedge⟩ := hshort.edge_of_longer hgood hpath hlt
    exact False.elim (observer_cache_no_edge observer hgood entry he next hedge)

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Exact encoded and decoded answer readback along a complete reachable squeeze path.
All observer, cache, hash-functionality, and memo-consistency premises are discharged from
the history starting at the actual empty D2S state. -/
theorem reachable_response_readback
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (kc kc' : DIPCarrier)
    (qs : QState)
    (memo : Memo)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) (default, [], kc)
      (qs, memo, kc'))
    (hnd : NondegenerateRounds pSpec) (hgood : ¬ BadEventDS.E qs.trace)
    (expected : Backtrack.BacktrackOutput (δ := δ) (StmtIn := StmtIn)
      (pSpec := pSpec) (U := U))
    (msgs : pSpec.MessagesUpTo expected.roundIdx.1.castSucc)
    (boundary answer finish : CanonicalSpongeState U) (rates : List (Vector U (SpongeSize.R U)))
    (hbt : Backtrack.backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv
      boundary (qs.trace.length + 1) = .some expected)
    (hhit : TraceTableOps.inlu qs.trΔ.p boundary = some answer)
    (himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      expected = true)
    (hparse : TraceTransform.hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
      expected.roundIdx expected.encodedProverMessages = some msgs)
    (hpath : RateOnlySourcePath qs.trace boundary rates finish)
    (hlen : rates.length = pSpec.Lᵥᵢ (U := U) expected.roundIdx) :
    ∃ response : Vector U (verifierMessageSize (pSpec := pSpec) expected.roundIdx),
      (rates.map Vector.toList).flatten.take
          (verifierMessageSize (pSpec := pSpec) expected.roundIdx)
        = response.toList ∧
      (Codec.instDeserializeChallenge (pSpec := pSpec) (U := U) expected.roundIdx).deserialize
        response = kc'
          ⟨expected.roundIdx, ((expected.stmt, SaltCodec.encode expected.salt), msgs)⟩ := by
  have hm := TraceNabla.MirrorsQueryLog_empty_nil (T_H := T_H) (T_P := T_P)
    (StmtIn := StmtIn) (U := U)
  have hc := CacheSourceInvariant.empty (T_H := T_H) (T_P := T_P)
    ([] : Memo) []
  have hmemo : MemoConsistent (U := U) kc ([] : Memo) := by
    intro e he
    cases he
  obtain ⟨response, hcoverage, hdecode⟩ :=
    consistent_sourceCoverage_of_reachable_table_hit oSpecImpl history rfl hm hc hmemo
      hnd hgood boundary answer expected msgs hbt hhit himg hparse
  have hh := (supported_history_facts oSpecImpl history).hash hm
    (by intro stmt cap cap' he; cases he)
  obtain ⟨observer, hobs⟩ := (supported_history_facts oSpecImpl history).observer
    ⟨D2SRateOnlyObserverState.initial, rfl⟩ hgood
  change observer.normal.state = qs at hobs
  subst qs
  exact ⟨response, covered_response_readback observer hnd hgood hh expected response
    boundary finish rates hcoverage hbt hpath hlen, hdecode⟩

-- Connect the dependent squeeze output to source readback at its recovered history.
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A successful verifier message squeeze from a reachable state returns the sampled ideal-oracle
value on a good final trace. The round scan identifies the BackTrack key at entry; its
persistence, the materialized path, and the returned bytes follow from execution. -/
theorem reachable_squeeze_response
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (kc₀ kc : DIPCarrier)
    (qs : QState)
    (memo : Memo)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) (default, [], kc₀)
      (qs, memo, kc))
    (hnd : NondegenerateRounds pSpec)
    (expected : Backtrack.BacktrackOutput (δ := δ) (StmtIn := StmtIn)
      (pSpec := pSpec) (U := U))
    (msgs : pSpec.MessagesUpTo expected.roundIdx.1.castSucc)
    (sponge : CanonicalDuplexSponge U)
    (hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U))
    (hbt : Backtrack.backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv
      sponge.state (qs.trace.length + 1) = .some expected)
    (himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      expected = true)
    (hparse : TraceTransform.hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
      expected.roundIdx expected.encodedProverMessages = some msgs) :
    ∀ z ∈ support (hyb3Stackₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (permWide (oSpec := oSpec) (StmtIn := StmtIn)
        (DuplexSponge.squeeze sponge (verifierMessageSize (pSpec := pSpec) expected.roundIdx)))
      qs memo kc),
      ∀ answer next memo', z.1.1 = some ((answer, next), memo') →
        ¬ BadEventDS.E next.trace →
        (Codec.instDeserializeChallenge (pSpec := pSpec) (U := U) expected.roundIdx).deserialize
          answer.1 = z.2
            ⟨expected.roundIdx, ((expected.stmt, SaltCodec.encode expected.salt), msgs)⟩ := by
  intro z hz answer next memo' he hgood
  obtain ⟨hrun, execution⟩ := hyb3Stack_success_certificate oSpecImpl _ qs memo kc
    z hz answer next memo' he
  have hm := (supported_history_facts oSpecImpl history).mirror TraceNabla.MirrorsQueryLog_empty_nil
  have hsource : RecordedSourceFiring T_H T_P expected next.trace sponge.state := by
    have hz' := hz
    rw [rateOnly_duplexSqueeze_split_of_eq sponge _
      (hnd.verifierMessageSize_ne_zero expected.roundIdx) hpos, permWide_bind,
      permWide_query] at hz'
    exact hyb3Stack_query_sourceFiring oSpecImpl sponge.state _ qs memo kc expected
      hm hbt z hz' answer next memo' he
  have hmfinal := (supported_history_facts oSpecImpl (history.trans hrun)).mirror
    TraceNabla.MirrorsQueryLog_empty_nil
  have hbtFinal := hsource.reconstruct next.trΔ next.h_inv
    (DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover.of_mirrorsQueryLog hmfinal) hgood
  obtain ⟨rates, hpath, hlen, hread, _, _, _⟩ := SpongeExecution.squeeze_sourcePath
    (verifierMessageSize (pSpec := pSpec) expected.roundIdx) sponge sponge.state [] .nil
    execution
  have hLV : pSpec.Lᵥᵢ (U := U) expected.roundIdx = duplexOpQueryCount (SpongeSize.R U)
    (SpongeSize.R U)
      (verifierMessageSize (pSpec := pSpec) expected.roundIdx) := by
    have : NeZero (SpongeSize.R U) := ⟨(SpongeSize.R_pos U).ne'⟩
    change pSpec.numPermQueriesVerifierMessage (U := U) expected.roundIdx = _
    rw [duplexOpQueryCount_eq_div (SpongeSize.R U)
      (verifierMessageSize (pSpec := pSpec) expected.roundIdx) (SpongeSize.R U) le_rfl]
    exact numPermQueriesVerifierMessage_eq_div (pSpec := pSpec) expected.roundIdx
  have hpositive : 0 < rates.length := by
    obtain ⟨j, hj⟩ :=
      Nat.exists_eq_succ_of_ne_zero (hnd.verifierMessageSize_ne_zero expected.roundIdx)
    rw [hpos, hj, duplexOpQueryCount_succ, ite_eq_left rfl] at hlen
    omega
  rw [hpos, ← hLV] at hlen
  obtain ⟨first, hedge⟩ := RateOnlySourcePath.edge_of_longer hgood
    (.nil (start := sponge.state)) hpath (by simpa using hpositive)
  have hfirst : TraceTableOps.inlu next.trΔ.p sponge.state = some first := by
    obtain ⟨observer, hobs⟩ := (supported_history_facts oSpecImpl
      (history.trans hrun)).observer ⟨D2SRateOnlyObserverState.initial, rfl⟩ hgood
    change observer.normal.state = next at hobs
    subst next
    exact (observer.tableExact.permExact _ _ (observer.normal.mirror.2 _ _ |>.mp hedge)).1
  obtain ⟨response, hresponse, hdecode⟩ := reachable_response_readback oSpecImpl
    kc₀ z.2 next memo' (history.trans hrun) hnd hgood expected msgs
    sponge.state first answer.2.state rates hbtFinal hfirst himg hparse
    (by simpa only [List.nil_append] using hpath) hlen
  have hdrop : sponge.state.rateSegment.toList.drop (SpongeSize.R U) = [] :=
    List.drop_eq_nil_of_le (by simp)
  rw [hpos, hdrop, List.nil_append, hresponse] at hread
  have heq : answer.1 = response := Vector.toList_inj.mp hread
  exact heq ▸ hdecode

-- Recover cache-key absence from execution, then apply the shared native source facts.
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- At a recognized verifier message boundary of a good reachable execution, the real dispatcher
returns and emits exactly one public verifier message occurrence. Cache-key absence is derived from
source provenance, so arbitrary unrelated inherited cache tails are permitted. -/
theorem reachable_verifierMessage_step
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (kc₀ kc : DIPCarrier)
    (qs : QState)
    (memo : Memo)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl) (default, [], kc₀)
      (qs, memo, kc))
    (hnd : NondegenerateRounds pSpec) (hgood : ¬ BadEventDS.E qs.trace)
    (state : CanonicalSpongeState U)
    (out : Backtrack.BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (msgs : pSpec.MessagesUpTo out.roundIdx.1.castSucc)
    (hbt : Backtrack.backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv
      state (qs.trace.length + 1) = .some out)
    (himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (hparse : TraceTransform.hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
      out.roundIdx out.encodedProverMessages = some msgs) :
    ∀ z ∈ support (hyb3StackStepₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (Sum.inr (dsPermQuery state)) qs memo kc),
      z.1.1.isSome = true ∧ z.2 = kc ∧
      filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.2 =
        [⟨Sum.inr ⟨out.roundIdx,
          ((out.stmt, SaltCodec.encode (Salt := Salt) out.salt), msgs)⟩,
          kc ⟨out.roundIdx, ((out.stmt, SaltCodec.encode (Salt := Salt) out.salt), msgs)⟩⟩] := by
  intro z hz
  have facts := supported_history_facts oSpecImpl history
  have hm := facts.mirror TraceNabla.MirrorsQueryLog_empty_nil
  have hc := facts.cache TraceNabla.MirrorsQueryLog_empty_nil (CacheSourceInvariant.empty _ [])
  have hcache := hc.pop_none_of_backTrackFwd_some hnd hgood qs.h_inv
    (DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover.of_mirrorsQueryLog hm) hbt
  exact ⟨hyb3StackStep_codec_returns oSpecImpl hnd state qs memo kc out hbt himg hz,
    hyb3StackStep_codec_public oSpecImpl state qs memo kc out msgs
      hbt hcache himg hparse hz⟩

/-! ## Segment execution certificates

One induction for each segment jointly proves success and its exact public log. The
only goodness premise concerns the retained terminal trace of that supported execution.
-/

section SegmentCertificates

variable {ι : Type} {oSpec : OracleSpec ι}


omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Absorption away from verifier message boundaries succeeds, preserves its memo and
carrier, and emits no public verifier message entries on every good retained terminal trace. -/
theorem hyb3TerminalObserver_absorb_certificate
    (oSpecImpl : QueryImpl oSpec ProbComp) (stmt : StmtIn) (ls : List U)
    (sponge : CanonicalDuplexSponge U) (qs : QState) (memo : Memo)
    (kc : DIPCarrier)
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (hm : qs.trΔ.MirrorsQueryLog qs.trace)
    (hs : Backtrack.HonestScanPrefix (DuplexSpongeFS.Hyb0Hyb1.forwardIndexNabla qs.trace qs.trΔ)
      stmt rem sponge.state)
    (hno : ∀ k < duplexOpQueryCount (SpongeSize.R U) sponge.absorbPos ls.length,
      ∀ i ∈ Backtrack.verifierMessageIdxList (pSpec := pSpec),
        Backtrack.exactFitBlocks (U := U) (δ := δ) i ≠ rem.length + k + 1) :
    ∀ z ∈ support (hyb3TerminalObserver oSpecImpl
      (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.absorb sponge ls)) qs memo kc),
      ¬ BadEventDS.E z.2.trace →
        ∃ answer next, z.1.1.1 = some ((answer, next), memo) ∧ z.1.2 = kc ∧
          filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.1.2 = [] := by
  induction ls generalizing sponge qs memo kc rem with
  | nil =>
    intro z hz hgood
    rw [duplexAbsorb_nil, permWide_pure, hyb3TerminalObserver_pure] at hz
    obtain rfl := (mem_support_pure_iff _ _).mp hz
    exact ⟨_, _, rfl, rfl, rfl⟩
  | cons x xs ih =>
    intro z hz hgood
    obtain ⟨extra, hextra⟩ := hyb3TerminalObserver_trace_prefix oSpecImpl _ qs memo kc z hz
    have hgood0 : ¬ BadEventDS.E qs.trace :=
      DuplexSpongeFS.Hyb0Hyb1.not_E_prefix (by rwa [hextra])
    by_cases hpos : (sponge.absorbPos : ℕ) = (SpongeSize.R U)
    · rw [duplexAbsorb_cons_of_eq sponge x xs hpos, permWide_bind] at hz
      change z ∈ support (hyb3StackStepₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
        (Sum.inr (dsPermQuery sponge.state)) qs memo kc >>= _) at hz
      obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [List.length_cons, hpos, duplexOpQueryCount, ite_eq_left rfl] at hno
      obtain ⟨first, mid, hv, hcarrier, hlog⟩ := hyb3StackStep_nonboundary_scan
        oSpecImpl qs memo kc hgood0 hs (by simpa using hno 0 (by omega)) p hp
      change CanonicalSpongeState U at first
      simp only [hv] at hz
      obtain ⟨q, hq, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      obtain rfl := (mem_support_pure_iff _ _).mp hz
      obtain ⟨later, hlater⟩ := hyb3TerminalObserver_trace_prefix oSpecImpl _ mid memo p.2 q hq
      have hgoodMid : ¬ BadEventDS.E mid.trace :=
        DuplexSpongeFS.Hyb0Hyb1.not_E_prefix (by rwa [hlater])
      have hraw := hyb3StackStep_duplex_raw_support oSpecImpl (dsPermQuery sponge.state)
        qs memo kc p hp first mid memo hv
      have hm' := d2sQueryStep_mirrors (dsPermQuery sponge.state) qs hm _ hraw first mid rfl
      have hs' := hyb3StackStep_forward_scan oSpecImpl sponge.state qs memo hm hs kc
        p hp first mid memo hv hgoodMid
      have hcap : (SpongeState.modify first (Vector.set · 0 x (SpongeSize.N_pos
        U))).capacitySegment =
          first.capacitySegment := by
        rw [spongeState_modify_canonical]
        exact capacitySegment_set_of_lt_R first x (SpongeSize.N_pos U) (SpongeSize.R_pos U)
      have hone : 1 < (SpongeSize.R U) + 1 := by have := (SpongeSize.R_pos U); omega
      obtain ⟨answer, next, he, hk, hl⟩ :=
        ih (⟨SpongeState.modify first (Vector.set · 0 x (SpongeSize.N_pos U)),
          1, Fin.last (SpongeSize.R U)⟩ : CanonicalDuplexSponge U)
        mid memo p.2 ((sponge.state, first) :: rem) hm'
        (rateOnly_honestScanPrefix_congr_cap hs' hcap) (by
          intro k hk i hi
          simp only [Fin.val_one', Nat.mod_eq_of_lt hone] at hk
          simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using hno (k + 1) (by omega) i hi) q hq hgood
      refine ⟨answer, next, he, hk.trans hcarrier, ?_⟩
      simpa only [filterD2SVerifierMessagePlusUnitQueryLog_append, hlog, List.nil_append]
        using hl
    · rw [duplexAbsorb_cons_of_ne sponge x xs hpos] at hz
      have hlt : sponge.absorbPos < Fin.last (SpongeSize.R U) := by
        rw [Fin.lt_def, Fin.val_last]
        have := sponge.absorbPos.isLt
        omega
      have hcap : (SpongeState.modify sponge.state
          (Vector.set · (sponge.absorbPos : ℕ) x)).capacitySegment =
          sponge.state.capacitySegment := by
        rw [spongeState_modify_canonical]
        exact capacitySegment_set_of_lt_R sponge.state x
          (lt_trans hlt (SpongeSize.R_lt_N (U := U))) hlt
      exact ih (⟨SpongeState.modify sponge.state
        (Vector.set · (sponge.absorbPos : ℕ) x (lt_trans hlt (SpongeSize.R_lt_N (U := U)))),
        sponge.absorbPos + 1, Fin.last (SpongeSize.R U)⟩ : CanonicalDuplexSponge U) qs memo kc
          rem hm
        (rateOnly_honestScanPrefix_congr_cap hs hcap) (by
          intro k hk
          apply hno k
          simpa only [List.length_cons, duplexOpQueryCount, ite_eq_right hpos,
            Fin.val_add_one_of_lt hlt] using hk) z hz hgood

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A partial answer squeeze succeeds, preserves its memo and carrier, and has no public
verifier message entries on every good observed terminal trace. -/
theorem hyb3TerminalObserver_partial_squeeze_certificate
    (oSpecImpl : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (out : Backtrack.BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (start : CanonicalSpongeState U) (len : ℕ) (sponge : CanonicalDuplexSponge U)
    (qs : QState) (memo : Memo) (kc : DIPCarrier)
    (rates : List (Vector U (SpongeSize.R U))) (hm : qs.trΔ.MirrorsQueryLog qs.trace)
    (hf : RecordedSourceFiring T_H T_P out qs.trace start)
    (hp : RateOnlySourcePath qs.trace start rates sponge.state)
    (hpositive : 0 < rates.length)
    (hbound : rates.length + duplexOpQueryCount (SpongeSize.R U) sponge.squeezePos len ≤
      pSpec.Lᵥᵢ (U := U) out.roundIdx) :
    ∀ z ∈ support (hyb3TerminalObserver oSpecImpl
      (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.squeeze sponge len)) qs memo kc),
      ¬ BadEventDS.E z.2.trace →
        ∃ answer next, z.1.1.1 = some ((answer, next), memo) ∧ z.1.2 = kc ∧
          filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.1.2 = [] := by
  induction len generalizing sponge qs memo kc rates with
  | zero =>
    intro z hz hgood
    rw [duplexSqueeze_zero, permWide_pure, hyb3TerminalObserver_pure] at hz
    obtain rfl := (mem_support_pure_iff _ _).mp hz
    exact ⟨_, _, rfl, rfl, rfl⟩
  | succ len ih =>
    intro z hz hgood
    obtain ⟨extra, hextra⟩ := hyb3TerminalObserver_trace_prefix oSpecImpl _ qs memo kc z hz
    have hgood0 : ¬ BadEventDS.E qs.trace :=
      DuplexSpongeFS.Hyb0Hyb1.not_E_prefix (by rwa [hextra])
    by_cases hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U)
    · rw [duplexSqueeze_succ_of_eq sponge len hpos, permWide_bind] at hz
      change z ∈ support (hyb3StackStepₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
        (Sum.inr (dsPermQuery sponge.state)) qs memo kc >>= _) at hz
      obtain ⟨p, hps, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have hbound' := hbound
      rw [hpos, duplexOpQueryCount, ite_eq_left rfl] at hbound'
      obtain ⟨first, mid, hv, hcarrier, hlog⟩ :=
        hyb3StackStep_partial_response oSpecImpl hnd qs memo kc
        hgood0 (DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover.of_mirrorsQueryLog hm)
        hf hp hpositive (by omega) p hps
      have hpath := hyb3StackStep_forward_sourcePath oSpecImpl qs memo kc
        start sponge.state rates hp p hps first mid memo hv
      have hraw := hyb3StackStep_duplex_raw_support oSpecImpl (dsPermQuery sponge.state)
        qs memo kc p hps first mid memo hv
      have hm' := d2sQueryStep_mirrors (dsPermQuery sponge.state) qs hm _ hraw first mid rfl
      have hstep : Hyb3SupportedStep oSpecImpl (qs, memo, kc) (mid, memo, p.2) :=
        ⟨Sum.inr (dsPermQuery sponge.state), p, hps, first, hv, rfl⟩
      obtain ⟨suffix, hsuffix⟩ := trace_prefix_of_supported_history oSpecImpl (.single hstep)
      have hf' : RecordedSourceFiring T_H T_P out mid.trace start := by
        rw [← hsuffix]; exact hf.append suffix
      simp only [hv] at hz
      obtain ⟨q, hq, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      obtain rfl := (mem_support_pure_iff _ _).mp hz
      change q ∈ support (hyb3TerminalObserver oSpecImpl
        (permWide (oSpec := oSpec) (StmtIn := StmtIn) _) mid memo p.2) at hq
      simp only [permWide_bind, permWide_pure] at hq
      rw [hyb3TerminalObserver_bind_pure, support_map] at hq
      obtain ⟨r, hr, hrq⟩ := hq
      subst q
      have hone : 1 < (SpongeSize.R U) + 1 := by have := (SpongeSize.R_pos U); omega
      obtain ⟨answer, next, he, hk, hl⟩ :=
        ih ⟨first, 0, (0 : Fin ((SpongeSize.R U) + 1)) + 1⟩ mid memo p.2
        (rates ++ [first.rateSegment]) hm' hf' hpath (by simp) (by
          simp only [List.length_append, List.length_singleton, Fin.val_add,
            Fin.val_zero, Fin.val_one', Nat.zero_add, Nat.mod_eq_of_lt hone]
          omega) r hr hgood
      simp only [he, Option.map_some]
      refine ⟨_, next, rfl, hk.trans hcarrier, ?_⟩
      simpa only [filterD2SVerifierMessagePlusUnitQueryLog_append, hlog, List.nil_append]
        using hl
    · rw [duplexSqueeze_succ_of_ne sponge len hpos] at hz
      simp only [permWide_bind, permWide_pure] at hz
      rw [hyb3TerminalObserver_bind_pure, support_map] at hz
      obtain ⟨r, hr, hrz⟩ := hz
      subst z
      have hlt : sponge.squeezePos < Fin.last (SpongeSize.R U) := by
        rw [Fin.lt_def, Fin.val_last]
        have := sponge.squeezePos.isLt
        omega
      obtain ⟨answer, next, he, hk, hl⟩ :=
        ih ⟨sponge.state, 0, sponge.squeezePos + 1⟩ qs memo kc rates hm hf hp hpositive
        (by simpa only [duplexOpQueryCount, ite_eq_right hpos, Fin.val_add_one_of_lt hlt] using
          hbound)
        r hr hgood
      simp only [he, Option.map_some]
      exact ⟨_, next, rfl, hk, hl⟩

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A complete recognized verifier message squeeze succeeds and emits exactly its ideal
verifier message occurrence on a good terminal trace. Reachability supplies cache provenance. -/
theorem hyb3TerminalObserver_verifierMessage_certificate
    (oSpecImpl : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (kc₀ kc : DIPCarrier) (qs : QState) (memo : Memo)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
      (default, [], kc₀) (qs, memo, kc))
    (out : Backtrack.BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (msgs : pSpec.MessagesUpTo out.roundIdx.1.castSucc)
    (sponge : CanonicalDuplexSponge U) (hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U))
    (hbt : Backtrack.backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv
      sponge.state (qs.trace.length + 1) = .some out)
    (himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (hparse : TraceTransform.hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
      out.roundIdx out.encodedProverMessages = some msgs) :
    ∀ z ∈ support (hyb3TerminalObserver oSpecImpl
      (permWide (oSpec := oSpec) (StmtIn := StmtIn)
        (DuplexSponge.squeeze sponge
          (verifierMessageSize (pSpec := pSpec) out.roundIdx))) qs memo kc),
      ¬ BadEventDS.E z.2.trace → z.1.1.1.isSome = true ∧ z.1.2 = kc ∧
        filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.1.2 =
          [⟨Sum.inr ⟨out.roundIdx, ((out.stmt, SaltCodec.encode out.salt), msgs)⟩,
            kc ⟨out.roundIdx, ((out.stmt, SaltCodec.encode out.salt), msgs)⟩⟩] := by
  intro z hz hgood
  obtain ⟨extra, hextra⟩ := hyb3TerminalObserver_trace_prefix oSpecImpl _ qs memo kc z hz
  have hgood0 : ¬ BadEventDS.E qs.trace :=
    DuplexSpongeFS.Hyb0Hyb1.not_E_prefix (by rwa [hextra])
  have hm := (supported_history_facts oSpecImpl history).mirror TraceNabla.MirrorsQueryLog_empty_nil
  generalize hlen : verifierMessageSize (pSpec := pSpec) out.roundIdx = count at z hz
  obtain ⟨len, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show count ≠ 0 from fun h => hnd.verifierMessageSize_ne_zero out.roundIdx (hlen.trans h))
  rw [duplexSqueeze_succ_of_eq sponge len hpos, permWide_bind] at hz
  change z ∈ support (hyb3StackStepₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
    (Sum.inr (dsPermQuery sponge.state)) qs memo kc >>= _) at hz
  obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have hfirst := reachable_verifierMessage_step oSpecImpl kc₀ kc qs memo history hnd hgood0
    sponge.state out msgs hbt himg hparse p hp
  cases hv : p.1.1 with
  | none => simp [hv] at hfirst
  | some pair =>
    have hraw := hyb3StackStep_duplex_raw_support oSpecImpl (dsPermQuery sponge.state)
      qs memo kc p hp pair.1.1 pair.1.2 pair.2 hv
    have ht := ProverTransform.d2sQueryStep_trace_append (dsPermQuery sponge.state) qs _ hraw
      pair.1.1 pair.1.2 rfl
    have hf : RecordedSourceFiring T_H T_P out pair.1.2.trace sponge.state := by
      rw [ht]
      exact RecordedSourceFiring.of_query qs.trace qs.trΔ qs.h_inv
        (DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover.of_mirrorsQueryLog hm)
        sponge.state pair.1.1 out hbt
    have hpath := hyb3StackStep_forward_sourcePath oSpecImpl qs memo kc
      sponge.state sponge.state [] .nil p hp pair.1.1 pair.1.2 pair.2 hv
    have hmirror := d2sQueryStep_mirrors (dsPermQuery sponge.state) qs hm _ hraw
      pair.1.1 pair.1.2 rfl
    simp only [hv] at hz
    obtain ⟨q, hq, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain rfl := (mem_support_pure_iff _ _).mp hz
    change q ∈ support (hyb3TerminalObserver oSpecImpl
      (permWide (oSpec := oSpec) (StmtIn := StmtIn) _) pair.1.2 pair.2 p.2) at hq
    simp only [permWide_bind, permWide_pure] at hq
    rw [hyb3TerminalObserver_bind_pure, support_map] at hq
    obtain ⟨r, hr, hrq⟩ := hq
    subst q
    have hcount := rateOnlyDuplexOpQueryCount_rate_eq_Lvi (U := U) out.roundIdx
    rw [hlen, duplexOpQueryCount, ite_eq_left rfl] at hcount
    have hone : 1 < (SpongeSize.R U) + 1 := by have := (SpongeSize.R_pos U); omega
    obtain ⟨answer, next, he, hk, hl⟩ :=
      hyb3TerminalObserver_partial_squeeze_certificate oSpecImpl hnd out sponge.state len
      ⟨pair.1.1, 0, (0 : Fin ((SpongeSize.R U) + 1)) + 1⟩ pair.1.2 pair.2 p.2
      [pair.1.1.rateSegment] hmirror hf (by simpa only [List.nil_append] using hpath)
      (by simp) (by
        simpa only [List.length_singleton, Fin.val_add, Fin.val_zero, Fin.val_one',
          Nat.zero_add, Nat.mod_eq_of_lt hone] using hcount.le) r hr hgood
    refine ⟨?_, hk.trans hfirst.2.1, ?_⟩
    · simp only [he, Option.map_some, Option.isSome_some]
    · simpa only [filterD2SVerifierMessagePlusUnitQueryLog_append, hl, List.append_nil]
        using hfirst.2.2

end SegmentCertificates


end DuplexSpongeFS.KeyLemma
