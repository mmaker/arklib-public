/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.ObserverReach
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.InheritedLayout
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.GlobalWalkStart
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Agreement

/-!
# Verifier agreement on good terminal traces

The terminal observer from `CacheReachable` retains the last successful D2S state on abort.
Its segment certificates combine successful public logs with non-abort on good traces;
these assemble into agreement with the ideal verifier transcript.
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
  {ι : Type} {oSpec : OracleSpec ι}

noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)
local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Memo" => D2SAlgoMemo StmtIn U δ Salt pSpec

omit [DecidableEq U] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Salt absorption ends before every protocol verifier message boundary. -/
theorem salt_absorb_nonboundary (cap : Vector U (SpongeSize.C U)) (salt : Vector U δ) :
    ∀ k < duplexOpQueryCount (SpongeSize.R U)
        (rateOnlyStartSponge (U := U) cap).absorbPos salt.toList.length,
      ∀ j ∈ Backtrack.verifierMessageIdxList (pSpec := pSpec),
        Backtrack.exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) j ≠ k + 1 := by
  intro k hk
  apply Backtrack.hno_salt (pSpec := pSpec) (δ := δ)
  rw [← rateOnlySchedAt_eq_walkPos (pSpec := pSpec) (U := U), rateOnlySchedAt_zero,
    initialScheduleState]
  have h0 : ((rateOnlyStartSponge (U := U) cap).absorbPos : ℕ) = 0 := rfl
  simpa only [h0, Vector.length_toList] using Nat.succ_le_of_lt hk

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A recorded hash root makes salt absorption non-aborting on good terminal traces,
without any freshness requirement on the inherited state. -/
theorem hyb3TerminalObserver_salt_isSome
    (oSpecImpl : QueryImpl oSpec ProbComp) (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn)
    (salt : Vector U δ) (qs : QState) (memo : Memo)
    (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (hm : qs.trΔ.MirrorsQueryLog qs.trace)
    (hh : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ qs.trace) :
    ∀ z ∈ support (hyb3TerminalObserver oSpecImpl
      (permWide (oSpec := oSpec) (StmtIn := StmtIn)
        (DuplexSponge.absorb (rateOnlyStartSponge (U := U) cap) salt.toList)) qs memo kc),
      ¬ BadEventDS.E z.2.trace → z.1.1.1.isSome = true := by
  intro z hz hgood
  obtain ⟨extra, hextra⟩ := hyb3TerminalObserver_trace_prefix oSpecImpl _ qs memo kc z hz
  have hgood0 : ¬ BadEventDS.E qs.trace :=
    DuplexSpongeFS.Hyb0Hyb1.not_E_prefix (by rwa [hextra])
  have hs : Backtrack.HonestScanPrefix
      (DuplexSpongeFS.Hyb0Hyb1.forwardIndexNabla qs.trace qs.trΔ)
      stmt [] (rateOnlyStartSponge (U := U) cap).state := by
    apply honestScanPrefix_of_recorded_hash qs.h_inv
      (DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover.of_mirrorsQueryLog hm) hgood0
    simpa only [show (rateOnlyStartSponge (U := U) cap).state.capacitySegment = cap from
      CanonicalSpongeState.capacitySegment_startState cap (by simp)] using hh
  obtain ⟨_, _, he, _, _⟩ :=
    hyb3TerminalObserver_absorb_certificate oSpecImpl stmt salt.toList _ qs memo kc [] hm hs
      (by simpa only [List.length_nil, Nat.zero_add] using
        salt_absorb_nonboundary (pSpec := pSpec) cap salt) z hz hgood
  simp only [he, Option.isSome_some]

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Successful salt initialization at a recorded root preserves the carrier and emits
no public verifier message entries, including when the hash root was inherited. -/
theorem hyb3Stack_salt_silent
    (oSpecImpl : QueryImpl oSpec ProbComp) (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn)
    (salt : Vector U δ) (qs : QState) (memo : Memo)
    (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (hm : qs.trΔ.MirrorsQueryLog qs.trace)
    (hh : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ qs.trace) :
    ∀ z ∈ support (hyb3Stack (T_H := T_H) (T_P := T_P)
      (hybVerifierMessageImpl (oSpec := oSpec) (U := U) oSpecImpl)
      (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      (permWide (oSpec := oSpec) (StmtIn := StmtIn)
        (DuplexSponge.absorb (rateOnlyStartSponge (U := U) cap) salt.toList)) qs memo kc),
      ∀ answer next memo', z.1.1 = some ((answer, next), memo') →
        ¬ BadEventDS.E next.trace → memo' = memo ∧ z.2 = kc ∧
          filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.2 = [] := by
  intro z hz answer next memo' he hgood
  have hrun := (hyb3Stack_success_certificate oSpecImpl _ qs memo kc z hz answer next memo' he).1
  obtain ⟨extra, hextra⟩ := trace_prefix_of_supported_history oSpecImpl hrun
  have hgood0 : ¬ BadEventDS.E qs.trace :=
    DuplexSpongeFS.Hyb0Hyb1.not_E_prefix (by rwa [hextra])
  have hs : Backtrack.HonestScanPrefix
      (DuplexSpongeFS.Hyb0Hyb1.forwardIndexNabla qs.trace qs.trΔ)
      stmt [] (rateOnlyStartSponge (U := U) cap).state := by
    apply honestScanPrefix_of_recorded_hash qs.h_inv
      (DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover.of_mirrorsQueryLog hm) hgood0
    simpa only [show (rateOnlyStartSponge (U := U) cap).state.capacitySegment = cap from
      CanonicalSpongeState.capacitySegment_startState cap (by simp)] using hh
  have hz' := hyb3TerminalObserver_supported_success oSpecImpl _ qs memo kc
    z hz answer next memo' he
  obtain ⟨_, _, he', hk, hl⟩ :=
    hyb3TerminalObserver_absorb_certificate oSpecImpl stmt salt.toList _ qs memo kc [] hm hs
      (by simpa only [List.length_nil, Nat.zero_add] using
        salt_absorb_nonboundary (pSpec := pSpec) cap salt) (z, next) hz' hgood
  exact ⟨congrArg Prod.snd (Option.some.inj (he.symm.trans he')), hk, hl⟩

-- The support decomposition carries dependent transcript and state types through two runners.
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- The post-hash verifier walk agrees with the ideal transcript and public log on
good terminal traces, while preserving the initial carrier. -/
theorem hyb3TerminalObserver_afterStart_agreement
    (oSpecImpl : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (qs : QState) (memo : Memo)
      (kc₀ kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
      (default, [], kc₀) (qs, memo, kc))
    (hh : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ qs.trace) :
    ∀ z ∈ support (hyb3TerminalObserver oSpecImpl
      (rateOnlyWalkAfterStart (oSpec := oSpec) cap π) qs memo kc),
      ¬ BadEventDS.E z.2.trace →
      ∃ answer next memo', z.1.1.1 = some ((answer, next), memo') ∧ z.1.2 = kc ∧
        answer.2 = (fsDerivedAux (oSpec := oSpec) (U := U) kc
          (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 (Fin.last n)).1 ∧
        filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.1.2 =
          filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U)
            (fsDerivedAux (oSpec := oSpec) (U := U) kc
              (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 (Fin.last n)).2 := by
  intro z hz hgood
  rw [rateOnlyWalkAfterStart, hyb3TerminalObserver_bind] at hz
  obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have hm := (supported_history_facts oSpecImpl history).mirror TraceNabla.MirrorsQueryLog_empty_nil
  cases hv : p.1.1.1 with
  | none =>
    simp only [hv, support_pure, Set.mem_singleton_iff] at hz
    subst z
    have ht := hyb3TerminalObserver_salt_isSome oSpecImpl cap stmt π.1 qs memo kc hm hh
      p hp hgood
    simp [hv] at ht
  | some pair =>
    have hps : p.1 ∈ support (hyb3Stack (T_H := T_H) (T_P := T_P)
        (hybVerifierMessageImpl (oSpec := oSpec) (U := U) oSpecImpl)
        (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
        (permWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.absorb (rateOnlyStartSponge (U := U) cap) π.1.toList)) qs memo kc) := by
      rw [← hyb3TerminalObserver_fst oSpecImpl, support_map]
      exact ⟨p, hp, rfl⟩
    obtain ⟨hl⟩ := InheritedRoundLayout.salt_layout oSpecImpl memo kc₀ kc history hh
      p.1 hps pair.1.1 pair.1.2 pair.2 hv
    have hprefix := (hyb3Stack_success_certificate oSpecImpl _ qs memo kc p.1 hps
      pair.1.1 pair.1.2 pair.2 hv).1
    simp only [hv] at hz
    obtain ⟨q, hq, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain rfl := (mem_support_pure_iff _ _).mp hz
    obtain ⟨extra, hextra⟩ := hyb3TerminalObserver_trace_prefix oSpecImpl _
      pair.1.2 pair.2 p.1.2 q hq
    have hgoodMid : ¬ BadEventDS.E pair.1.2.trace :=
      DuplexSpongeFS.Hyb0Hyb1.not_E_prefix (by rwa [hextra])
    obtain ⟨_, hcarrier, hlog⟩ := hyb3Stack_salt_silent oSpecImpl cap stmt π.1 qs memo kc hm hh
      p.1 hps pair.1.1 pair.1.2 pair.2 hv hgoodMid
    obtain ⟨certificate, hsome⟩ := hl.derive_terminal_certificate oSpecImpl hnd
      pair.2 kc₀ p.1.2 (history.trans hprefix) (Fin.last n) q hq
    have live := hsome hgood
    cases hqv : q.1.1.1 with
    | none => simp [hqv] at live
    | some result =>
      have hend := ((hyb3TerminalObserver_history oSpecImpl _ _ _ _ q hq).2
        result.1.1 result.1.2 result.2 hqv).1
      have hg : ¬ BadEventDS.E result.1.2.trace := by rwa [hend] at hgood
      obtain ⟨hc, ht, hlogs⟩ := (certificate result.1.1 result.1.2 result.2 hqv).2 hg
      refine ⟨result.1.1, result.1.2, result.2, rfl, hc.trans hcarrier, ?_, ?_⟩
      · simpa only [hcarrier] using ht
      · simpa only [filterD2SVerifierMessagePlusUnitQueryLog_append, hlog, List.nil_append,
          hcarrier] using hlogs

-- The exact hybrid outcome retains dependent logs and carrier state across the hash step.
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- The complete inherited verifier walk satisfies the coupling's agreement predicate
whenever its observed terminal trace is good. -/
theorem hyb3TerminalObserver_goodWalkOutcome
    (oSpecImpl : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (stmt : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (qs : QState) (memo : Memo)
      (kc₀ kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
      (default, [], kc₀) (qs, memo, kc)) :
    ∀ z ∈ support (hyb3TerminalObserver oSpecImpl
      (hyb3WalkComp (oSpec := oSpec) stmt π) qs memo kc),
      ¬ BadEventDS.E z.2.trace →
      GoodWalkOutcome (oSpec := oSpec) kc
        (stmt, SaltCodec.encode (Salt := Salt) π.1, π.2) z.1 := by
  intro z hz hgood
  rw [hyb3WalkComp_eq_rateOnly_query_bind] at hz
  change z ∈ support (hyb3StackStep (T_H := T_H) (T_P := T_P)
    (hybVerifierMessageImpl (oSpec := oSpec) (U := U) oSpecImpl)
    (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (Sum.inr (dsHashQuery stmt)) qs memo kc >>= _) at hz
  obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have hm := (supported_history_facts oSpecImpl history).mirror TraceNabla.MirrorsQueryLog_empty_nil
  obtain ⟨cap, next, hv, hkc, ht, _, _, _, hlog⟩ :=
    globalWalk_hash_success oSpecImpl stmt qs memo hm kc p hp
  have hh : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈
      next.trace := by
    rw [ht]
    exact List.mem_append_right _ (by simp)
  have hstep : Hyb3SupportedStep oSpecImpl (qs, memo, kc) (next, memo, p.2) :=
    ⟨Sum.inr (dsHashQuery stmt), p, hp, cap, hv, rfl⟩
  simp only [hv] at hz
  obtain ⟨q, hq, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain rfl := (mem_support_pure_iff _ _).mp hz
  obtain ⟨answer, final, memo', he, hc, htr, hlogs⟩ :=
    hyb3TerminalObserver_afterStart_agreement oSpecImpl hnd cap stmt π next memo kc₀ p.2
      (history.tail hstep) hh q hq hgood
  refine ⟨answer, final, memo', he, hc.trans hkc, ?_, ?_⟩
  · simp only [hyb4Derived]
    rw [hkc] at htr
    exact htr
  · simp only [filterD2SVerifierMessagePlusUnitQueryLog_append, hlog, List.nil_append, hyb4Derived]
    rw [hkc] at hlogs
    exact hlogs

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Failure of the actual inherited verifier walk's coupling predicate is bounded
by the bad event on its terminal observer, with exactly the original walk marginal. -/
theorem probEvent_hyb3Walk_failure_le_terminalBad
    (oSpecImpl : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (stmt : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (qs : QState) (memo : Memo)
      (kc₀ kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
      (default, [], kc₀) (qs, memo, kc)) :
    Pr{let z ← hyb3Stack (T_H := T_H) (T_P := T_P)
         (hybVerifierMessageImpl (oSpec := oSpec) (U := U) oSpecImpl)
         (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
           (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
         (hyb3WalkComp (oSpec := oSpec) stmt π) qs memo kc}[¬ GoodWalkOutcome (oSpec := oSpec) kc
        (stmt, SaltCodec.encode (Salt := Salt) π.1, π.2) z] ≤
      Pr{let z ← hyb3TerminalObserver oSpecImpl (hyb3WalkComp (oSpec := oSpec) stmt
              π) qs memo kc}[BadEventDS.E z.2.trace] := by
  rw [← hyb3TerminalObserver_fst oSpecImpl, prEvent_map]
  apply _root_.prEvent_mono_of_support
  intro z hz hfail
  by_contra hgood
  exact hfail (hyb3TerminalObserver_goodWalkOutcome oSpecImpl hnd stmt π qs memo kc₀ kc
    history z hz hgood)

end DuplexSpongeFS.KeyLemma
