/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.EvalDist.EvalDistEq

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.D2SRateOnlyMonitor.RawStep
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.PrefixEvents
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.RateOnlyFreshness

/-!
# First-bad certificates and charges for the raw rate-only step

The literal raw dispatcher is charged directly. Earlier codec and reshaping draws may be
arbitrary: each supported continuation is bounded using its one fresh capacity sample.
Ordinary aborts retain the input trace of the current query.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal

namespace DuplexSpongeFS.ProverTransform

open DuplexSpongeFS.DSTraceStorage

variable {StmtIn : Type} {n : Nat} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [VCVCompatible StmtIn]
  [codec : Codec pSpec U] {δ : Nat}
  [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [DecidableEq StmtIn] [DecidableEq U] [SampleableType U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, DecidableEq (pSpec.Message i)]

local notation "RawSpec" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "ObserverState" => D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "NormalState" => D2SRateOnlyNormalState (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "OccurrenceStop" => D2SRateOnlyPostOccurrenceStop (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

/-- The base-trace index of the final occurrence retained by a raw rate-only monitor stop. -/
noncomputable def D2SRateOnlyPostOccurrenceStop.firstBadIndex
    {normal : NormalState}
    (_record : OccurrenceStop normal) : ℕ :=
  (getBaseTrace normal.state.trace).length

omit [VCVCompatible U] [VCVCompatible StmtIn]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] [SampleableType U]
  [(i : pSpec.MessageIdx) → DecidableEq (pSpec.Message i)] in
/-- A raw rate-only monitor can only stop on a fresh base occurrence.  This is the first
stopping-time bridge inherited unchanged from the prior Lemma 5.8 proof route. -/
lemma D2SRateOnlyPostOccurrenceStop.occ_not_redundant
    {normal : NormalState}
    (record : OccurrenceStop normal) :
    ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨record.query, record.answer⟩ : Sigma (duplexSpongeOracle StmtIn U)) := by
  intro hRed
  apply normal.monitorPassed
  simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map, simulateQ_map,
    prEvent_pure_prop, BadEventDS.E_iff_EOnBase,
    getBaseTrace_append_singleton_of_redundant _ _ hRed] using record.monitorFails

omit [(i : pSpec.MessageIdx) → DecidableEq (pSpec.Message i)] [VCVCompatible U]
  [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] [SampleableType U] in
/-- The stopped terminal trace contains exactly the good base prefix followed by its one fresh
offending occurrence. -/
lemma D2SRateOnlyPostOccurrenceStop.getBaseTrace_append
    {normal : NormalState}
    (record : OccurrenceStop normal) :
    getBaseTrace record.trace =
      getBaseTrace normal.state.trace ++ [⟨record.query, record.answer⟩] := by
  exact getBaseTrace_append_singleton_of_not_redundant normal.state.trace
    ⟨record.query, record.answer⟩ record.occ_not_redundant

omit [(i : pSpec.MessageIdx) → DecidableEq (pSpec.Message i)] [VCVCompatible U]
  [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] [SampleableType U] in
/-- The monitor's final base occurrence is the first bad position.  This theorem is independent
of whether the occurrence came from a hash miss, a normal permutation miss, or lazy cache
materialization. -/
lemma D2SRateOnlyPostOccurrenceStop.first_bad_at
    {normal : NormalState}
    (record : OccurrenceStop normal) :
    BadEventDS.E_first_at record.trace record.firstBadIndex := by
  classical
  let tr := normal.state.trace
  let occ : Sigma (duplexSpongeOracle StmtIn U) := ⟨record.query, record.answer⟩
  let j := (getBaseTrace tr).length
  have hBase : getBaseTrace (tr ++ [occ]) = getBaseTrace tr ++ [occ] := by
    exact record.getBaseTrace_append
  have hTerminalBad : BadEventDS.E (tr ++ [occ]) := by
    simpa [tr, occ] using record.monitorFails
  obtain ⟨i, hFirst⟩ := (BadEventDS.E_iff_exists_E_first_at (tr ++ [occ])).mp hTerminalBad
  have hiFinal : i < (getBaseTrace (tr ++ [occ])).length :=
    BadEventDS.E_at_lt_length (tr ++ [occ]) hFirst.1
  have hiLe : i ≤ j := by
    rw [hBase] at hiFinal
    exact Nat.le_of_lt_succ (by simpa [j] using hiFinal)
  have hNotLt : ¬ i < j := by
    intro hij
    have hAtPrefix : BadEventDS.E_at tr i :=
      BadEventDS.E_at_of_getBaseTrace_append_eq_of_lt hBase (by simpa [j] using hij) hFirst.1
    exact normal.monitorPassed ((BadEventDS.E_iff_exists_E_at tr).mpr ⟨i, hAtPrefix⟩)
  have hij : i = j := by omega
  rw [hij] at hFirst
  exact hFirst


omit [(i : pSpec.MessageIdx) → DecidableEq (pSpec.Message i)] [VCVCompatible U]
  [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] [SampleableType U] in
/-- Representation-free eliminator for a raw rate-only monitor stop.  The dispatcher-specific
part of a leaf proof supplies only its terminal trace equality and the fact that that transition
cannot create `E_func`; the first-bad/capacity classification itself is shared by hash, forward,
inverse, cache-pop, and lazy-tail creation leaves. -/
lemma rateOnlyMonitorStop_imp_first_cap
    (normal : NormalState)
    (query : (duplexSpongeOracle StmtIn U).Domain)
    (answer : (duplexSpongeOracle StmtIn U).Range query)
    (postTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (hTrace : postTrace = normal.state.trace ++ [⟨query, answer⟩])
    (hStop : BadEventDS.E postTrace)
    (hNotFunc : ¬ BadEventDS.E_func postTrace) :
    BadEventDS.E_first_at postTrace (getBaseTrace normal.state.trace).length ∧
      BadEventDS.E_cap_at postTrace (getBaseTrace normal.state.trace).length := by
  let record : OccurrenceStop normal :=
    ⟨query, answer, by simpa [hTrace] using hStop⟩
  have hFirst : BadEventDS.E_first_at postTrace
      (getBaseTrace normal.state.trace).length := by
    simpa [record, D2SRateOnlyPostOccurrenceStop.firstBadIndex,
      D2SRateOnlyPostOccurrenceStop.trace, hTrace] using record.first_bad_at
  exact ⟨hFirst, BadEventDS.E_cap_at_of_E_first_at_of_not_E_func hFirst hNotFunc⟩


omit [VCVCompatible StmtIn] [(i : pSpec.MessageIdx) → DecidableEq (pSpec.Message i)] in
/-- The empty-tail codec-squeeze face also has a fixed rate and a fresh uniform capacity.  We
reuse the already-proved tail-creation capacity atom because the two successors have identical
base traces; the arbitrary witness tail changes only future cache metadata. -/
lemma probEvent_rateOnlyFixedRateForward_E_first_E_cap_at_le
    {κ : Type} (verifierMessageSpec : OracleSpec κ)
    (impl : QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (normal : NormalState)
    (hexact : D2SRateOnlyTableExact normal)
    (sIn : CanonicalSpongeState U) (firstRate : Vector U (SpongeSize.R U))
    (hmiss : TraceTableOps.inlu normal.state.trΔ.p sIn = none) :
    Pr{let capacity ← simulateQ impl
            (KeyLemma.rateOnlyD2SVerifierMessageIidVector (U := U) verifierMessageSpec
              (SpongeSize.C U))}[
      BadEventDS.E_first_at
        (qsAfterPermForwardFresh normal.state sIn
          (d2sSynthesisState (U := U) firstRate capacity)).trace
        (getBaseTrace normal.state.trace).length ∧
      BadEventDS.E_cap_at
        (qsAfterPermForwardFresh normal.state sIn
          (d2sSynthesisState (U := U) firstRate capacity)).trace
        (getBaseTrace normal.state.trace).length] ≤
        ((2 * (getBaseTrace normal.state.trace).length + 1 : ℕ) : ℝ≥0∞) /
          BadEventDS.capacitySpaceSize (U := U) := by
  classical
  let tail : RateOnlyTail (U := U) :=
    ⟨Vector.ofFn (fun _ => Classical.choice (inferInstance : Nonempty U)), []⟩
  apply (prEvent_and_le_right _ _ _).trans
  simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map, simulateQ_map,
    prEvent_pure_prop, qsAfterPermForwardFresh, qsAfterPermRateOnlyTailCreate] using
    BadEventDS.probEvent_simulateQ_rateOnlyTailCreate_E_cap_at_le
      verifierMessageSpec impl hunit normal hexact sIn firstRate tail hmiss


omit [SpongeSize U] [VCVCompatible U] [VCVCompatible StmtIn]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] [DecidableEq StmtIn] [DecidableEq U]
  [(i : pSpec.MessageIdx) → DecidableEq (pSpec.Message i)] in
/-- The raw §5.4 sampler and the rate-only proof sampler have the same output distribution.
This is an equality of the actual `ProbComp` event probabilities, not an independence
assumption; it lets the branch-complete raw dispatcher consume the already-proved leaf bounds. -/
lemma probEvent_d2sSampleVector_eq_rateOnly
    (impl : QueryImpl RawSpec ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (m : ℕ) (event : Vector U m → Prop) :
    Pr{let z ← simulateQ impl
            (d2sSampleVector (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) m)}[
      event z] =
      Pr{let z ← simulateQ impl
              (KeyLemma.rateOnlyD2SVerifierMessageIidVector (U := U)
                  (gSpec (U := U) StmtIn pSpec δ) m)}[
        event z] := by
  refine (evalDistEq_iff_evalDist_eq.mpr ?_).prEvent_eq _
  rw [d2sSampleVector_eq_d2sIidVector]
  exact (evalDist_simulateQ_d2sIidVector impl hunit m).trans
    (KeyLemma.evalDist_simulateQ_rateOnlyD2SVerifierMessageIidVector
      (U := U) (gSpec (U := U) StmtIn pSpec δ) impl hunit m).symm

omit [VCVCompatible U] [VCVCompatible StmtIn]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] [DecidableEq StmtIn] [DecidableEq U]
  [(i : pSpec.MessageIdx) → DecidableEq (pSpec.Message i)] in
/-- The full-state sampler is the same §5.4 iid source as the rate-only proof
sampler.  Keeping this transport separate makes the inverse and forward fresh faces literal
reuses of the proved first-bad atoms. -/
lemma probEvent_d2sSampleState_eq_rateOnly
    (impl : QueryImpl RawSpec ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (event : CanonicalSpongeState U → Prop) :
    Pr{let z ← simulateQ impl
            (d2sSampleState (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))}[
      event z] =
      Pr{let z ← simulateQ impl
              (KeyLemma.rateOnlyD2SVerifierMessageIidVector (U := U) (gSpec (U := U) StmtIn pSpec δ)
                  (SpongeSize.N U))}[
        event z] := by
  simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map, simulateQ_map,
    prEvent_pure_prop, d2sSampleState] using
    probEvent_d2sSampleVector_eq_rateOnly impl hunit (SpongeSize.N U) event


omit [VCVCompatible U] [VCVCompatible StmtIn]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] [SampleableType U]
  [(i : pSpec.MessageIdx) → DecidableEq (pSpec.Message i)] in
private theorem probEvent_freshTrace_bad_le
    {α : Type} (draw : ProbComp α) (normal : NormalState)
    (query : (duplexSpongeOracle StmtIn U).Domain)
    (answer : α → (duplexSpongeOracle StmtIn U).Range query)
    (trace : α → QueryLog (duplexSpongeOracle StmtIn U))
    (htrace : ∀ a, trace a = normal.state.trace ++ [⟨query, answer a⟩])
    (hfunc : ∀ a, ¬ BadEventDS.E_func (trace a)) {ε : ℝ≥0∞}
    (hbound : Pr{let a ← draw}[BadEventDS.E_first_at (trace a)
        (getBaseTrace normal.state.trace).length ∧ BadEventDS.E_cap_at (trace a)
        (getBaseTrace normal.state.trace).length] ≤ ε) :
    Pr{let a ← draw}[BadEventDS.E (trace a)] ≤ ε :=
  (prEvent_mono _ _ _ fun a ha =>
    rateOnlyMonitorStop_imp_first_cap normal query (answer a) (trace a)
      (htrace a) ha (hfunc a)).trans hbound

end DuplexSpongeFS.ProverTransform

namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, VCVCompatible (pSpec.Message i)] [SampleableType U]

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "RawSpec" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "ObserverState" => D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)


/-- The terminal trace of one raw query, retaining the initial trace on ordinary abort. -/
def rawStepTerminalTrace {α : Type} (initial : QState) (result : Option (α × QState)) :
    QueryLog (duplexSpongeOracle StmtIn U) :=
  match result with
  | none => initial.trace
  | some (_, next) => next.trace

/-- The raw dispatcher consumes at most one fresh capacity at the first bad occurrence.
The codec and reshaping draws are conditioned on, without a losslessness hypothesis. -/
theorem probEvent_rawStep_terminalBad_le
    (impl : QueryImpl RawSpec ProbComp)
    (hunit : impl (Sum.inr (Sum.inl ())) = ($ᵗ U : ProbComp U))
    (observer : ObserverState)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (j : ℕ) (hlen : (getBaseTrace observer.normal.state.trace).length ≤ j) :
    Pr{let result ← simulateQ impl (((d2sQueryStep q).run observer.normal.state).run)}[BadEventDS.E
        (rawStepTerminalTrace observer.normal.state result)] ≤
      ((2 * j + 1 : ℕ) : ℝ≥0∞) / BadEventDS.capacitySpaceSize (U := U) := by
  classical
  let ε := ((2 * j + 1 : ℕ) : ℝ≥0∞) / BadEventDS.capacitySpaceSize (U := U)
  have mono (m : ℕ) (hm : m ≤ 2 * j + 1) :
      (m : ℝ≥0∞) / BadEventDS.capacitySpaceSize (U := U) ≤ ε := by
    apply ENNReal.div_le_div_right
    exact_mod_cast hm
  have hash (stmt : StmtIn) (hl : TraceTableOps.inlu observer.normal.state.trΔ.h stmt = none) :
      Pr{let cap ← simulateQ impl (d2sSampleCapacity (StmtIn := StmtIn) (pSpec := pSpec)
          (δ := δ))}[BadEventDS.E (qsAfterHashMiss observer.normal.state stmt cap).trace] ≤ ε := by
    rw [d2sSampleCapacity, probEvent_d2sSampleVector_eq_rateOnly impl hunit]
    apply probEvent_freshTrace_bad_le _ observer.normal (dsHashQuery stmt) id
      (fun cap => (qsAfterHashMiss observer.normal.state stmt cap).trace) (fun _ => rfl)
      (fun cap => qsAfterHashMiss_not_E_func observer.normal observer.tableExact stmt cap hl)
    exact ((prEvent_and_le_right _ _ _).trans
      (BadEventDS.probEvent_simulateQ_hashMiss_E_cap_at_le
      (gSpec (U := U) StmtIn pSpec δ) impl hunit observer.normal observer.tableExact stmt hl)).trans
      (mono _ (by omega))
  have forward (sIn : CanonicalSpongeState U)
      (hl : TraceTableOps.inlu observer.normal.state.trΔ.p sIn = none) :
      Pr{let sOut ← simulateQ impl (d2sSampleState (StmtIn := StmtIn) (pSpec := pSpec)
          (δ := δ))}[BadEventDS.E (qsAfterPermForwardFresh observer.normal.state sIn sOut).trace]
        ≤ ε := by
    rw [probEvent_d2sSampleState_eq_rateOnly impl hunit]
    apply probEvent_freshTrace_bad_le _ observer.normal (dsPermQuery sIn) id
      (fun sOut => (qsAfterPermForwardFresh observer.normal.state sIn sOut).trace) (fun _ => rfl)
      (fun sOut => qsAfterPermForwardFresh_not_E_func observer.normal observer.tableExact
        sIn sOut hl)
    exact ((prEvent_and_le_right _ _ _).trans
      (BadEventDS.probEvent_simulateQ_permForwardMiss_E_cap_at_le
      (gSpec (U := U) StmtIn pSpec δ) impl hunit observer.normal observer.tableExact sIn hl)).trans
      (mono _ (by omega))
  have inverse (sOut : CanonicalSpongeState U)
      (hl : TraceTableOps.outlu observer.normal.state.trΔ.p sOut = none) :
      Pr{let sIn ← simulateQ impl (d2sSampleState (StmtIn := StmtIn) (pSpec := pSpec)
          (δ := δ))}[BadEventDS.E (qsAfterPermInverseFresh observer.normal.state sOut sIn).trace]
        ≤ ε := by
    rw [probEvent_d2sSampleState_eq_rateOnly impl hunit]
    apply probEvent_freshTrace_bad_le _ observer.normal (dsPermInvQuery sOut) id
      (fun sIn => (qsAfterPermInverseFresh observer.normal.state sOut sIn).trace) (fun _ => rfl)
      (fun sIn => qsAfterPermInverseFresh_not_E_func observer.normal observer.tableExact
        sOut sIn hl)
    exact ((prEvent_and_le_right _ _ _).trans
      (BadEventDS.probEvent_simulateQ_permInverseMiss_E_cap_at_le
      (gSpec (U := U) StmtIn pSpec δ) impl hunit observer.normal observer.tableExact sOut hl)).trans
      (mono _ (by omega))
  have cache (sIn : CanonicalSpongeState U) (tail : RateOnlyTail (U := U))
      (cacheTail : List (RateOnlyCacheEntry (U := U)))
      (hp : popRateOnlyTailByInput observer.normal.state.rateCacheP sIn = some (tail, cacheTail)) :
      Pr{let cap ← simulateQ impl (d2sSampleCapacity (StmtIn := StmtIn) (pSpec := pSpec)
          (δ := δ))}[BadEventDS.E
          (qsAfterPermRateOnlyCache observer.normal.state sIn tail cacheTail cap).trace] ≤ ε := by
    rw [d2sSampleCapacity, probEvent_d2sSampleVector_eq_rateOnly impl hunit]
    apply probEvent_freshTrace_bad_le _ observer.normal (dsPermQuery sIn)
      (fun cap => (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail cap).1)
      (fun cap => (qsAfterPermRateOnlyCache observer.normal.state sIn tail cacheTail cap).trace)
      (fun _ => rfl) (fun cap => qsAfterPermRateOnlyCache_not_E_func
        observer.normal observer.tableExact observer.cacheInvariant sIn tail cacheTail hp cap)
    exact ((prEvent_and_le_right _ _ _).trans
      (BadEventDS.probEvent_simulateQ_rateOnlyCacheHit_E_cap_at_le
      (gSpec (U := U) StmtIn pSpec δ) impl hunit observer.normal observer.cacheInvariant
      sIn tail cacheTail hp)).trans (mono _ (by omega))
  have squeeze (sIn : CanonicalSpongeState U) (rate : Vector U (SpongeSize.R U))
      (hl : TraceTableOps.inlu observer.normal.state.trΔ.p sIn = none) :
      Pr{let cap ← simulateQ impl (d2sSampleCapacity (StmtIn := StmtIn) (pSpec := pSpec)
          (δ := δ))}[BadEventDS.E
          (qsAfterPermForwardFresh observer.normal.state sIn
            (d2sSynthesisState (U := U) rate cap)).trace] ≤ ε := by
    rw [d2sSampleCapacity, probEvent_d2sSampleVector_eq_rateOnly impl hunit]
    apply probEvent_freshTrace_bad_le _ observer.normal (dsPermQuery sIn)
      (d2sSynthesisState (U := U) rate)
      (fun cap => (qsAfterPermForwardFresh observer.normal.state sIn
        (d2sSynthesisState (U := U) rate cap)).trace) (fun _ => rfl)
      (fun cap => qsAfterPermForwardFresh_not_E_func observer.normal observer.tableExact
        sIn (d2sSynthesisState (U := U) rate cap) hl)
    exact (probEvent_rateOnlyFixedRateForward_E_first_E_cap_at_le
      (gSpec (U := U) StmtIn pSpec δ) impl hunit observer.normal observer.tableExact
      sIn rate hl).trans (mono _ (by omega))
  rcases q with stmt | sIn | sOut
  · cases hl : TraceTableOps.inlu observer.normal.state.trΔ.h stmt with
    | none =>
        rw [d2sQueryStep_hash_miss_rateOnly stmt observer.normal.state hl]
        simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map, simulateQ_map,
          prEvent_pure_prop, OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc,
          pure_bind, Option.elim_some, OptionT.run_pure, simulateQ_bind, simulateQ_pure,
          rawStepTerminalTrace, qsAfterHashMiss, ε]
          using hash stmt hl
    | some cap =>
        rw [d2sQueryStep_hash_hit_rateOnly stmt cap observer.normal.state hl]
        have hg := qsAfterHashHit_monitorPassed observer.normal stmt cap hl
        dsimp only [qsAfterHashHit] at hg
        simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map, simulateQ_map,
          prEvent_pure_prop, OptionT.run_pure, simulateQ_pure, prEvent_pure,
          rawStepTerminalTrace, ite_eq_right hg, ε] using (zero_le : (0 : ℝ≥0∞) ≤ ε)
  · cases hp : popRateOnlyTailByInput observer.normal.state.rateCacheP sIn with
    | some selected =>
        obtain ⟨tail, cacheTail⟩ := selected
        rw [d2sQueryStep_rateOnlyCache sIn tail cacheTail observer.normal.state hp]
        simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map, simulateQ_map,
          prEvent_pure_prop, StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
          OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind,
          Option.elim_some, OptionT.run_pure, simulateQ_bind, simulateQ_pure,
          rawStepTerminalTrace, qsAfterPermRateOnlyCache, ε]
          using cache sIn tail cacheTail hp
    | none =>
        cases hb : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
            observer.normal.state.trace observer.normal.state.trΔ observer.normal.state.h_inv
            sIn (observer.normal.state.trace.length + 1) with
        | err =>
            rw [d2sQueryStep_perm_err_rateOnly sIn observer.normal.state hb hp]
            simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map,
              simulateQ_map, prEvent_pure_prop, simulateQ_pure, prEvent_pure,
              rawStepTerminalTrace, ite_eq_right observer.normal.monitorPassed, ε]
                using (zero_le : (0 : ℝ≥0∞) ≤ ε)
        | noResult =>
            cases hl : TraceTableOps.inlu observer.normal.state.trΔ.p sIn with
            | none =>
                rw [d2sQueryStep_perm_noResult_fresh_rateOnly sIn observer.normal.state hb hp hl]
                simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map,
                  simulateQ_map, prEvent_pure_prop, OptionT.run_bind, OptionT.run_lift,
                  Option.elimM, bind_assoc, pure_bind, Option.elim_some, OptionT.run_pure,
                  simulateQ_bind, simulateQ_pure, rawStepTerminalTrace, qsAfterPermForwardFresh,
                  ε] using forward sIn hl
            | some sOut =>
                rw [d2sQueryStep_perm_noResult_hit_rateOnly sIn sOut
                  observer.normal.state hb hp hl]
                have hg := observer.normal.monitorPassed_of_getBaseTrace_eq _
                  (qsAfterPermForwardHit_getBaseTrace observer.normal sIn sOut hl)
                dsimp only [qsAfterPermForwardHit] at hg
                simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map,
                  simulateQ_map, prEvent_pure_prop, OptionT.run_pure, simulateQ_pure,
                  prEvent_pure, rawStepTerminalTrace, ite_eq_right hg, ε]
                    using (zero_le : (0 : ℝ≥0∞) ≤ ε)
        | some out =>
            cases hi : d2sInCodecImagePredicate
                (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out with
            | false =>
                cases hl : TraceTableOps.inlu observer.normal.state.trΔ.p sIn with
                | none =>
                    rw [d2sQueryStep_perm_some_notImage_fresh_rateOnly sIn out
                      observer.normal.state hb hp hi hl]
                    simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map,
                      simulateQ_map, prEvent_pure_prop, OptionT.run_bind, OptionT.run_lift,
                      Option.elimM, bind_assoc, pure_bind, Option.elim_some, OptionT.run_pure,
                      simulateQ_bind, simulateQ_pure, rawStepTerminalTrace,
                      qsAfterPermForwardFresh, ε] using forward sIn hl
                | some sOut =>
                    rw [d2sQueryStep_perm_some_notImage_hit_rateOnly sIn sOut out
                      observer.normal.state hb hp hi hl]
                    have hg := observer.normal.monitorPassed_of_getBaseTrace_eq _
                      (qsAfterPermForwardHit_getBaseTrace observer.normal sIn sOut hl)
                    dsimp only [qsAfterPermForwardHit] at hg
                    simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map,
                      simulateQ_map, prEvent_pure_prop, OptionT.run_pure, simulateQ_pure,
                      prEvent_pure, rawStepTerminalTrace, ite_eq_right hg, ε]
                        using (zero_le : (0 : ℝ≥0∞) ≤ ε)
            | true =>
                cases hl : TraceTableOps.inlu observer.normal.state.trΔ.p sIn with
                | some sOut =>
                    rw [d2sQueryStep_perm_some_codec_hit_rateOnly sIn sOut out
                      observer.normal.state hb hp hi hl]
                    have hg := observer.normal.monitorPassed_of_getBaseTrace_eq _
                      (qsAfterPermForwardHit_getBaseTrace observer.normal sIn sOut hl)
                    dsimp only [qsAfterPermForwardHit] at hg
                    simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc,
                      pure_bind, Option.elim_some, OptionT.run_pure]
                    rw [simulateQ_bind]
                    apply prEvent_bind_le_of_forall_le
                    intro _
                    simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map,
                      simulateQ_map, prEvent_pure_prop, simulateQ_pure, prEvent_pure,
                      rawStepTerminalTrace, ite_eq_right hg, ε] using (zero_le : (0 : ℝ≥0∞) ≤ ε)
                | none =>
                    rw [d2sQueryStep_perm_some_miss_rateOnly_run sIn out
                      observer.normal.state hb hp hi hl]
                    simp only [simulateQ_bind]
                    apply prEvent_bind_le_of_forall_le
                    intro rho
                    apply prEvent_bind_le_of_forall_le
                    intro blocks
                    cases hblocks : blocks.toList with
                    | nil =>
                        simpa only [Option.map_some, prEvent_norm, OptionT.run_map,
                          StateT.run_map, simulateQ_map, prEvent_pure_prop, simulateQ_pure,
                          prEvent_pure, rawStepTerminalTrace,
                          ite_eq_right observer.normal.monitorPassed, ε]
                          using (zero_le : (0 : ℝ≥0∞) ≤ ε)
                    | cons rate rates =>
                        simp only [simulateQ_bind, simulateQ_pure,
                          rawStepTerminalTrace]
                        simpa only [Option.map_some, prEvent_norm, OptionT.run_map,
                          StateT.run_map, simulateQ_map, prEvent_pure_prop,
                          qsAfterPermForwardFresh, bind_assoc, pure_bind, rawStepTerminalTrace, ε]
                            using squeeze sIn rate hl
  · cases hl : TraceTableOps.outlu observer.normal.state.trΔ.p sOut with
    | none =>
        rw [d2sQueryStep_permInv_miss_rateOnly sOut observer.normal.state hl]
        simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map, simulateQ_map,
          prEvent_pure_prop, OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc,
          pure_bind, Option.elim_some, OptionT.run_pure, simulateQ_bind, simulateQ_pure,
          rawStepTerminalTrace, qsAfterPermInverseFresh, ε] using inverse sOut hl
    | some sIn =>
        rw [d2sQueryStep_permInv_hit_rateOnly sOut sIn observer.normal.state hl]
        have hg := observer.normal.monitorPassed_of_getBaseTrace_eq _
          (qsAfterPermInverseHit_getBaseTrace observer.normal sOut sIn hl)
        dsimp only [qsAfterPermInverseHit] at hg
        simpa only [Option.map_some, prEvent_norm, OptionT.run_map, StateT.run_map, simulateQ_map,
          prEvent_pure_prop, OptionT.run_pure, simulateQ_pure, prEvent_pure,
          rawStepTerminalTrace, ite_eq_right hg, ε] using (zero_le : (0 : ℝ≥0∞) ≤ ε)

end DuplexSpongeFS.KeyLemma
