/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.D2SRateOnlyMonitor.Basic

/-!
# Exact lookup and cache preservation for rate-only `D2SQuery`

Good successful occurrences preserve the partial-bijection table and the provenance of
outstanding rate-only tails. The certificates describe the actual raw successor state;
they do not execute a separate stopped oracle. A first bad occurrence is retained as a
trace record for its first-bad index and capacity classification.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ProverTransform

open DSTraceStorage

variable {StmtIn : Type} {n : Nat} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U]
  [codec : Codec pSpec U] {δ : Nat}
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "RateOnlyNormal" => D2SRateOnlyNormalState (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "RateOnlyObserver" => D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

/-- On the continuing side of a verifier-squeeze creation, the newly materialized output cannot
already be the key of an outstanding tail.  Each old key has a retained forward origin.  Were its
key the new output, those two distinct retained forward entries would have equal answer
capacities, contradicting the clean post-state. -/
lemma rateOnlyTailCreate_output_not_pending_key_of_not_E
    (normal : RateOnlyNormal)
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn sOut : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U)))
    (hclean : ¬ BadEventDS.E
      (qsAfterPermRateOnlyTailCreate normal.state sIn sOut tail).trace) :
    ∀ entry ∈ normal.state.rateCacheP, entry.stateIn ≠ sOut := by
  have hbase := qsAfterPermRateOnlyTailCreate_getBaseTrace normal sIn sOut tail hnr
  intro entry hentry heq
  obtain ⟨sourceIn, horigin⟩ := hcache.origin entry hentry
  exact (BadEventDS.answerCap_append_singleton_fresh hbase
    (BadEventDS.not_E_dup_of_not_E _ hclean)).1 _ horigin
    (by simpa [BadEventDS.answerCap] using
      congrArg CanonicalSpongeState.capacitySegment heq.symm)

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- In a trace without capacity-segment duplication, the answer capacity of a newly appended base
entry is not the query capacity of any entry at or before it. -/
lemma answerCap_append_singleton_ne_queryCap
    {trace base : QueryLog (duplexSpongeOracle StmtIn U)}
    {newEntry : Sigma (duplexSpongeOracle StmtIn U)}
    (hbase : getBaseTrace trace = base ++ [newEntry])
    (hdup : ¬ BadEventDS.capacitySegmentDup trace)
    {e : Sigma (duplexSpongeOracle StmtIn U)} (he : e ∈ base ++ [newEntry])
    {c : Vector U (SpongeSize.C U)} (hq : BadEventDS.queryCap e = some c) :
    BadEventDS.answerCap newEntry ≠ c := by
  exact (BadEventDS.answerCap_append_singleton_fresh hbase hdup).2 e he c hq

/-- The fresh output which keys a newly-created tail has never already been used as a forward
input on the continuing side.  This is exactly the `E_cap` freshness fact: its sampled capacity
cannot equal the query capacity of an earlier-or-equal base occurrence. -/
lemma rateOnlyTailCreate_output_forward_unseen_of_not_E
    (normal : RateOnlyNormal)
    (sIn sOut : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U)))
    (hclean : ¬ BadEventDS.E
      (qsAfterPermRateOnlyTailCreate normal.state sIn sOut tail).trace) :
    ∀ laterOut : CanonicalSpongeState U,
      (⟨dsPermQuery sOut, laterOut⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∉
        getBaseTrace (qsAfterPermRateOnlyTailCreate normal.state sIn sOut tail).trace := by
  have hbase := qsAfterPermRateOnlyTailCreate_getBaseTrace normal sIn sOut tail hnr
  intro laterOut hmem
  exact answerCap_append_singleton_ne_queryCap hbase (BadEventDS.not_E_dup_of_not_E _ hclean)
    (hbase ▸ hmem) rfl rfl

/-- A clean successful squeeze extends the private pending-tail invariant.  Existing tails keep
their provenance and remain unqueried because this forward query had a cache miss; the single
new tail is justified by the just-recorded fresh mapping. -/
lemma rateOnlyTailCreate_cacheInvariant_of_not_E
    (normal : RateOnlyNormal)
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn sOut : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (hcacheMiss : ∀ entry ∈ normal.state.rateCacheP, entry.stateIn ≠ sIn)
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U)))
    (hclean : ¬ BadEventDS.E
      (qsAfterPermRateOnlyTailCreate normal.state sIn sOut tail).trace) :
    D2SRateOnlyCacheInvariant
      ⟨qsAfterPermRateOnlyTailCreate normal.state sIn sOut tail,
        hclean,
        (qsAfterPermRateOnlyTailCreate_mirrors normal sIn sOut tail hnr).1,
        (qsAfterPermRateOnlyTailCreate_mirrors normal sIn sOut tail hnr).2⟩ := by
  refine hcache.of_forward_rekey sIn sOut
    (qsAfterPermRateOnlyTailCreate_getBaseTrace normal sIn sOut tail hnr) ?_ ?_
    (rateOnlyTailCreate_output_forward_unseen_of_not_E normal sIn sOut tail hnr hclean)
  · exact RateOnlyCacheKeysNodup_append_singleton normal.state.rateCacheP ⟨sOut, tail⟩
      hcache.keysNodup
      (rateOnlyTailCreate_output_not_pending_key_of_not_E normal hcache sIn sOut tail hnr hclean)
  · intro entry he
    change entry ∈ normal.state.rateCacheP ++ [⟨sOut, tail⟩] at he
    rcases List.mem_append.mp he with hold | hnew
    · exact Or.inl ⟨hold, hcacheMiss entry hold⟩
    · obtain rfl := List.mem_singleton.mp hnew
      exact Or.inr rfl

/-- The raw state after one freshly sampled inverse permutation mapping. -/
def qsAfterPermInverseFresh
    (qs : QState)
    (sOut sIn : CanonicalSpongeState U) :
    QState :=
  { qs with
    trace := qs.trace ++ [⟨dsPermInvQuery sOut, sIn⟩]
    trΔ := { qs.trΔ with p := TraceTableOps.insert qs.trΔ.p sIn sOut }
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm_inv qs.h_inv sIn sOut }

/-- A certified fresh inverse mapping becomes exactly one new base-trace occurrence. -/
lemma qsAfterPermInverseFresh_getBaseTrace
    (normal : RateOnlyNormal)
    (sOut sIn : CanonicalSpongeState U)
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermInvQuery sOut, sIn⟩ : Sigma (duplexSpongeOracle StmtIn U))) :
    getBaseTrace (qsAfterPermInverseFresh normal.state sOut sIn).trace =
      getBaseTrace normal.state.trace ++ [⟨dsPermInvQuery sOut, sIn⟩] := by
  exact getBaseTrace_append_singleton_of_not_redundant _ _ hnr

/-- A concrete fresh inverse D2S transition has no functional-error contribution.  The new
terminal occurrence is either clean or it is charged exclusively through `E_cap`. -/
lemma qsAfterPermInverseFresh_not_E_func
    (normal : RateOnlyNormal)
    (hexact : D2SRateOnlyTableExact normal)
    (sOut sIn : CanonicalSpongeState U)
    (hmiss : TraceTableOps.outlu normal.state.trΔ.p sOut = none) :
    ¬ BadEventDS.E_func (qsAfterPermInverseFresh normal.state sOut sIn).trace := by
  apply not_E_func_of_append_inverse_miss normal hexact
    (qsAfterPermInverseFresh normal.state sOut sIn).trace sOut sIn
  · exact qsAfterPermInverseFresh_getBaseTrace normal sOut sIn
      (permInverseEntry_not_redundant_of_outlu_eq_none normal hexact sOut sIn hmiss)
  · exact hmiss

/-- A certified fresh inverse mapping preserves both table mirrors. -/
lemma qsAfterPermInverseFresh_mirrors
    (normal : RateOnlyNormal)
    (sOut sIn : CanonicalSpongeState U)
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermInvQuery sOut, sIn⟩ : Sigma (duplexSpongeOracle StmtIn U))) :
    ((qsAfterPermInverseFresh normal.state sOut sIn).trΔ
      |>.MirrorsQueryLog (qsAfterPermInverseFresh normal.state sOut sIn).trace) ∧
    ((qsAfterPermInverseFresh normal.state sOut sIn).trΔ
      |>.MirrorsQueryLog
        (getBaseTrace (qsAfterPermInverseFresh normal.state sOut sIn).trace)) := by
  constructor
  · exact TraceNabla.MirrorsQueryLog_append_perm_inv_insert normal.mirror sIn sOut
  · rw [qsAfterPermInverseFresh_getBaseTrace normal sOut sIn hnr]
    exact TraceNabla.MirrorsQueryLog_append_perm_inv_insert normal.baseMirror sIn sOut

/-- A `Monitor` stop retains the first offending occurrence but no successor cache/table state.
Its index is the last normal prefix, so the only reusable lookup state is visibly the prefix's
one. -/
structure D2SRateOnlyPostOccurrenceStop
    (normal : RateOnlyNormal) where
  query : (duplexSpongeOracle StmtIn U).Domain
  answer : (duplexSpongeOracle StmtIn U).Range query
  monitorFails : BadEventDS.E (normal.state.trace ++ [⟨query, answer⟩])

/-- The terminal trace retained solely for a first-bad-event argument. -/
def D2SRateOnlyPostOccurrenceStop.trace
    {normal : RateOnlyNormal}
    (record : D2SRateOnlyPostOccurrenceStop
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) normal) :
    QueryLog (duplexSpongeOracle StmtIn U) :=
  normal.state.trace ++ [⟨record.query, record.answer⟩]

@[simp] lemma D2SRateOnlyPostOccurrenceStop.monitorFails_trace
    {normal : RateOnlyNormal}
    (record : D2SRateOnlyPostOccurrenceStop
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) normal) :
    BadEventDS.E record.trace := record.monitorFails

/-- A continuing hash miss leaves the rate-only cache untouched.  Its old tail provenance is
still valid after the new *hash* base occurrence: the appended entry has a different oracle
tag, hence cannot be a forward use of an outstanding permutation-tail key. -/
lemma D2SRateOnlyCacheInvariant.qsAfterHashMiss
    (normal : RateOnlyNormal)
    (hcache : D2SRateOnlyCacheInvariant normal)
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U))
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)))
    (hclean : ¬ BadEventDS.E (ProverTransform.qsAfterHashMiss normal.state stmt cap).trace) :
    D2SRateOnlyCacheInvariant
      ⟨ProverTransform.qsAfterHashMiss normal.state stmt cap, hclean,
        (qsAfterHashMiss_mirrors normal stmt cap hnr).1,
        (qsAfterHashMiss_mirrors normal stmt cap hnr).2⟩ := by
  refine hcache.of_baseTrace_append rfl [⟨dsHashQuery stmt, cap⟩] ?_ ?_
  · exact qsAfterHashMiss_getBaseTrace normal stmt cap hnr
  · intros
    simp [dsHashQuery, dsPermQuery]

/-- A clean ordinary forward miss consumes no pending tail, so the cache list is unchanged.
Its existing origins lift over the appended base entry; an old outstanding key cannot be the new
input because this branch is selected only after the rate-only cache lookup has missed. -/
lemma D2SRateOnlyCacheInvariant.qsAfterPermForwardFresh
    (normal : RateOnlyNormal)
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn sOut : CanonicalSpongeState U)
    (hcacheMiss : ∀ entry ∈ normal.state.rateCacheP, entry.stateIn ≠ sIn)
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U)))
    (hclean :
      ¬ BadEventDS.E (ProverTransform.qsAfterPermForwardFresh normal.state sIn sOut).trace) :
    D2SRateOnlyCacheInvariant
      ⟨ProverTransform.qsAfterPermForwardFresh normal.state sIn sOut, hclean,
        (qsAfterPermForwardFresh_mirrors normal sIn sOut hnr).1,
        (qsAfterPermForwardFresh_mirrors normal sIn sOut hnr).2⟩ := by
  refine hcache.of_baseTrace_append rfl [⟨dsPermQuery sIn, sOut⟩] ?_ ?_
  · exact qsAfterPermForwardFresh_getBaseTrace normal sIn sOut hnr
  · intro entry hentry laterOut hnew
    have heq : entry.stateIn = sIn := by
      simpa [dsPermQuery] using congrArg Sigma.fst (List.mem_singleton.mp hnew)
    exact hcacheMiss entry hentry heq

/-- An inverse miss does not use a forward tail key.  Therefore its one appended inverse base
entry transports all outstanding-tail origin and forward-unseen certificates without any cache
case split. -/
lemma D2SRateOnlyCacheInvariant.qsAfterPermInverseFresh
    (normal : RateOnlyNormal)
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sOut sIn : CanonicalSpongeState U)
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermInvQuery sOut, sIn⟩ : Sigma (duplexSpongeOracle StmtIn U)))
    (hclean :
      ¬ BadEventDS.E (ProverTransform.qsAfterPermInverseFresh normal.state sOut sIn).trace) :
    D2SRateOnlyCacheInvariant
      ⟨ProverTransform.qsAfterPermInverseFresh normal.state sOut sIn, hclean,
        (qsAfterPermInverseFresh_mirrors normal sOut sIn hnr).1,
        (qsAfterPermInverseFresh_mirrors normal sOut sIn hnr).2⟩ := by
  refine hcache.of_baseTrace_append rfl [⟨dsPermInvQuery sOut, sIn⟩] ?_ ?_
  · exact qsAfterPermInverseFresh_getBaseTrace normal sOut sIn hnr
  · intros
    simp [dsPermInvQuery, dsPermQuery]

end DuplexSpongeFS.ProverTransform
