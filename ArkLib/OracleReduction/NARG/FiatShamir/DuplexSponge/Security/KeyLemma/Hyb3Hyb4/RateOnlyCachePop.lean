/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyStackBase
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.D2SRateOnlyMonitor
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.Probability

/-!
# Rate-only cache-pop atom [CO25, Claim 5.24]

Consuming a pending rate block samples one capacity, installs the resulting forward
occurrence, and rekeys any residual tail at the materialized output. The transition
normal form transports this sample through the memoized codec bridge. It retains the
new trace entry and private state; a rate-only cache pop is not a pure computation.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

open scoped NNReal ENNReal

namespace DuplexSpongeFS.KeyLemma

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type}
  [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

noncomputable local instance rateOnlyCachePopSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

local notation "QState" => ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "AlgoMemo" => D2SAlgoMemo StmtIn U δ Salt pSpec
local notation "FSVMsg" => fsVerifierMessageOracle (StmtIn × Salt) pSpec
local notation "CodecBridgeMemo" => d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn)
  (pSpec := pSpec) (δ := δ) (Salt := Salt)
local notation "AuxImplC" => d2fAuxImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
  (Salt := Salt)
local notation "d2sQueryImplₚ" => d2sQueryImpl (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "d2sQueryStepₚ" => d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "d2sIidVectorₚ" => d2sIidVector (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
  (δ := δ)

/-- The state left by a single rate-only cache consumption.  The old key has been removed and
the tail's successor, if any, is keyed by the materialized output. -/
def qsAfterPermRateOnlyCache
    (qs : QState)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (capacity : Vector U (SpongeSize.C U)) : QState :=
  let realized := materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity
  { qs with
    trace := qs.trace ++ [⟨dsPermQuery sIn, realized.1⟩]
    rateCacheP := realized.2
    trΔ := { qs.trΔ with p := TraceTableOps.insert qs.trΔ.p sIn realized.1 }
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm qs.h_inv sIn realized.1 }

omit [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- The live post-state stores exactly the residual cache produced by the tail materialization.
This small projection is the operational bridge used by the direct lazy-squeeze induction. -/
@[simp] lemma qsAfterPermRateOnlyCache_rateCacheP
    (qs : QState)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (capacity : Vector U (SpongeSize.C U)) :
    (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
      qs sIn tail cacheTail capacity).rateCacheP =
      (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).2 := rfl

omit [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- The rate-only cache hit preserves the exact public trace/table relation.  This is kept as a
transition theorem rather than a field of raw `D2SQueryState`, so the existing Claim 5.22 walk
continues to use its lean raw state while the stopped Lemma 5.8 monitor can demand the stronger
invariant exactly where it needs it. -/
lemma qsAfterPermRateOnlyCache_mirrors
    (qs : QState)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (capacity : Vector U (SpongeSize.C U))
    (hMirror : qs.trΔ.MirrorsQueryLog qs.trace) :
    (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
        qs sIn tail cacheTail capacity).trΔ
      |>.MirrorsQueryLog
        (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
          qs sIn tail cacheTail capacity).trace := by
  unfold qsAfterPermRateOnlyCache
  dsimp
  exact TraceNabla.MirrorsQueryLog_append_perm_insert hMirror sIn
    (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).1

omit [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- A pending tail key is absent from the ordinary forward lookup table.  Otherwise the table
mirror would expose an already-retained `p` occurrence at that key, contradicting the cache
invariant that a pending tail has not yet been queried as a forward input. -/
lemma rateOnlyCacheHit_inlu_eq_none
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput normal.state.rateCacheP sIn = some (tail, cacheTail)) :
    TraceTableOps.inlu normal.state.trΔ.p sIn = none := by
  cases hlookup : TraceTableOps.inlu normal.state.trΔ.p sIn with
  | none => rfl
  | some sOut =>
      exfalso
      apply D2SRateOnlyCacheInvariant.cacheHit_not_redundant normal hcache
        sIn tail cacheTail hpop sOut
      exact (normal.baseMirror.2 sIn sOut).mpr
        (TraceTableOps.mem_entries_of_inlu_eq_some hlookup)

omit [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- The occurrence materialized by an outstanding rate-only tail is retained by
`getBaseTrace`.  This is deliberately phrased for the concrete raw post-state: it is the bridge
between the raw D2S normal form and the terminal first-bad capacity atom. -/
lemma qsAfterPermRateOnlyCache_getBaseTrace
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput normal.state.rateCacheP sIn = some (tail, cacheTail))
    (capacity : Vector U (SpongeSize.C U)) :
    getBaseTrace
        (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
          normal.state sIn tail cacheTail capacity).trace =
      getBaseTrace normal.state.trace ++
        [⟨dsPermQuery sIn,
          (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).1⟩] := by
  apply getBaseTrace_append_singleton_of_not_redundant
  exact D2SRateOnlyCacheInvariant.cacheHit_not_redundant normal hcache sIn tail cacheTail hpop
    (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).1

omit [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- A materialized rate-only cache tail cannot introduce a functional conflict.  Its old key is
not a forward-table input, and the appended occurrence is therefore precisely the fresh-forward
case already discharged for Lemma 5.8. -/
lemma qsAfterPermRateOnlyCache_not_E_func
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hexact : D2SRateOnlyTableExact normal)
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput normal.state.rateCacheP sIn = some (tail, cacheTail))
    (capacity : Vector U (SpongeSize.C U)) :
    ¬ BadEventDS.E_func
      (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
        normal.state sIn tail cacheTail capacity).trace := by
  apply not_E_func_of_append_forward_miss normal hexact
    (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
      normal.state sIn tail cacheTail capacity).trace sIn
      (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).1
  · exact qsAfterPermRateOnlyCache_getBaseTrace (T_H := T_H) (T_P := T_P)
      normal hcache sIn tail cacheTail hpop capacity
  · exact rateOnlyCacheHit_inlu_eq_none normal hcache sIn tail cacheTail hpop

omit [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- The table/base-trace mirror follows a materialized rate-only tail.  In contrast to a normal
table hit, this occurrence is nonredundant, so both the base trace and the permutation table grow
by exactly the same forward mapping. -/
lemma qsAfterPermRateOnlyCache_mirrors_base
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput normal.state.rateCacheP sIn = some (tail, cacheTail))
    (capacity : Vector U (SpongeSize.C U)) :
    (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
        normal.state sIn tail cacheTail capacity).trΔ
      |>.MirrorsQueryLog
        (getBaseTrace
          (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
            normal.state sIn tail cacheTail capacity).trace) := by
  rw [qsAfterPermRateOnlyCache_getBaseTrace normal hcache sIn tail cacheTail hpop capacity]
  unfold qsAfterPermRateOnlyCache
  dsimp
  exact TraceNabla.MirrorsQueryLog_append_perm_insert normal.baseMirror sIn
    (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).1

omit [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- At the materialized cache occurrence, the canonical `E_cap` clause is exactly the ordinary
duplicate-capacity predicate for the terminal base entry.  This gives the rate-only sampler a
paper-facing event with no eager-cache approximation. -/
lemma rateOnlyCacheHit_E_cap_at_iff
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput normal.state.rateCacheP sIn = some (tail, cacheTail))
    (capacity : Vector U (SpongeSize.C U)) :
    BadEventDS.E_cap_at
        (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
          normal.state sIn tail cacheTail capacity).trace
        (getBaseTrace normal.state.trace).length ↔
      BadEventDS.isDuplicatedPriorCapacity
        (getBaseTrace normal.state.trace ++
          [⟨dsPermQuery sIn,
            (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).1⟩])
        ⟨(getBaseTrace normal.state.trace).length, by simp⟩
        (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).1.capacitySegment := by
  let sOut := materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity |>.1
  let post := qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
    normal.state sIn tail cacheTail capacity
  let base := getBaseTrace normal.state.trace
  let terminal : Sigma (duplexSpongeOracle StmtIn U) := ⟨dsPermQuery sIn, sOut⟩
  have hbase : getBaseTrace post.trace = base ++ [terminal] := by
    simpa [post, base, sOut] using
      (qsAfterPermRateOnlyCache_getBaseTrace (T_H := T_H) (T_P := T_P)
        normal hcache sIn tail cacheTail hpop capacity)
  let jPost : Fin (getBaseTrace post.trace).length :=
    ⟨base.length, by rw [hbase]; simp⟩
  let jBase : Fin (base ++ [terminal]).length :=
    ⟨base.length, by simp⟩
  have hentry : (getBaseTrace post.trace)[jPost] = terminal := by
    have hpostlen : base.length < (getBaseTrace post.trace).length := by
      rw [hbase]
      simp
    have hentry' : (getBaseTrace post.trace)[base.length]'hpostlen = terminal := by
      calc
        (getBaseTrace post.trace)[base.length]'hpostlen =
            (base ++ [terminal])[base.length]'(by simp) :=
          List.getElem_of_eq hbase hpostlen
        _ = terminal := by simp
    simpa [jPost] using hentry'
  have htransport :
      BadEventDS.isDuplicatedPriorCapacity (getBaseTrace post.trace) jPost sOut.capacitySegment ↔
        BadEventDS.isDuplicatedPriorCapacity (base ++ [terminal]) jBase sOut.capacitySegment := by
    simpa [jBase] using
      (BadEventDS.isDuplicatedPriorCapacity_eq_of_eq hbase jPost sOut.capacitySegment)
  constructor
  · intro hcap
    have hdup := BadEventDS.isDuplicatedPriorCapacity_of_E_cap_at_perm
      (trace := post.trace) hentry (by simpa [post, base] using hcap)
    have := htransport.mp hdup
    simpa [post, base, sOut, terminal, jBase] using this
  · intro hdup
    apply BadEventDS.E_cap_at_of_perm_at_isDuplicatedPriorCapacity (trace := post.trace) hentry
    apply htransport.mpr
    simpa [post, base, sOut, terminal, jBase] using hdup

omit [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- On the continuing side of a lazy cache pop, the materialized output cannot already be a
pending cache key.  An old key has a retained forward-origin entry in the base trace; if it were
the new output, the two distinct forward entries would share an answer capacity, contradicting
the monitor's `¬E` certificate.  This supplies the fresh-key premise for the raw cache
rekeying lemma. -/
lemma rateOnlyCacheHit_output_not_pending_key_of_not_E
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput normal.state.rateCacheP sIn = some (tail, cacheTail))
    (capacity : Vector U (SpongeSize.C U))
    (hclean : ¬ BadEventDS.E
      (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
        normal.state sIn tail cacheTail capacity).trace) :
    ∀ entry ∈ cacheTail,
      entry.stateIn ≠
        (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).1 := by
  have hbase := qsAfterPermRateOnlyCache_getBaseTrace (T_H := T_H) (T_P := T_P)
    normal hcache sIn tail cacheTail hpop capacity
  intro entry hentry heq
  have hentryOld := popRateOnlyTailByInput_rest_subset
    normal.state.rateCacheP sIn tail cacheTail hpop entry hentry
  obtain ⟨sourceIn, horigin⟩ := hcache.origin entry hentryOld
  exact (BadEventDS.answerCap_append_singleton_fresh hbase
    (BadEventDS.not_E_dup_of_not_E _ hclean)).1 _ horigin
    (by simpa [BadEventDS.answerCap] using
      congrArg CanonicalSpongeState.capacitySegment heq.symm)

omit [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- The cache-key part of the stopped invariant is preserved by every continuing lazy-tail
consumption.  The semantic work is the preceding `¬E` fresh-key lemma; the rest is the generic
one-entry rekeying algebra of `D2SRateOnlyCache`. -/
lemma rateOnlyCacheHit_keys_nodup_of_not_E
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput normal.state.rateCacheP sIn = some (tail, cacheTail))
    (capacity : Vector U (SpongeSize.C U))
    (hclean : ¬ BadEventDS.E
      (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
        normal.state sIn tail cacheTail capacity).trace) :
    RateOnlyCacheKeysNodup
      (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
        normal.state sIn tail cacheTail capacity).rateCacheP := by
  exact materializePoppedRateOnlyTail_keys_nodup normal.state.rateCacheP sIn tail cacheTail
    capacity hcache.keysNodup hpop
    (rateOnlyCacheHit_output_not_pending_key_of_not_E (T_H := T_H) (T_P := T_P)
      normal hcache sIn tail cacheTail hpop capacity hclean)

omit [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- The output of a continuing lazy cache pop has not already occurred as a forward-query
input.  If it had, the new output capacity would equal that earlier query capacity; if the
matching entry were the new one itself, the equality would be at the same position.  Both cases
are exactly ruled out by the `E_cap` component of the clean post-state. -/
lemma rateOnlyCacheHit_output_forward_unseen_of_not_E
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput normal.state.rateCacheP sIn = some (tail, cacheTail))
    (capacity : Vector U (SpongeSize.C U))
    (hclean : ¬ BadEventDS.E
      (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
        normal.state sIn tail cacheTail capacity).trace) :
    ∀ laterOut : CanonicalSpongeState U,
      (⟨dsPermQuery
          (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).1, laterOut⟩ :
          Sigma (duplexSpongeOracle StmtIn U)) ∉
        getBaseTrace
          (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
            normal.state sIn tail cacheTail capacity).trace := by
  have hbase := qsAfterPermRateOnlyCache_getBaseTrace (T_H := T_H) (T_P := T_P)
    normal hcache sIn tail cacheTail hpop capacity
  intro laterOut hmem
  exact ProverTransform.answerCap_append_singleton_ne_queryCap hbase
    (BadEventDS.not_E_dup_of_not_E _ hclean)
    (hbase ▸ hmem) rfl rfl

omit [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- A clean lazy-tail consumption preserves all three private cache obligations needed by the
raw prefix certificate: unique outstanding keys, retained-forward provenance, and forward-unseen
keys.  The residual tail (when present) is justified by the new materialized forward entry;
every other tail inherits its old proof through the one-entry base-trace extension. -/
lemma rateOnlyCacheHit_cacheInvariant_of_not_E
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput normal.state.rateCacheP sIn = some (tail, cacheTail))
    (capacity : Vector U (SpongeSize.C U))
    (hclean : ¬ BadEventDS.E
      (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
        normal.state sIn tail cacheTail capacity).trace) :
    D2SRateOnlyCacheInvariant
      ⟨qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
          normal.state sIn tail cacheTail capacity,
        hclean,
        qsAfterPermRateOnlyCache_mirrors (T_H := T_H) (T_P := T_P)
          normal.state sIn tail cacheTail capacity normal.mirror,
        qsAfterPermRateOnlyCache_mirrors_base (T_H := T_H) (T_P := T_P)
          normal hcache sIn tail cacheTail hpop capacity⟩ := by
  let sOut := (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).1
  refine hcache.of_forward_rekey sIn sOut
    (qsAfterPermRateOnlyCache_getBaseTrace (T_H := T_H) (T_P := T_P)
      normal hcache sIn tail cacheTail hpop capacity)
    (rateOnlyCacheHit_keys_nodup_of_not_E (T_H := T_H) (T_P := T_P)
      normal hcache sIn tail cacheTail hpop capacity hclean) ?_
    (rateOnlyCacheHit_output_forward_unseen_of_not_E (T_H := T_H) (T_P := T_P)
      normal hcache sIn tail cacheTail hpop capacity hclean)
  intro entry he
  change entry ∈ (materializePoppedRateOnlyTail (U := U) sIn tail cacheTail capacity).2 at he
  rcases materializePoppedRateOnlyTail_mem_cases sIn tail cacheTail capacity entry he with
    hrest | ⟨successorTail, hadvance, hentry⟩
  · exact Or.inl
      ⟨popRateOnlyTailByInput_rest_subset normal.state.rateCacheP sIn tail cacheTail hpop
        entry hrest,
        popRateOnlyTailByInput_rest_key_ne normal.state.rateCacheP sIn tail cacheTail
          hcache.keysNodup hpop entry hrest⟩
  · subst entry
    exact Or.inr rfl

omit [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- A continuing rate-only cache pop leaves hash lookup exactness unchanged. Its clean trace
already guarantees exact forward and inverse permutation lookups. -/
lemma rateOnlyCacheHit_tableExact_of_not_E
    (normal : D2SRateOnlyNormalState
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hexact : D2SRateOnlyTableExact normal)
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput normal.state.rateCacheP sIn = some (tail, cacheTail))
    (capacity : Vector U (SpongeSize.C U))
    (hclean : ¬ BadEventDS.E
      (qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
        normal.state sIn tail cacheTail capacity).trace) :
    D2SRateOnlyTableExact
      ⟨qsAfterPermRateOnlyCache (T_H := T_H) (T_P := T_P)
          normal.state sIn tail cacheTail capacity,
        hclean,
        qsAfterPermRateOnlyCache_mirrors (T_H := T_H) (T_P := T_P)
          normal.state sIn tail cacheTail capacity normal.mirror,
        qsAfterPermRateOnlyCache_mirrors_base (T_H := T_H) (T_P := T_P)
          normal hcache sIn tail cacheTail hpop capacity⟩ := by
  exact ⟨hexact.hashExact⟩

end DuplexSpongeFS.KeyLemma
