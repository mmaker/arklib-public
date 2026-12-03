/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.QueryEffects

/-!
# Invariant certificates for the raw rate-only step

The executable `d2sQueryStep` supplies the successor. On a good trace its supported
successors retain exact lookup and cache provenance, without introducing a second executor
or imposing any distributional assumption on the verifier-message handler.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)]

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Observer" => D2SRateOnlyObserverState (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

omit [VCVCompatible U] in
/-- Every supported good raw successor retains the full lookup and cache certificate.
This is a support theorem about the original oracle computation, before interpreting it. -/
theorem observer_exists_of_good_raw_step
    (observer : Observer) (dq : (duplexSpongeOracle StmtIn U).Domain)
    (answer : (duplexSpongeOracle StmtIn U).Range dq) (next : QState)
    (hs : some (answer, next) ∈ support (((d2sQueryStep dq).run observer.normal.state).run))
    (hgood : ¬ BadEventDS.E next.trace) :
    ∃ nextObserver : Observer, nextObserver.normal.state = next := by
  have unchanged (qs : QState)
      (table : qs.trΔ = observer.normal.state.trΔ)
      (cache : qs.rateCacheP = observer.normal.state.rateCacheP)
      (base : getBaseTrace qs.trace = getBaseTrace observer.normal.state.trace)
      (mirror : qs.trΔ.MirrorsQueryLog qs.trace) :
      ∃ after : Observer, after.normal.state = qs := by
    let normal : D2SRateOnlyNormalState :=
      ⟨qs, observer.normal.monitorPassed_of_getBaseTrace_eq qs base, mirror,
        by rw [base, table]; exact observer.normal.baseMirror⟩
    refine ⟨⟨normal, ⟨?_⟩, ?_⟩, rfl⟩
    · intro stmt cap hmem
      dsimp only [normal] at hmem ⊢
      rw [table] at hmem ⊢
      exact observer.tableExact.hashExact stmt cap hmem
    · exact observer.cacheInvariant.of_baseTrace_append cache []
        (by simpa only [List.append_nil] using base) (by intros; simp)
  /- An ordinary fresh permutation occurrence preserves exact hash lookup and extends the
  permutation lookup table as a partial bijection on its continuing branch. -/
  have forwardFresh (state answer : CanonicalSpongeState U)
      (hcache : ∀ entry ∈ observer.normal.state.rateCacheP, entry.stateIn ≠ state)
      (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace observer.normal.state.trace)
        (⟨dsPermQuery state, answer⟩ : Sigma (duplexSpongeOracle StmtIn U)))
      (hgood : ¬ BadEventDS.E (qsAfterPermForwardFresh observer.normal.state state answer).trace) :
      ∃ after : Observer,
        after.normal.state = qsAfterPermForwardFresh observer.normal.state state answer := by
    let mirrors := qsAfterPermForwardFresh_mirrors observer.normal state answer hnr
    refine ⟨⟨⟨_, hgood, mirrors.1, mirrors.2⟩,
      ⟨observer.tableExact.hashExact⟩, ?_⟩, rfl⟩
    exact observer.cacheInvariant.qsAfterPermForwardFresh observer.normal state answer
      hcache hnr hgood
  have effect := D2SQueryEffect.of_source_run
    (fun _ (_ : Unit) _ _ => True) dq observer.normal.state () () answer next
    (QuerySourceRun.of_support _ _ hs)
  cases effect with
  | hashHit stmt cap hl =>
    exact unchanged _ rfl rfl
      (qsAfterHashHit_getBaseTrace observer.normal stmt cap hl)
      (qsAfterHashHit_mirrors observer.normal stmt cap hl).1
  /- Exact lookup tables after a continuing hash miss.  This is the first ordinary observer
  transition: unlike the cache-pop case, only the hash table changes, while the permutation view
  and the lazy-tail invariant are carried unchanged. -/
  | hashMiss stmt cap last hl draw =>
    have hnr := hashEntry_not_redundant_of_inlu_eq_none observer.normal observer.tableExact
      stmt cap hl
    let mirrors := qsAfterHashMiss_mirrors observer.normal stmt cap hnr
    refine ⟨⟨⟨_, hgood, mirrors.1, mirrors.2⟩, ⟨?_⟩, ?_⟩, rfl⟩
    · intro stmt' cap' hmem
      exact observer.tableExact.hashExact_insert stmt cap
        (observer.tableExact.noHashEntry_of_inlu_eq_none stmt hl) stmt' cap' hmem
    · exact observer.cacheInvariant.qsAfterHashMiss observer.normal stmt cap hnr hgood
  | cache state tail rest cap last hp draw =>
    let normal' : D2SRateOnlyNormalState :=
      ⟨qsAfterPermRateOnlyCache observer.normal.state state tail rest cap, hgood,
        qsAfterPermRateOnlyCache_mirrors observer.normal.state state tail rest cap
          observer.normal.mirror,
        qsAfterPermRateOnlyCache_mirrors_base observer.normal observer.cacheInvariant
          state tail rest hp cap⟩
    exact ⟨⟨normal',
      rateOnlyCacheHit_tableExact_of_not_E observer.normal observer.tableExact
        observer.cacheInvariant state tail rest hp cap hgood,
      rateOnlyCacheHit_cacheInvariant_of_not_E observer.normal observer.cacheInvariant
        state tail rest hp cap hgood⟩, rfl⟩
  | forwardHit state answer last hl callback =>
    exact unchanged _ rfl rfl
      (qsAfterPermForwardHit_getBaseTrace observer.normal state answer hl)
      (qsAfterPermForwardHit_mirrors observer.normal state answer hl).1
  | forwardFresh state answer last hl hp hn draw =>
    exact forwardFresh state answer ((popRateOnlyTailByInput_eq_none_iff _ _).mp hp)
      (permForwardEntry_not_redundant_of_inlu_eq_none observer.normal observer.tableExact
        state answer hl) hgood
  | source state out rho mid padded last blocks head rates cap hb hp hi hl callback
      padding draw hsplit =>
    have hcache := (popRateOnlyTailByInput_eq_none_iff _ _).mp hp
    have hnr := permForwardEntry_not_redundant_of_inlu_eq_none observer.normal observer.tableExact
      state (d2sSynthesisState head cap) hl
    cases ht : RateOnlyTail.ofBlocks? (U := U) rates with
    | none =>
      simp only [ht] at hgood ⊢
      exact forwardFresh state (d2sSynthesisState head cap) hcache hnr hgood
    /- A successful codec-image squeeze leaves the hash table unchanged. Its appended rate-only
    tail does not affect table exactness; permutation exactness follows from the clean trace. -/
    | some tail =>
      simp only [ht] at hgood ⊢
      let mirrors := qsAfterPermRateOnlyTailCreate_mirrors observer.normal state
        (d2sSynthesisState head cap) tail hnr
      refine ⟨⟨⟨_, hgood, mirrors.1, mirrors.2⟩,
        ⟨observer.tableExact.hashExact⟩, ?_⟩, rfl⟩
      exact rateOnlyTailCreate_cacheInvariant_of_not_E observer.normal observer.cacheInvariant
        state (d2sSynthesisState head cap) tail hcache hnr hgood
  | inverseHit state answer hl =>
    exact unchanged _ rfl rfl
      (qsAfterPermInverseHit_getBaseTrace observer.normal state answer hl)
      (qsAfterPermInverseHit_mirrors observer.normal state answer hl).1
  /- A fresh inverse occurrence leaves the hash table unchanged. The clean successor
  certificate supplies exactness of both permutation lookup directions. -/
  | inverseFresh state answer last hl draw =>
    have hnr := permInverseEntry_not_redundant_of_outlu_eq_none observer.normal observer.tableExact
      state answer hl
    let mirrors := qsAfterPermInverseFresh_mirrors observer.normal state answer hnr
    refine ⟨⟨⟨_, hgood, mirrors.1, mirrors.2⟩, ⟨observer.tableExact.hashExact⟩, ?_⟩, rfl⟩
    exact observer.cacheInvariant.qsAfterPermInverseFresh observer.normal state answer hnr hgood

end DuplexSpongeFS.KeyLemma
