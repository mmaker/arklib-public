/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ScanBasics

/-!
# Good-prefix states and transitions for rate-only `D2SQuery`

The raw oracle-wrapper state deliberately stays lightweight so Claim 5.22 can retain its
existing clean-walk proof.  Lemma 5.8 and the rate-only replacement for Claim 5.24, however, need
a stronger boundary: a reusable prefix has no bad event and its lookup tables mirror its public
trace exactly. A first bad occurrence is retained for the probability argument;
successor invariant certificates are required only while the trace remains good.

This module defines the monitor states (`D2SRateOnlyNormalState`, `D2SRateOnlyTableExact`,
`D2SRateOnlyCacheInvariant`, `D2SRateOnlyObserverState`) and the raw transition states
(`qsAfterHashHit`, `qsAfterHashMiss`, …) with their base-trace and mirror lemmas.
Table exactness and cache preservation live in `D2SRateOnlyMonitor.Observer`.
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

/-- A reusable rate-only D2S state.  The exact mirror is deliberately a monitor-boundary
invariant, rather than a proof field of raw `D2SQueryState`; this keeps the Claim 5.22
transitions unchanged while providing the semantic fact consumed by the first-bad proof. -/
structure D2SRateOnlyNormalState where
  state : QState
  monitorPassed : ¬ BadEventDS.E state.trace
  mirror : state.trΔ.MirrorsQueryLog state.trace
  /-- The table view also mirrors the **base** trace.  Redundant raw queries therefore cannot
  create a new bad-event occurrence; this is the fact the first-bad proof uses to classify
  ordinary table hits as zero-cost transitions. -/
  baseMirror : state.trΔ.MirrorsQueryLog (getBaseTrace state.trace)

local notation "RateOnlyNormal" => D2SRateOnlyNormalState (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

/-- Exact hash lookups at a good-prefix boundary. Permutation lookup exactness follows from
`monitorPassed` and the raw table invariant, so it needs no separate preservation certificate. -/
structure D2SRateOnlyTableExact
    (normal : RateOnlyNormal) : Prop where
  hashExact : ∀ stmt cap, (stmt, cap) ∈ TraceTableOps.entries normal.state.trΔ.h →
    TraceTableOps.inlu normal.state.trΔ.h stmt = some cap

/-- A good prefix already makes its recorded permutation table a partial bijection. -/
lemma D2SRateOnlyTableExact.permExact
    {normal : RateOnlyNormal}
    (_hexact : D2SRateOnlyTableExact normal)
    (sIn sOut : CanonicalSpongeState U)
    (hmem : (sIn, sOut) ∈ TraceTableOps.entries normal.state.trΔ.p) :
    TraceTableOps.inlu normal.state.trΔ.p sIn = some sOut ∧
      TraceTableOps.outlu normal.state.trΔ.p sOut = some sIn :=
  ⟨Hyb0Hyb1.inlu_p_eq_some_of_not_E _ _ normal.monitorPassed normal.state.h_inv hmem,
    Hyb0Hyb1.outlu_p_eq_some_of_not_E _ _ normal.monitorPassed normal.state.h_inv hmem⟩

/-- A hash-table lookup miss excludes every matching entry from the exact table. -/
lemma D2SRateOnlyTableExact.noHashEntry_of_inlu_eq_none
    {normal : RateOnlyNormal}
    (hexact : D2SRateOnlyTableExact normal)
    (stmt : StmtIn) (hmiss : TraceTableOps.inlu normal.state.trΔ.h stmt = none) :
    ∀ cap, (stmt, cap) ∉ TraceTableOps.entries normal.state.trΔ.h := by
  intro cap hmem
  have := hexact.hashExact stmt cap hmem
  rw [hmiss] at this
  simp at this

/-- A permutation lookup miss excludes every normalized mapping with that input. -/
lemma D2SRateOnlyTableExact.noPermEntry_of_inlu_eq_none
    {normal : RateOnlyNormal}
    (hexact : D2SRateOnlyTableExact normal)
    (sIn : CanonicalSpongeState U)
    (hmiss : TraceTableOps.inlu normal.state.trΔ.p sIn = none) :
    ∀ sOut, (sIn, sOut) ∉ TraceTableOps.entries normal.state.trΔ.p := by
  intro sOut hmem
  have := (hexact.permExact sIn sOut hmem).1
  rw [hmiss] at this
  simp at this

/-- An inverse permutation lookup miss excludes every normalized mapping with that output. -/
lemma D2SRateOnlyTableExact.noPermEntry_of_outlu_eq_none
    {normal : RateOnlyNormal}
    (hexact : D2SRateOnlyTableExact normal)
    (sOut : CanonicalSpongeState U)
    (hmiss : TraceTableOps.outlu normal.state.trΔ.p sOut = none) :
    ∀ sIn, (sIn, sOut) ∉ TraceTableOps.entries normal.state.trΔ.p := by
  intro sIn hmem
  have := (hexact.permExact sIn sOut hmem).2
  rw [hmiss] at this
  simp at this

/-- An `E_func` witness on a one-entry extension of a clean normal-state base trace must use the
new terminal entry, against an older entry of the base trace. -/
private lemma E_func_append_singleton_terminal
    (normal : RateOnlyNormal)
    (postTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (newEntry : Sigma (duplexSpongeOracle StmtIn U))
    (hpost : getBaseTrace postTrace = getBaseTrace normal.state.trace ++ [newEntry])
    (hE : BadEventDS.E_func postTrace) :
    ∃ stateIn stateOut : CanonicalSpongeState U, ∃ old ∈ getBaseTrace normal.state.trace,
      (newEntry = ⟨.inr <| .inl stateIn, stateOut⟩ ∧
        ((∃ o : CanonicalSpongeState U, old = ⟨.inr <| .inl stateIn, o⟩ ∧ o ≠ stateOut) ∨
          (∃ o : CanonicalSpongeState U, old = ⟨.inr <| .inr o, stateIn⟩ ∧ o ≠ stateOut))) ∨
      (newEntry = ⟨.inr <| .inr stateOut, stateIn⟩ ∧
        ((∃ i : CanonicalSpongeState U, old = ⟨.inr <| .inr stateOut, i⟩ ∧ i ≠ stateIn) ∨
          (∃ i : CanonicalSpongeState U, old = ⟨.inr <| .inl i, stateOut⟩ ∧ i ≠ stateIn))) := by
  obtain ⟨j, stateIn, stateOut, hw⟩ := hE
  have hlen : (getBaseTrace postTrace).length = (getBaseTrace normal.state.trace).length + 1 := by
    simp [hpost]
  have hl : ∀ (i : Fin (getBaseTrace postTrace).length)
      (hi : i.val < (getBaseTrace normal.state.trace).length),
      (getBaseTrace postTrace)[i] = (getBaseTrace normal.state.trace)[i.val] :=
    fun i hi => (List.getElem_of_eq hpost i.isLt).trans (List.getElem_append_left hi)
  have hj : ¬ j.val < (getBaseTrace normal.state.trace).length := by
    intro hj
    apply normal.monitorPassed
    right
    refine ⟨⟨j, hj⟩, stateIn, stateOut, ?_⟩
    rcases hw with ⟨hc, j', hj', hp⟩ | ⟨hc, j', hj', hp⟩
    · refine Or.inl ⟨(hl j hj).symm.trans hc, ⟨j', by omega⟩, hj', ?_⟩
      simpa only [hl j' (by omega), Fin.getElem_fin] using hp
    · refine Or.inr ⟨(hl j hj).symm.trans hc, ⟨j', by omega⟩, hj', ?_⟩
      simpa only [hl j' (by omega), Fin.getElem_fin] using hp
  have hnew : (getBaseTrace postTrace)[j] = newEntry := by
    rw [Fin.getElem_fin, List.getElem_of_eq hpost j.isLt, List.getElem_append_right (by omega)]
    simp only [List.getElem_singleton]
  refine ⟨stateIn, stateOut, ?_⟩
  rcases hw with ⟨hc, j', hj', hp⟩ | ⟨hc, j', hj', hp⟩
  · refine ⟨_, List.getElem_mem (show j'.val < _ by omega), Or.inl ⟨hnew.symm.trans hc, ?_⟩⟩
    simp only [hl j' (by omega)] at hp
    exact hp
  · refine ⟨_, List.getElem_mem (show j'.val < _ by omega), Or.inr ⟨hnew.symm.trans hc, ?_⟩⟩
    simp only [hl j' (by omega)] at hp
    exact hp
/-- Appending one fresh forward occurrence at a forward-table miss cannot introduce
`E_func`.  An old witness is ruled out by the exact predecessor table; a witness at the new
terminal occurrence would give an old normalized pair with the same input, contradicting the
miss.  This intentionally does not assume that the sampled capacity is fresh: that separate
possibility is exactly the `E_cap` event charged by Lemma 5.8. -/
lemma not_E_func_of_append_forward_miss
    (normal : RateOnlyNormal)
    (hexact : D2SRateOnlyTableExact normal)
    (postTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (sIn sOut : CanonicalSpongeState U)
    (hpost : getBaseTrace postTrace =
      getBaseTrace normal.state.trace ++ [⟨dsPermQuery sIn, sOut⟩])
    (hmiss : TraceTableOps.inlu normal.state.trΔ.p sIn = none) :
    ¬ BadEventDS.E_func postTrace := by
  intro hE
  obtain ⟨stateIn, stateOut, old, hmem, ⟨hnew, hold⟩ | ⟨hnew, -⟩⟩ :=
    E_func_append_singleton_terminal normal postTrace _ hpost hE
  · obtain ⟨rfl, -⟩ : sIn = stateIn ∧ _ := by simpa [dsPermQuery] using hnew
    have hentry : ∃ o, (sIn, o) ∈ TraceTableOps.entries normal.state.trΔ.p := by
      rcases hold with ⟨o, rfl, -⟩ | ⟨o, rfl, -⟩
      · exact ⟨o, (normal.baseMirror.2 sIn o).mp (Or.inl hmem)⟩
      · exact ⟨o, (normal.baseMirror.2 sIn o).mp (Or.inr hmem)⟩
    obtain ⟨o, ho⟩ := hentry
    exact hexact.noPermEntry_of_inlu_eq_none sIn hmiss o ho
  · simp [dsPermQuery] at hnew

/-- Appending one fresh inverse occurrence at an inverse-table miss cannot introduce `E_func`.
As in the forward case, a pre-existing witness contradicts the clean exact prefix, while a new
terminal inverse witness would make the predecessor's output hit the supposedly absent lookup. -/
lemma not_E_func_of_append_inverse_miss
    (normal : RateOnlyNormal)
    (hexact : D2SRateOnlyTableExact normal)
    (postTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (sOut sIn : CanonicalSpongeState U)
    (hpost : getBaseTrace postTrace =
      getBaseTrace normal.state.trace ++ [⟨dsPermInvQuery sOut, sIn⟩])
    (hmiss : TraceTableOps.outlu normal.state.trΔ.p sOut = none) :
    ¬ BadEventDS.E_func postTrace := by
  intro hE
  obtain ⟨stateIn, stateOut, old, hmem, ⟨hnew, -⟩ | ⟨hnew, hold⟩⟩ :=
    E_func_append_singleton_terminal normal postTrace _ hpost hE
  · simp [dsPermInvQuery] at hnew
  · obtain ⟨rfl, -⟩ : sOut = stateOut ∧ _ := by simpa [dsPermInvQuery] using hnew
    have hentry : ∃ i, (i, sOut) ∈ TraceTableOps.entries normal.state.trΔ.p := by
      rcases hold with ⟨i, rfl, -⟩ | ⟨i, rfl, -⟩
      · exact ⟨i, (normal.baseMirror.2 i sOut).mp (Or.inr hmem)⟩
      · exact ⟨i, (normal.baseMirror.2 i sOut).mp (Or.inl hmem)⟩
    obtain ⟨i, hi⟩ := hentry
    exact hexact.noPermEntry_of_outlu_eq_none sOut hmiss i hi

/-- Appending a hash occurrence cannot introduce `E_func`: neither orientation of an
`E_func` witness can use a terminal hash entry, so every alleged witness transports back to the
already clean base trace. -/
lemma not_E_func_of_append_hash
    (normal : RateOnlyNormal)
    (postTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U))
    (hpost : getBaseTrace postTrace =
      getBaseTrace normal.state.trace ++ [⟨dsHashQuery stmt, cap⟩]) :
    ¬ BadEventDS.E_func postTrace := by
  intro hE
  obtain ⟨stateIn, stateOut, old, -, ⟨hnew, -⟩ | ⟨hnew, -⟩⟩ :=
    E_func_append_singleton_terminal normal postTrace _ hpost hE <;>
    simp [dsHashQuery] at hnew

/-- A certified raw hash miss is a nonredundant base-trace occurrence. -/
lemma hashEntry_not_redundant_of_inlu_eq_none
    (normal : RateOnlyNormal)
    (hexact : D2SRateOnlyTableExact normal)
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U))
    (hmiss : TraceTableOps.inlu normal.state.trΔ.h stmt = none) :
    ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) := by
  intro hred
  apply hexact.noHashEntry_of_inlu_eq_none stmt hmiss cap
  apply (normal.baseMirror.1 stmt cap).mp
  exact hred

/-- A certified raw forward-table miss is a nonredundant base-trace occurrence. -/
lemma permForwardEntry_not_redundant_of_inlu_eq_none
    (normal : RateOnlyNormal)
    (hexact : D2SRateOnlyTableExact normal)
    (sIn sOut : CanonicalSpongeState U)
    (hmiss : TraceTableOps.inlu normal.state.trΔ.p sIn = none) :
    ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U)) := by
  intro hred
  apply hexact.noPermEntry_of_inlu_eq_none sIn hmiss sOut
  exact (normal.baseMirror.2 sIn sOut).mp hred

/-- A certified raw inverse-table miss is a nonredundant base-trace occurrence. -/
lemma permInverseEntry_not_redundant_of_outlu_eq_none
    (normal : RateOnlyNormal)
    (hexact : D2SRateOnlyTableExact normal)
    (sOut sIn : CanonicalSpongeState U)
    (hmiss : TraceTableOps.outlu normal.state.trΔ.p sOut = none) :
    ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermInvQuery sOut, sIn⟩ : Sigma (duplexSpongeOracle StmtIn U)) := by
  intro hred
  apply hexact.noPermEntry_of_outlu_eq_none sOut hmiss sIn
  rcases hred with hinverse | hforward
  · exact (normal.baseMirror.2 sIn sOut).mp (Or.inr hinverse)
  · exact (normal.baseMirror.2 sIn sOut).mp (Or.inl hforward)

/-- Provenance carried only by the stopped proof layer for pending rate-only tails.

Each outstanding key was produced by a retained forward base entry, and has not yet appeared as
a forward base-query input.  The raw state intentionally does not carry these proofs: Claim 5.22
continues to execute the same lightweight state, while Lemma 5.8 uses this fact exactly at a
cache consumption to show that the newly materialized occurrence is a genuine terminal base
entry. -/
structure D2SRateOnlyCacheInvariant
    (normal : RateOnlyNormal) where
  keysNodup : RateOnlyCacheKeysNodup normal.state.rateCacheP
  origin : ∀ entry ∈ normal.state.rateCacheP, ∃ sourceIn : CanonicalSpongeState U,
    (⟨dsPermQuery sourceIn, entry.stateIn⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ getBaseTrace normal.state.trace
  forwardUnseen : ∀ entry ∈ normal.state.rateCacheP, ∀ sOut : CanonicalSpongeState U,
    (⟨dsPermQuery entry.stateIn, sOut⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∉ getBaseTrace normal.state.trace

/-- Extending a trace preserves outstanding tails when the cache is unchanged and no new
forward query uses an outstanding key. This covers hits and ordinary fresh occurrences alike. -/
lemma D2SRateOnlyCacheInvariant.of_baseTrace_append
    {normal next : RateOnlyNormal}
    (hcache : D2SRateOnlyCacheInvariant normal)
    (hkeys : next.state.rateCacheP = normal.state.rateCacheP)
    (suffix : QueryLog (duplexSpongeOracle StmtIn U))
    (htrace : getBaseTrace next.state.trace = getBaseTrace normal.state.trace ++ suffix)
    (hunseen : ∀ entry ∈ normal.state.rateCacheP, ∀ sOut : CanonicalSpongeState U,
      (⟨dsPermQuery entry.stateIn, sOut⟩ :
        Sigma (duplexSpongeOracle StmtIn U)) ∉ suffix) :
    D2SRateOnlyCacheInvariant next := by
  refine ⟨hkeys ▸ hcache.keysNodup, ?_, ?_⟩
  · intro entry hentry
    obtain ⟨sourceIn, horigin⟩ := hcache.origin entry (hkeys ▸ hentry)
    exact ⟨sourceIn, htrace ▸ List.mem_append_left _ horigin⟩
  · intro entry hentry sOut hmem
    rcases List.mem_append.mp (htrace ▸ hmem) with hold | hnew
    · exact hcache.forwardUnseen entry (hkeys ▸ hentry) sOut hold
    · exact hunseen entry (hkeys ▸ hentry) sOut hnew

/-- A forward extension preserves inherited tails whose keys differ from the queried input.
Any new tail is keyed by the materialized output and inherits that occurrence as its origin. -/
lemma D2SRateOnlyCacheInvariant.of_forward_rekey
    {normal next : RateOnlyNormal}
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn sOut : CanonicalSpongeState U)
    (hbase : getBaseTrace next.state.trace = getBaseTrace normal.state.trace ++
      [(⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U))])
    (hkeys : RateOnlyCacheKeysNodup next.state.rateCacheP)
    (hshape : ∀ entry ∈ next.state.rateCacheP,
      (entry ∈ normal.state.rateCacheP ∧ entry.stateIn ≠ sIn) ∨ entry.stateIn = sOut)
    (hunseen : ∀ laterOut : CanonicalSpongeState U,
      (⟨dsPermQuery sOut, laterOut⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∉
        getBaseTrace next.state.trace) :
    D2SRateOnlyCacheInvariant next := by
  refine ⟨hkeys, ?_, ?_⟩
  · intro entry he
    rcases hshape entry he with ⟨hold, _⟩ | hkey
    · obtain ⟨sourceIn, horigin⟩ := hcache.origin entry hold
      exact ⟨sourceIn, hbase ▸ List.mem_append_left _ horigin⟩
    · refine ⟨sIn, hbase ▸ List.mem_append_right _ ?_⟩
      simp only [List.mem_singleton, hkey]
  · intro entry he laterOut hmem
    rcases hshape entry he with ⟨hold, hkey⟩ | hkey
    · rcases List.mem_append.mp (hbase ▸ hmem) with hprior | hnew
      · exact hcache.forwardUnseen entry hold laterOut hprior
      · apply hkey
        simpa only [dsPermQuery, Sum.inr.injEq, Sum.inl.injEq] using
          congrArg Sigma.fst (List.mem_singleton.mp hnew)
    · apply hunseen laterOut
      exact hkey ▸ hmem

/-- Consuming an outstanding tail really appends a new base occurrence.  The forward case of
redundancy is excluded by the outstanding-key invariant.  The inverse case would give two
distinct base entries with the same answer capacity (the entry that created the key and the
putative inverse entry), contradicting the clean monitor prefix. -/
lemma D2SRateOnlyCacheInvariant.cacheHit_not_redundant
    (normal : RateOnlyNormal)
    (hcache : D2SRateOnlyCacheInvariant normal)
    (sIn : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (cacheTail : List (RateOnlyCacheEntry (U := U)))
    (hpop : popRateOnlyTailByInput normal.state.rateCacheP sIn = some (tail, cacheTail))
    (sOut : CanonicalSpongeState U) :
    ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U)) := by
  rcases popRateOnlyTailByInput_some_mem normal.state.rateCacheP sIn tail cacheTail hpop with
    ⟨entry, hentry, hkey, htail⟩
  subst sIn
  rcases hcache.origin entry hentry with ⟨sourceIn, horigin⟩
  intro hred
  rcases hred with hfwd | hinv
  · exact hcache.forwardUnseen entry hentry sOut hfwd
  · have hdistinct :
        (⟨dsPermQuery sourceIn, entry.stateIn⟩ :
          Sigma (duplexSpongeOracle StmtIn U)) ≠
          ⟨dsPermInvQuery sOut, entry.stateIn⟩ := by
        simp
    have hcap := BadEventDS.answerCap_inj normal.state.trace
      (BadEventDS.not_E_dup_of_not_E normal.state.trace normal.monitorPassed)
      horigin hinv hdistinct
    exact hcap rfl

/-- Reusable invariant certificate for a good raw rate-only prefix. The executable D2S state
remains the `normal.state` field; exact lookup and outstanding-tail provenance are proof-only data.
Keeping this package outside `D2SQueryState` is what lets Claims 5.22 and 5.23 keep their lean
raw transition types while Lemma 5.8 and Claim 5.24 reason with a genuine partial permutation. -/
structure D2SRateOnlyObserverState where
  normal : RateOnlyNormal
  tableExact : D2SRateOnlyTableExact normal
  cacheInvariant : D2SRateOnlyCacheInvariant normal

/-- The initial raw state is a reusable monitor-passing prefix. -/
noncomputable def D2SRateOnlyNormalState.initial : RateOnlyNormal := by
  refine ⟨default, ?_, ?_, ?_⟩
  · change ¬ BadEventDS.E ([] : QueryLog (duplexSpongeOracle StmtIn U))
    simp [BadEventDS.E, BadEventDS.capacitySegmentDup,
      BadEventDS.capacitySegmentDupHash, BadEventDS.capacitySegmentDupPerm,
      BadEventDS.capacitySegmentDupPermInv, BadEventDS.E_func,
      getBaseTrace, getBaseTraceAux]
  · change TraceNabla.MirrorsQueryLog
      (⟨(TraceTableOps.empty : T_H), (TraceTableOps.empty : T_P)⟩ :
        TraceNabla T_H T_P StmtIn U) []
    exact TraceNabla.MirrorsQueryLog_empty_nil
  · change TraceNabla.MirrorsQueryLog
      (⟨(TraceTableOps.empty : T_H), (TraceTableOps.empty : T_P)⟩ :
        TraceNabla T_H T_P StmtIn U) (getBaseTrace [])
    simpa [getBaseTrace, getBaseTraceAux] using
      (TraceNabla.MirrorsQueryLog_empty_nil (T_H := T_H) (T_P := T_P)
        (StmtIn := StmtIn) (U := U))

/-- The initial oracle-wrapper state has no outstanding lazy tails, so the stopped cache
invariant starts vacuously.  This is the induction base for the private rate-only observer; it
does not alter the public D2S state or its Claim 5.22 execution. -/
lemma D2SRateOnlyCacheInvariant.initial :
    D2SRateOnlyCacheInvariant
      (D2SRateOnlyNormalState.initial
        (δ := δ) (T_H := T_H) (T_P := T_P)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) := by
  refine ⟨?_, ?_, ?_⟩
  · change RateOnlyCacheKeysNodup ([] : List (RateOnlyCacheEntry (U := U)))
    simp [RateOnlyCacheKeysNodup]
  · intro entry hentry
    change entry ∈ ([] : List (RateOnlyCacheEntry (U := U))) at hentry
    simp at hentry
  · intro entry hentry sOut
    change entry ∈ ([] : List (RateOnlyCacheEntry (U := U))) at hentry
    simp at hentry

/-- The empty initial D2S table is lookup-exact vacuously. -/
lemma D2SRateOnlyTableExact.initial :
    D2SRateOnlyTableExact
      (D2SRateOnlyNormalState.initial
        (δ := δ) (T_H := T_H) (T_P := T_P)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) := by
  constructor
  intro stmt cap hmem
  have hms : (stmt, cap) ∈ LawfulTraceTable.toMultiSet (TraceTableOps.empty : T_H) := by
    rw [← LawfulTraceTable.toMultiSet_ofEntries]
    exact Multiset.mem_coe.mpr hmem
  rw [LawfulTraceTable.toMultiSet_empty] at hms
  simp at hms

/-- The initial raw D2S state has exact empty tables and no outstanding tail. -/
noncomputable def D2SRateOnlyObserverState.initial : D2SRateOnlyObserverState
    (δ := δ) (T_H := T_H) (T_P := T_P)
    (StmtIn := StmtIn) (pSpec := pSpec) (U := U) :=
  ⟨D2SRateOnlyNormalState.initial
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U),
    D2SRateOnlyTableExact.initial
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U),
    D2SRateOnlyCacheInvariant.initial
      (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U)⟩

/-- The canonical rate-only observer starts at the empty raw trace, hence at base-trace length
zero.  This is the initial condition used by the global Lemma-5.8 first-bad estimate. -/
lemma D2SRateOnlyObserverState.initial_baseTrace_length :
    (getBaseTrace
      (D2SRateOnlyObserverState.initial
        (δ := δ) (T_H := T_H) (T_P := T_P)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U)).normal.state.trace).length = 0 := by
  change (getBaseTrace ([] : QueryLog (duplexSpongeOracle StmtIn U))).length = 0
  simp [getBaseTrace, getBaseTraceAux]

/-- Exactness of the hash lookup view is preserved by a fresh table addition.  The premise says
that the new hash key was absent from the current table; it is exactly what a monitored hash-miss
branch establishes before sampling its one capacity block. -/
lemma D2SRateOnlyTableExact.hashExact_add
    {normal : RateOnlyNormal}
    (hexact : D2SRateOnlyTableExact normal)
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U))
    (hnew : ∀ cap', (stmt, cap') ∉ TraceTableOps.entries normal.state.trΔ.h) :
    ∀ stmt' cap', (stmt', cap') ∈
        TraceTableOps.entries (TraceTableOps.add normal.state.trΔ.h stmt cap) →
      TraceTableOps.inlu (TraceTableOps.add normal.state.trΔ.h stmt cap) stmt' = some cap' := by
  intro stmt' cap' hmem
  rw [TraceTableOps.mem_entries_add_iff] at hmem
  rcases hmem with hEq | hOld
  · cases hEq
    exact TraceTableOps.inlu_add_eq_some_of_no_input normal.state.trΔ.h stmt cap hnew
  · apply TraceTableOps.inlu_add_eq_some_of_exact_of_ne_input
      normal.state.trΔ.h stmt stmt' cap cap'
      (hexact.hashExact stmt' cap' hOld)
    intro hEq
    subst stmt'
    exact hnew cap' hOld

/-- The fresh-key exactness theorem in the set-semantic insertion vocabulary used by D2S. -/
lemma D2SRateOnlyTableExact.hashExact_insert
    {normal : RateOnlyNormal}
    (hexact : D2SRateOnlyTableExact normal)
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U))
    (hnew : ∀ cap', (stmt, cap') ∉ TraceTableOps.entries normal.state.trΔ.h) :
    ∀ stmt' cap', (stmt', cap') ∈
        TraceTableOps.entries (TraceTableOps.insert normal.state.trΔ.h stmt cap) →
      TraceTableOps.inlu (TraceTableOps.insert normal.state.trΔ.h stmt cap) stmt' = some cap' := by
  rw [TraceTableOps.insert_eq_add_of_not_mem _ _ _ (hnew cap)]
  exact hexact.hashExact_add stmt cap hnew

/-- The raw state after an ordinary hash-table hit.  It records the query occurrence but does
not modify either lookup table or a pending rate-only tail. -/
def qsAfterHashHit
    (qs : QState)
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U)) :
    QState :=
  { qs with
    trace := qs.trace ++ [⟨dsHashQuery stmt, cap⟩]
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_any qs.h_inv ⟨dsHashQuery stmt, cap⟩ }

/-- Any raw successor with the same base trace inherits a clean monitor status.  Factoring
`BadEventDS.E` through `EOnBase` hides the dependent base-trace indices behind one stable API. -/
lemma D2SRateOnlyNormalState.monitorPassed_of_getBaseTrace_eq
    (normal : RateOnlyNormal)
    (qs' : QState)
    (hbase : getBaseTrace qs'.trace = getBaseTrace normal.state.trace) :
    ¬ BadEventDS.E qs'.trace := by
  rw [BadEventDS.E_iff_EOnBase, hbase]
  intro hbad
  exact normal.monitorPassed
    ((BadEventDS.E_iff_EOnBase (trace := normal.state.trace)).mpr hbad)

/-- A table hit is redundant at the base-trace level.  The base table mirror supplies the old
occurrence, so appending it to the raw log cannot introduce a new Def. 5.7 bad event. -/
lemma qsAfterHashHit_getBaseTrace
    (normal : RateOnlyNormal)
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U))
    (hlookup : TraceTableOps.inlu normal.state.trΔ.h stmt = some cap) :
    getBaseTrace (qsAfterHashHit normal.state stmt cap).trace =
      getBaseTrace normal.state.trace := by
  apply getBaseTrace_append_singleton_of_mem
  exact (normal.baseMirror.1 stmt cap).mpr
    (TraceTableOps.mem_entries_of_inlu_eq_some hlookup)

/-- A hash-table hit preserves the stopped monitor's two trace/table mirrors. -/
lemma qsAfterHashHit_mirrors
    (normal : RateOnlyNormal)
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U))
    (hlookup : TraceTableOps.inlu normal.state.trΔ.h stmt = some cap) :
    ((qsAfterHashHit normal.state stmt cap).trΔ
      |>.MirrorsQueryLog (qsAfterHashHit normal.state stmt cap).trace) ∧
    ((qsAfterHashHit normal.state stmt cap).trΔ
      |>.MirrorsQueryLog (getBaseTrace (qsAfterHashHit normal.state stmt cap).trace)) := by
  have hmem : (stmt, cap) ∈ TraceTableOps.entries normal.state.trΔ.h :=
    TraceTableOps.mem_entries_of_inlu_eq_some hlookup
  constructor
  · exact TraceNabla.MirrorsQueryLog_append_hash_existing normal.mirror stmt cap hmem
  · rw [qsAfterHashHit_getBaseTrace normal stmt cap hlookup]
    exact normal.baseMirror

/-- The `E_cap ∨ E_func` monitor remains false at an ordinary hash-table hit, because its
definition observes only the unchanged base trace. -/
lemma qsAfterHashHit_monitorPassed
    (normal : RateOnlyNormal)
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U))
    (hlookup : TraceTableOps.inlu normal.state.trΔ.h stmt = some cap) :
    ¬ BadEventDS.E (qsAfterHashHit normal.state stmt cap).trace := by
  apply normal.monitorPassed_of_getBaseTrace_eq
  exact qsAfterHashHit_getBaseTrace normal stmt cap hlookup

/-- The raw state after a hash-table miss and its one freshly sampled capacity answer. -/
def qsAfterHashMiss
    (qs : QState)
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U)) :
    QState :=
  { qs with
    trace := qs.trace ++ [⟨dsHashQuery stmt, cap⟩]
    trΔ := { qs.trΔ with h := TraceTableOps.insert qs.trΔ.h stmt cap }
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_hash qs.h_inv stmt cap }

/-- A certified hash miss appends precisely one base-trace occurrence.  Certification is local:
the eventual complete executor proves it from its table invariant, while this transition stays
usable by any stopped schedule that has already discharged that structural fact. -/
lemma qsAfterHashMiss_getBaseTrace
    (normal : RateOnlyNormal)
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U))
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U))) :
    getBaseTrace (qsAfterHashMiss normal.state stmt cap).trace =
      getBaseTrace normal.state.trace ++ [⟨dsHashQuery stmt, cap⟩] := by
  exact getBaseTrace_append_singleton_of_not_redundant _ _ hnr

/-- A hash miss can only be the capacity event associated with its new hash answer; it cannot
create a permutation-functional conflict. -/
lemma qsAfterHashMiss_not_E_func
    (normal : RateOnlyNormal)
    (hexact : D2SRateOnlyTableExact normal)
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U))
    (hmiss : TraceTableOps.inlu normal.state.trΔ.h stmt = none) :
    ¬ BadEventDS.E_func (qsAfterHashMiss normal.state stmt cap).trace := by
  apply not_E_func_of_append_hash normal (qsAfterHashMiss normal.state stmt cap).trace stmt cap
  exact qsAfterHashMiss_getBaseTrace normal stmt cap
    (hashEntry_not_redundant_of_inlu_eq_none normal hexact stmt cap hmiss)

/-- A certified fresh hash occurrence preserves both stopped-monitor table views. -/
lemma qsAfterHashMiss_mirrors
    (normal : RateOnlyNormal)
    (stmt : StmtIn) (cap : Vector U (SpongeSize.C U))
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U))) :
    ((qsAfterHashMiss normal.state stmt cap).trΔ
      |>.MirrorsQueryLog (qsAfterHashMiss normal.state stmt cap).trace) ∧
    ((qsAfterHashMiss normal.state stmt cap).trΔ
      |>.MirrorsQueryLog (getBaseTrace (qsAfterHashMiss normal.state stmt cap).trace)) := by
  constructor
  · exact TraceNabla.MirrorsQueryLog_append_hash_insert normal.mirror stmt cap
  · rw [qsAfterHashMiss_getBaseTrace normal stmt cap hnr]
    exact TraceNabla.MirrorsQueryLog_append_hash_insert normal.baseMirror stmt cap

/-- The raw state after a permutation-table hit. -/
def qsAfterPermForwardHit
    (qs : QState)
    (sIn sOut : CanonicalSpongeState U) :
    QState :=
  { qs with
    trace := qs.trace ++ [⟨dsPermQuery sIn, sOut⟩]
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_any qs.h_inv ⟨dsPermQuery sIn, sOut⟩ }

/-- A forward lookup hit is redundant whether the normalized mapping was first recorded in the
forward or inverse orientation. -/
lemma qsAfterPermForwardHit_getBaseTrace
    (normal : RateOnlyNormal)
    (sIn sOut : CanonicalSpongeState U)
    (hlookup : TraceTableOps.inlu normal.state.trΔ.p sIn = some sOut) :
    getBaseTrace (qsAfterPermForwardHit normal.state sIn sOut).trace =
      getBaseTrace normal.state.trace := by
  apply getBaseTrace_append_singleton_of_redundant
  exact (normal.baseMirror.2 sIn sOut).mpr
    (TraceTableOps.mem_entries_of_inlu_eq_some hlookup)

/-- A permutation-table hit preserves both stopped-monitor mirrors. -/
lemma qsAfterPermForwardHit_mirrors
    (normal : RateOnlyNormal)
    (sIn sOut : CanonicalSpongeState U)
    (hlookup : TraceTableOps.inlu normal.state.trΔ.p sIn = some sOut) :
    ((qsAfterPermForwardHit normal.state sIn sOut).trΔ
      |>.MirrorsQueryLog (qsAfterPermForwardHit normal.state sIn sOut).trace) ∧
    ((qsAfterPermForwardHit normal.state sIn sOut).trΔ
      |>.MirrorsQueryLog
        (getBaseTrace (qsAfterPermForwardHit normal.state sIn sOut).trace)) := by
  have hmem : (sIn, sOut) ∈ TraceTableOps.entries normal.state.trΔ.p :=
    TraceTableOps.mem_entries_of_inlu_eq_some hlookup
  constructor
  · exact TraceNabla.MirrorsQueryLog_append_perm_existing normal.mirror sIn sOut hmem
  · rw [qsAfterPermForwardHit_getBaseTrace normal sIn sOut hlookup]
    exact normal.baseMirror

/-- The raw state after an inverse permutation-table hit. -/
def qsAfterPermInverseHit
    (qs : QState)
    (sOut sIn : CanonicalSpongeState U) :
    QState :=
  { qs with
    trace := qs.trace ++ [⟨dsPermInvQuery sOut, sIn⟩]
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_any qs.h_inv ⟨dsPermInvQuery sOut, sIn⟩ }

/-- An inverse lookup hit is likewise redundant in the base trace. -/
lemma qsAfterPermInverseHit_getBaseTrace
    (normal : RateOnlyNormal)
    (sOut sIn : CanonicalSpongeState U)
    (hlookup : TraceTableOps.outlu normal.state.trΔ.p sOut = some sIn) :
    getBaseTrace (qsAfterPermInverseHit normal.state sOut sIn).trace =
      getBaseTrace normal.state.trace := by
  apply getBaseTrace_append_singleton_of_redundant
  rcases (normal.baseMirror.2 sIn sOut).mpr
      (TraceTableOps.mem_entries_of_outlu_eq_some hlookup) with hforward | hinverse
  · exact Or.inr hforward
  · exact Or.inl hinverse

/-- An inverse permutation-table hit preserves both stopped-monitor mirrors. -/
lemma qsAfterPermInverseHit_mirrors
    (normal : RateOnlyNormal)
    (sOut sIn : CanonicalSpongeState U)
    (hlookup : TraceTableOps.outlu normal.state.trΔ.p sOut = some sIn) :
    ((qsAfterPermInverseHit normal.state sOut sIn).trΔ
      |>.MirrorsQueryLog (qsAfterPermInverseHit normal.state sOut sIn).trace) ∧
    ((qsAfterPermInverseHit normal.state sOut sIn).trΔ
      |>.MirrorsQueryLog
        (getBaseTrace (qsAfterPermInverseHit normal.state sOut sIn).trace)) := by
  have hmem : (sIn, sOut) ∈ TraceTableOps.entries normal.state.trΔ.p :=
    TraceTableOps.mem_entries_of_outlu_eq_some hlookup
  constructor
  · exact TraceNabla.MirrorsQueryLog_append_perm_inv_existing normal.mirror sIn sOut hmem
  · rw [qsAfterPermInverseHit_getBaseTrace normal sOut sIn hlookup]
    exact normal.baseMirror

/-- The raw state after one freshly sampled permutation mapping. -/
def qsAfterPermForwardFresh
    (qs : QState)
    (sIn sOut : CanonicalSpongeState U) :
    QState :=
  { qs with
    trace := qs.trace ++ [⟨dsPermQuery sIn, sOut⟩]
    trΔ := { qs.trΔ with p := TraceTableOps.insert qs.trΔ.p sIn sOut }
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm qs.h_inv sIn sOut }

/-- A certified fresh forward mapping becomes exactly one new base-trace occurrence. -/
lemma qsAfterPermForwardFresh_getBaseTrace
    (normal : RateOnlyNormal)
    (sIn sOut : CanonicalSpongeState U)
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U))) :
    getBaseTrace (qsAfterPermForwardFresh normal.state sIn sOut).trace =
      getBaseTrace normal.state.trace ++ [⟨dsPermQuery sIn, sOut⟩] := by
  exact getBaseTrace_append_singleton_of_not_redundant _ _ hnr

/-- In the concrete fresh-forward D2S transition, a functional conflict is impossible.
The only possible new bad event is therefore the separately charged capacity collision. -/
lemma qsAfterPermForwardFresh_not_E_func
    (normal : RateOnlyNormal)
    (hexact : D2SRateOnlyTableExact normal)
    (sIn sOut : CanonicalSpongeState U)
    (hmiss : TraceTableOps.inlu normal.state.trΔ.p sIn = none) :
    ¬ BadEventDS.E_func (qsAfterPermForwardFresh normal.state sIn sOut).trace := by
  apply not_E_func_of_append_forward_miss normal hexact
    (qsAfterPermForwardFresh normal.state sIn sOut).trace sIn sOut
  · exact qsAfterPermForwardFresh_getBaseTrace normal sIn sOut
      (permForwardEntry_not_redundant_of_inlu_eq_none normal hexact sIn sOut hmiss)
  · exact hmiss

/-- A certified fresh forward mapping preserves both table mirrors. -/
lemma qsAfterPermForwardFresh_mirrors
    (normal : RateOnlyNormal)
    (sIn sOut : CanonicalSpongeState U)
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U))) :
    ((qsAfterPermForwardFresh normal.state sIn sOut).trΔ
      |>.MirrorsQueryLog (qsAfterPermForwardFresh normal.state sIn sOut).trace) ∧
    ((qsAfterPermForwardFresh normal.state sIn sOut).trΔ
      |>.MirrorsQueryLog
        (getBaseTrace (qsAfterPermForwardFresh normal.state sIn sOut).trace)) := by
  constructor
  · exact TraceNabla.MirrorsQueryLog_append_perm_insert normal.mirror sIn sOut
  · rw [qsAfterPermForwardFresh_getBaseTrace normal sIn sOut hnr]
    exact TraceNabla.MirrorsQueryLog_append_perm_insert normal.baseMirror sIn sOut

/-- The raw state after a successful codec-image `BackTrack` squeeze has produced its first
output and left a nonempty residual verifier rate tail.  The tail is intentionally recorded only
as rate blocks; its next capacity is sampled when (and only when) that output is queried. -/
def qsAfterPermRateOnlyTailCreate
    (qs : QState)
    (sIn sOut : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U)) :
    QState :=
  { qs with
    trace := qs.trace ++ [⟨dsPermQuery sIn, sOut⟩]
    rateCacheP := qs.rateCacheP ++ [⟨sOut, tail⟩]
    trΔ := { qs.trΔ with p := TraceTableOps.insert qs.trΔ.p sIn sOut }
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm qs.h_inv sIn sOut }

/-- A certified fresh first squeeze output is retained as one base-trace occurrence. -/
lemma qsAfterPermRateOnlyTailCreate_getBaseTrace
    (normal : RateOnlyNormal)
    (sIn sOut : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U))) :
    getBaseTrace (qsAfterPermRateOnlyTailCreate normal.state sIn sOut tail).trace =
      getBaseTrace normal.state.trace ++ [⟨dsPermQuery sIn, sOut⟩] := by
  unfold qsAfterPermRateOnlyTailCreate
  dsimp
  exact getBaseTrace_append_singleton_of_not_redundant _ _ hnr

/-- Tail creation adds the same fresh forward mapping to the public and base-trace table views. -/
lemma qsAfterPermRateOnlyTailCreate_mirrors
    (normal : RateOnlyNormal)
    (sIn sOut : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U))
    (hnr : ¬ isRedundantEntryOfPrefix (getBaseTrace normal.state.trace)
      (⟨dsPermQuery sIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U))) :
    ((qsAfterPermRateOnlyTailCreate normal.state sIn sOut tail).trΔ
      |>.MirrorsQueryLog (qsAfterPermRateOnlyTailCreate normal.state sIn sOut tail).trace) ∧
    ((qsAfterPermRateOnlyTailCreate normal.state sIn sOut tail).trΔ
      |>.MirrorsQueryLog
        (getBaseTrace (qsAfterPermRateOnlyTailCreate normal.state sIn sOut tail).trace)) := by
  constructor
  · unfold qsAfterPermRateOnlyTailCreate
    dsimp
    exact TraceNabla.MirrorsQueryLog_append_perm_insert normal.mirror sIn sOut
  · rw [qsAfterPermRateOnlyTailCreate_getBaseTrace normal sIn sOut tail hnr]
    unfold qsAfterPermRateOnlyTailCreate
    dsimp
    exact TraceNabla.MirrorsQueryLog_append_perm_insert normal.baseMirror sIn sOut

end DuplexSpongeFS.ProverTransform
