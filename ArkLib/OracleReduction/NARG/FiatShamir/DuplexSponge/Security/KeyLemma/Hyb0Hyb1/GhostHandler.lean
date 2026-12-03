/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.BlockPool
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.LazyReal
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.Preliminaries
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.StdTraceUnfold
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.D2SRateOnlyMonitor

/-!
# The block-lazy ghost oracle wrapper

`ghostImpl` is the oracle wrapper of `Hyb₁` with the verifier-message rate blocks stored as
references into a `BlockPool` and drawn at delivery, so that on good runs every delivered block
is a fresh uniform draw. `ghostBad` is the monotone bad predicate of the coupling.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS

noncomputable section

/-- The public enumeration of a lawful **empty** table is duplicate-free (it is `[]`). -/
lemma entries_empty_nodup {T K V : Type} [DecidableEq K] [DecidableEq V]
    [LawfulTraceTable T K V] :
    (TraceTableOps.entries (TraceTableOps.empty : T)).Nodup := by
  have hempty : TraceTableOps.entries (TraceTableOps.empty : T) = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun pair => TraceTableOps.not_mem_entries_empty pair
  simp only [hempty, List.nodup_nil]

/-! ## 1. Reference-carrying pending tails

A `GhostTail` names the pending rate blocks of a key by index instead of storing their values. -/

section Tails

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U]
  [codec : Codec pSpec U] {δ : ℕ}

variable (StmtIn pSpec U δ) in
/-- The reference form of `ProverTransform.RateOnlyTail`: the `gᵢ`-key of the pending rate
blocks, the index `nextIdx` of the next block to deliver, and the number `remaining` of blocks
after it (so a tail is never empty). -/
structure GhostTail where
  /-- The `gᵢ`-query key whose blocks this tail delivers. -/
  key : GKey StmtIn pSpec U δ
  /-- Index of the next block of `key` to deliver. -/
  nextIdx : ℕ
  /-- Number of blocks of `key` still pending *after* `nextIdx`. -/
  remaining : ℕ

/-- Advance past the block just delivered, `none` exactly when nothing follows — the reference
image of `RateOnlyTail.advance?`. -/
def GhostTail.advance? (t : GhostTail StmtIn pSpec U δ) :
    Option (GhostTail StmtIn pSpec U δ) :=
  match t.remaining with
  | 0 => none
  | m + 1 => some ⟨t.key, t.nextIdx + 1, m⟩

/-- Build the pending tail for the `count` blocks of `κ` starting at index `start` — the
reference image of `RateOnlyTail.ofBlocks?`, with the same "no empty tail" convention. -/
def ghostTailOfCount?
    (κ : GKey StmtIn pSpec U δ) (start count : ℕ) :
    Option (GhostTail StmtIn pSpec U δ) :=
  match count with
  | 0 => none
  | m + 1 => some ⟨κ, start, m⟩

/-- Advancing a reference tail preserves its key, moves its index once and consumes one block. -/
lemma GhostTail.advance?_spec
    {t t' : GhostTail StmtIn pSpec U δ}
    (h : t.advance? = some t') :
    t'.key = t.key ∧ t'.nextIdx = t.nextIdx + 1 ∧ t'.remaining + 1 = t.remaining := by
  cases hm : t.remaining with
  | zero => simp [GhostTail.advance?, hm] at h
  | succ m =>
    have ht : t' = ⟨t.key, t.nextIdx + 1, m⟩ := by
      simpa only [GhostTail.advance?, hm, Option.some.injEq] using h.symm
    rw [ht]
    exact ⟨rfl, rfl, rfl⟩

/-- A nonempty counted tail records its key, initial index and exact number of pending blocks. -/
lemma ghostTailOfCount?_spec
    {κ : GKey StmtIn pSpec U δ} {start count : ℕ}
    {t : GhostTail StmtIn pSpec U δ}
    (h : ghostTailOfCount? κ start count = some t) :
    t.key = κ ∧ t.nextIdx = start ∧ t.remaining + 1 = count := by
  cases count with
  | zero => simp [ghostTailOfCount?] at h
  | succ m =>
    cases Option.some.inj h
    exact ⟨rfl, rfl, rfl⟩

variable [SpongeSize U]

/-- A pending tail keyed by the full input state of its next forward query — the reference
image of `ProverTransform.RateOnlyCacheEntry`. -/
structure GhostCacheEntry where
  /-- The already-materialized input state that will consume this tail. -/
  stateIn : CanonicalSpongeState U
  /-- The pending blocks, by reference. -/
  tail : GhostTail StmtIn pSpec U δ

/-- A pop retains every residual entry and may prepend only the advanced tail. -/
lemma forall_pending_advance
    (P : GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) → Prop)
    (tail : GhostTail StmtIn pSpec U δ)
    (rest : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (sOut : CanonicalSpongeState U) (hold : ∀ e ∈ rest, P e)
    (hnew : ∀ successor, tail.advance? = some successor → P ⟨sOut, successor⟩) :
    ∀ e ∈ (match tail.advance? with
      | none => rest
      | some successor => ⟨sOut, successor⟩ :: rest), P e := by
  cases h : tail.advance? with
  | none => exact hold
  | some successor => exact List.forall_mem_cons.mpr ⟨hnew successor h, hold⟩

/-- A synthesis retains every old entry and may append only its counted tail. -/
lemma forall_pending_counted
    (P : GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) → Prop)
    (κ : GKey StmtIn pSpec U δ) (start count : ℕ)
    (rest : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (sOut : CanonicalSpongeState U) (hold : ∀ e ∈ rest, P e)
    (hnew : ∀ tail, ghostTailOfCount? κ start count = some tail → P ⟨sOut, tail⟩) :
    ∀ e ∈ (match ghostTailOfCount? κ start count with
      | none => rest
      | some tail => rest ++ [GhostCacheEntry.mk sOut tail]), P e := by
  cases h : ghostTailOfCount? κ start count with
  | none => exact hold
  | some tail => simpa only [List.forall_mem_append, List.forall_mem_singleton]
      using And.intro hold (hnew tail h)

section Lookup

variable [DecidableEq U]

/-- Remove the first pending tail keyed by `stateIn` — the reference image of
`ProverTransform.popRateOnlyTailByInput`. -/
def popGhostTailByInput :
    List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) →
      CanonicalSpongeState U →
      Option (GhostTail StmtIn pSpec U δ ×
        List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
  | [], _ => none
  | entry :: rest, stateIn =>
      if entry.stateIn = stateIn then
        some (entry.tail, rest)
      else
        match popGhostTailByInput rest stateIn with
        | none => none
        | some (tail, rest') => some (tail, entry :: rest')

/-- **A pop removes exactly one entry:** a successful pop deletes its consumed entry in place,
preserving the order of the rest. -/
lemma popGhostTailByInput_decomposition
    (cache : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (stateIn : CanonicalSpongeState U)
    (tail : GhostTail StmtIn pSpec U δ)
    (rest : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (hpop : popGhostTailByInput cache stateIn = some (tail, rest)) :
    ∃ pre suf, cache = pre ++ ⟨stateIn, tail⟩ :: suf ∧ rest = pre ++ suf := by
  induction cache generalizing tail rest with
  | nil => simp [popGhostTailByInput] at hpop
  | cons entry cache ih =>
      by_cases hEq : entry.stateIn = stateIn
      · simp only [popGhostTailByInput, ite_eq_left hEq, Option.some.injEq, Prod.mk.injEq] at hpop
        have hentry : entry = ⟨stateIn, tail⟩ := by rw [← hEq, ← hpop.1]
        exact ⟨[], cache, by rw [List.nil_append, hentry], by rw [hpop.2]; simp⟩
      · simp only [popGhostTailByInput, ite_eq_right hEq] at hpop
        rcases htail : popGhostTailByInput cache stateIn with _ | ⟨tail', rest'⟩
        · rw [htail] at hpop; simp at hpop
        · rw [htail] at hpop
          simp only [Option.some.injEq, Prod.mk.injEq] at hpop
          obtain ⟨htl, hrst⟩ := hpop
          subst htl
          subst hrst
          obtain ⟨pre, suf, hcache, hrest⟩ := ih tail' rest' htail
          exact ⟨entry :: pre, suf, by rw [hcache]; simp, by rw [hrest]; simp⟩

lemma popGhostTailByInput_eq_none_iff
    (cache : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (stateIn : CanonicalSpongeState U) :
    popGhostTailByInput cache stateIn = none ↔ ∀ e ∈ cache, e.stateIn ≠ stateIn := by
  induction cache with
  | nil => simp [popGhostTailByInput]
  | cons head cache ih =>
    by_cases hEq : head.stateIn = stateIn
    · simp [popGhostTailByInput, hEq]
    · simp only [popGhostTailByInput, hEq, ite_false, List.mem_cons, forall_eq_or_imp]
      cases hPop : popGhostTailByInput cache stateIn <;> simp_all

/-- Every popped entry really occurred in the cache — the reference image of
`ProverTransform.popRateOnlyTailByInput_some_mem`. -/
lemma popGhostTailByInput_some_mem
    (cache : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (stateIn : CanonicalSpongeState U)
    (tail : GhostTail StmtIn pSpec U δ)
    (rest : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (hpop : popGhostTailByInput cache stateIn = some (tail, rest)) :
    ∃ e ∈ cache, e.stateIn = stateIn ∧ e.tail = tail := by
  obtain ⟨pre, suf, hcache, -⟩ := popGhostTailByInput_decomposition cache stateIn tail rest hpop
  exact ⟨⟨stateIn, tail⟩, by simp [hcache], rfl, rfl⟩

/-- Popping only ever removes entries — the reference image of
`ProverTransform.popRateOnlyTailByInput_rest_subset`. -/
lemma popGhostTailByInput_rest_subset
    (cache : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (stateIn : CanonicalSpongeState U)
    (tail : GhostTail StmtIn pSpec U δ)
    (rest : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (hpop : popGhostTailByInput cache stateIn = some (tail, rest)) :
    ∀ e ∈ rest, e ∈ cache := by
  obtain ⟨pre, suf, rfl, rfl⟩ := popGhostTailByInput_decomposition cache stateIn tail rest hpop
  exact ((List.sublist_cons_self ⟨stateIn, tail⟩ suf).append_left pre).subset

end Lookup

/-- Materialize a popped reference tail with the block just drawn and a fresh capacity, rekeying
the residual tail at the new output state — the reference image of
`ProverTransform.materializePoppedRateOnlyTail`. -/
def materializePoppedGhostTail
    (_stateIn : CanonicalSpongeState U)
    (tail : GhostTail StmtIn pSpec U δ)
    (cacheTail : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (block : Vector U (SpongeSize.R U)) (capacity : Vector U (SpongeSize.C U)) :
    CanonicalSpongeState U ×
      List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) :=
  let sOut := d2sSynthesisState (U := U) block capacity
  ((sOut : CanonicalSpongeState U),
    match tail.advance? with
    | none => cacheTail
    | some successor => ⟨sOut, successor⟩ :: cacheTail)

@[simp] lemma materializePoppedGhostTail_fst
    (stateIn : CanonicalSpongeState U)
    (tail : GhostTail StmtIn pSpec U δ)
    (cacheTail : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (block : Vector U (SpongeSize.R U)) (capacity : Vector U (SpongeSize.C U)) :
    (materializePoppedGhostTail stateIn tail cacheTail block capacity).1
      = d2sSynthesisState (U := U) block capacity := rfl

end Tails

/-! ## 2. The ghost carrier

A ghost state is a `D2SQuery` state with pending tails by reference (or `none` once aborted),
together with a block pool, an emission log and a phase tag. -/

section Carrier

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [DecidableEq StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

variable (StmtIn pSpec U δ T_H T_P) in
/-- The ghost's `D2SQuery` state: `ProverTransform.D2SQueryState` with
`rateCacheP : List RateOnlyCacheEntry` replaced by `pendingP : List GhostCacheEntry`. -/
structure GhostDS where
  /-- CO25 `tr` — the duplex-sponge query log the oracle wrapper has produced. -/
  trace : QueryLog (duplexSpongeOracle StmtIn U) := []
  /-- Pending verifier-squeeze continuations, **by reference** (cf. `rateCacheP`). -/
  pendingP : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) := []
  /-- CO25 `tr_∇` — the deduplicated lookup index used by `BackTrack`. -/
  trΔ : TraceNabla T_H T_P StmtIn U := ⟨TraceTableOps.empty, TraceTableOps.empty⟩
  /-- `tr_∇ ⊆ tr`, as in `D2SQueryState.h_inv`. -/
  h_inv : trΔ.IsSubsetOfQueryLog trace

instance : Inhabited (GhostDS StmtIn pSpec U δ T_H T_P) :=
  ⟨{ h_inv := TraceNabla.IsSubsetOfQueryLog_empty_nil }⟩

@[simp] lemma GhostDS.default_trace :
    (default : GhostDS StmtIn pSpec U δ T_H T_P).trace = [] := rfl

@[simp] lemma GhostDS.default_pendingP :
    (default : GhostDS StmtIn pSpec U δ T_H T_P).pendingP = [] := rfl

@[simp] lemma GhostDS.default_trΔ :
    (default : GhostDS StmtIn pSpec U δ T_H T_P).trΔ
      = (⟨TraceTableOps.empty, TraceTableOps.empty⟩ : TraceNabla T_H T_P StmtIn U) := rfl

/-- One entry of the ghost's `gSpec`-side log: an ambient `oSpec` query with its answer, or only
the key of a `gᵢ` query, whose answer `ghostLogRebuild` reads back from the completed pool. -/
abbrev GhostLogEntry :=
  Sigma oSpec ⊕ GKey StmtIn pSpec U δ

/-- The ghost's tagged emission log (cf. `Hyb₁`'s
`filterD2SVerifierMessagePlusUnitQueryLog`-filtered `TaggedQueryLog (oSpec + gSpec …)`). -/
abbrev GhostLog :=
  List (SourceTag × GhostLogEntry (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
    (U := U) (δ := δ))

variable (oSpec StmtIn pSpec U δ T_H T_P) in
/-- **The ghost state of the Claim 5.21 coupling**: the `D2SQuery` state (`none` once aborted),
the block pool realizing `g`, the emission log, and the current phase tag. -/
structure GhostState where
  /-- The `D2SQuery` state, or `none` for a halted oracle wrapper. -/
  ds : Option (GhostDS StmtIn pSpec U δ T_H T_P) := some default
  /-- The block-lazy realization of `g`. -/
  pool : BlockPool StmtIn pSpec U δ := BlockPool.empty
  /-- Ambient answers and `gᵢ`-keys, in emission order. -/
  log : GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) := []
  /-- The phase further emissions are tagged with. -/
  phase : SourceTag := SourceTag.prover

/-- The state the coupling starts from: a fresh oracle wrapper, an undrawn pool, an empty log, the
prover phase. -/
def ghostInit : GhostState oSpec StmtIn pSpec U δ T_H T_P := {}

namespace GhostState

variable (s : GhostState oSpec StmtIn pSpec U δ T_H T_P)

/-- Install a new `D2SQuery` state. -/
def setDS (st : GhostDS StmtIn pSpec U δ T_H T_P) :
    GhostState oSpec StmtIn pSpec U δ T_H T_P :=
  { s with ds := some st }

/-- Halt the oracle wrapper; the halt is sticky (`ghostImpl_dsSlot_abort`). -/
def abort : GhostState oSpec StmtIn pSpec U δ T_H T_P :=
  { s with ds := none }

/-- Log one ambient `oSpec` occurrence under the current phase tag. -/
def logAmbient (e : Sigma oSpec) :
    GhostState oSpec StmtIn pSpec U δ T_H T_P :=
  { s with log := s.log ++ [(s.phase, .inl e)] }

/-- Log one `gᵢ`-query key under the current phase tag ([CO25, §5.4 Item 4(e)i]). -/
def logKey (κ : GKey StmtIn pSpec U δ) :
    GhostState oSpec StmtIn pSpec U δ T_H T_P :=
  { s with log := s.log ++ [(s.phase, .inr κ)] }

/-- The keys the ghost has emitted, in order. -/
def loggedKeys : List (GKey StmtIn pSpec U δ) :=
  s.log.filterMap fun e => match e.2 with | .inl _ => none | .inr κ => some κ

end GhostState

/-- **Reading `Hyb₁`'s tagged log back out of the ghost.**  Each logged key `κ` becomes the
`gᵢ`-query with answer `blocksToVerifierMessage κ.1 (pool κ)`; ambient entries pass through
unchanged. -/
def ghostLogRebuild
    (pool : BlockPool StmtIn pSpec U δ)
    (log : GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) :
    TaggedQueryLog (oSpec + gSpec (U := U) StmtIn pSpec δ) :=
  log.map fun e =>
    (e.1, match e.2 with
      | .inl a => (⟨.inl a.1, a.2⟩ : Sigma (oSpec + gSpec (U := U) StmtIn pSpec δ))
      | .inr κ => ⟨.inr κ, BlockPool.blocksToVerifierMessage (U := U) κ.1 (pool κ)⟩)

end Carrier

/-! ## 3. The ghost handler

Each face follows `ProverTransform.d2sQueryStep`, except that a `gᵢ` answer is recorded by key
and its rate blocks are drawn from the `BlockPool` only when delivered. -/

section Handler

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [DecidableEq StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

/-- The alphabet sampler `(SampleableType.ofFintype _)`, as in `BlockPool`. -/
local instance instSampleableUGhost : SampleableType U := (SampleableType.ofFintype _)

local notation "GhostDSₗ" => GhostDS StmtIn pSpec U δ T_H T_P

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

/-- **[CO25, §5.4]** Item 2(b)/4(e)iiiC — one fresh uniform capacity block. -/
def freshCapacity : ProbComp (Vector U (SpongeSize.C U)) := $ᵗ (Vector U (SpongeSize.C U))

/-- **[CO25, §5.4]** Items 3(b)/4(c)iii/4(d)ii — one fresh uniform permutation state. -/
def freshState : ProbComp (CanonicalSpongeState U) := $ᵗ (Vector U (SpongeSize.N U))

/-- The answer a halted ghost returns (a halted ghost is bad, so the value is irrelevant). -/
def dsDefaultAnswer (q : (duplexSpongeOracle StmtIn U).Domain) :
    (duplexSpongeOracle StmtIn U).Range q :=
  match q with
  | dsHashQuery _ => Vector.replicate (SpongeSize.C U) (0 : U)
  | dsPermQuery _ => (Vector.replicate (SpongeSize.N U) (0 : U) : CanonicalSpongeState U)
  | dsPermInvQuery _ => (Vector.replicate (SpongeSize.N U) (0 : U) : CanonicalSpongeState U)

/-- **[CO25, §5.4]** Item 2 — the hash face, as in `d2sHandleHashQuery`. -/
def ghostHash (stmt : StmtIn) (st : GhostDSₗ) (s : GhostStateₗ) :
    ProbComp (Vector U (SpongeSize.C U) × GhostStateₗ) :=
  match TraceTableOps.inlu st.trΔ.h stmt with
  | some capSeg =>
      pure (capSeg, s.setDS
        { st with
          trace := st.trace ++ [⟨dsHashQuery stmt, capSeg⟩]
          h_inv := TraceNabla.IsSubsetOfQueryLog_append_any st.h_inv ⟨dsHashQuery stmt, capSeg⟩ })
  | none => do
      let sampled ← freshCapacity (U := U)
      pure (sampled, s.setDS
        { st with
          trace := st.trace ++ [⟨dsHashQuery stmt, sampled⟩]
          trΔ := { st.trΔ with h := TraceTableOps.insert st.trΔ.h stmt sampled }
          h_inv := TraceNabla.IsSubsetOfQueryLog_append_hash st.h_inv stmt sampled })

/-- **[CO25, §5.4]** Item 3 — the `p⁻¹` face, as in `d2sHandleInversePermQuery`; the miss branch
stores the sampled pair in forward orientation. -/
def ghostPermInv (stateOut : CanonicalSpongeState U) (st : GhostDSₗ) (s : GhostStateₗ) :
    ProbComp (CanonicalSpongeState U × GhostStateₗ) :=
  match TraceTableOps.outlu st.trΔ.p stateOut with
  | some recovered =>
      pure (recovered, s.setDS
        { st with
          trace := st.trace ++ [⟨dsPermInvQuery stateOut, recovered⟩]
          h_inv := TraceNabla.IsSubsetOfQueryLog_append_any st.h_inv
            ⟨dsPermInvQuery stateOut, recovered⟩ })
  | none => do
      let sampled ← freshState (U := U)
      pure (sampled, s.setDS
        { st with
          trace := st.trace ++ [⟨dsPermInvQuery stateOut, sampled⟩]
          trΔ := { st.trΔ with p := TraceTableOps.insert st.trΔ.p sampled stateOut }
          h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm_inv st.h_inv sampled stateOut })

/-- **The cache-pop face** — the pending-tail branch of `d2sHandleBacktrackNoResult`, with the
rate block drawn from the pool at delivery (`BlockPool.draw κ j`) and a fresh capacity. -/
def ghostPop (sIn : CanonicalSpongeState U)
    (tail : GhostTail StmtIn pSpec U δ)
    (cacheTail : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (st : GhostDSₗ) (s : GhostStateₗ) :
    ProbComp (CanonicalSpongeState U × GhostStateₗ) := do
  let bp ← (BlockPool.draw tail.key tail.nextIdx).run s.pool
  let capacity ← freshCapacity (U := U)
  let realized := materializePoppedGhostTail sIn tail cacheTail bp.1 capacity
  pure (realized.1,
    { s with
      pool := bp.2
      ds := some
        { st with
          trace := st.trace ++ [⟨dsPermQuery sIn, realized.1⟩]
          pendingP := realized.2
          trΔ := { st.trΔ with p := TraceTableOps.insert st.trΔ.p sIn realized.1 }
          h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm st.h_inv sIn realized.1 } })

/-- **[CO25, §5.4]** Item 4(c), as in `d2sHandleBacktrackNoResult`: pending tail first, then
`tr_∇.p.inlu`, then a fresh state. -/
def ghostNoResult (sIn : CanonicalSpongeState U) (st : GhostDSₗ) (s : GhostStateₗ) :
    ProbComp (CanonicalSpongeState U × GhostStateₗ) :=
  match popGhostTailByInput st.pendingP sIn with
  | some (tail, cacheTail) => ghostPop sIn tail cacheTail st s
  | none =>
      match TraceTableOps.inlu st.trΔ.p sIn with
      | some recovered =>
          pure (recovered, s.setDS
            { st with
              trace := st.trace ++ [⟨dsPermQuery sIn, recovered⟩]
              h_inv := TraceNabla.IsSubsetOfQueryLog_append_any st.h_inv
                ⟨dsPermQuery sIn, recovered⟩ })
      | none => do
          let sampledOut ← freshState (U := U)
          pure (sampledOut, s.setDS
            { st with
              trace := st.trace ++ [⟨dsPermQuery sIn, sampledOut⟩]
              trΔ := { st.trΔ with p := TraceTableOps.insert st.trΔ.p sIn sampledOut }
              h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm st.h_inv sIn sampledOut })

/-- **The synthesis face** — [CO25, §5.4 Item 4(e)iii]: block `0` of `κ` is drawn and becomes the
rate segment of the synthesized `s_out`, and blocks `1 … L_V(i)−1` become a pending tail keyed at
`s_out`; `L_V(i) = 0` aborts, as `d2sHandleBacktrackAfterG` does. -/
def ghostSynthesis (sIn : CanonicalSpongeState U)
    (κ : GKey StmtIn pSpec U δ)
    (st : GhostDSₗ) (s : GhostStateₗ) :
    ProbComp (CanonicalSpongeState U × GhostStateₗ) :=
  if blockCount (U := U) (δ := δ) κ = 0 then
    pure (dsDefaultAnswer (StmtIn := StmtIn) (U := U) (dsPermQuery sIn), s.abort)
  else do
    let bp ← (BlockPool.draw κ 0).run s.pool
    let capacity ← freshCapacity (U := U)
    let sOut : CanonicalSpongeState U := d2sSynthesisState (U := U) bp.1 capacity
    pure (sOut,
      { s with
        pool := bp.2
        ds := some
          { st with
            trace := st.trace ++ [⟨dsPermQuery sIn, sOut⟩]
            pendingP :=
              match ghostTailOfCount? κ 1 (blockCount (U := U) (δ := δ) κ - 1) with
              | none => st.pendingP
              | some tail => st.pendingP ++ [⟨sOut, tail⟩]
            trΔ := { st.trΔ with p := TraceTableOps.insert st.trΔ.p sIn sOut }
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm st.h_inv sIn sOut } })

/-- **[CO25, §5.4]** Items 4(d)/4(e), as in `d2sHandleBacktrackSome`: in the codec image the key
is logged before the `tr_∇.p.inlu` lookup, and a block is drawn only on a miss
(`ghostSynthesis`). -/
def ghostBacktrackSome (sIn : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (st : GhostDSₗ) (s : GhostStateₗ) :
    ProbComp (CanonicalSpongeState U × GhostStateₗ) :=
  if d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out then
    let s' := s.logKey (DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey
      (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out)
    match TraceTableOps.inlu st.trΔ.p sIn with
    | some recovered =>
        pure (recovered, s'.setDS
          { st with
            trace := st.trace ++ [⟨dsPermQuery sIn, recovered⟩]
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_any st.h_inv
              ⟨dsPermQuery sIn, recovered⟩ })
    | none =>
        ghostSynthesis sIn (DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey
          (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out) st s'
  else
    match TraceTableOps.inlu st.trΔ.p sIn with
    | some recovered =>
        pure (recovered, s.setDS
          { st with
            trace := st.trace ++ [⟨dsPermQuery sIn, recovered⟩]
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_any st.h_inv
              ⟨dsPermQuery sIn, recovered⟩ })
    | none => do
        let sampledOut ← freshState (U := U)
        pure (sampledOut, s.setDS
          { st with
            trace := st.trace ++ [⟨dsPermQuery sIn, sampledOut⟩]
            trΔ := { st.trΔ with p := TraceTableOps.insert st.trΔ.p sIn sampledOut }
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm st.h_inv sIn sampledOut })

/-- **[CO25, §5.4]** Item 4, as in `d2sHandleForwardPermQuery`: a pending tail is consumed first;
otherwise `backTrackFwd` decides, and its `.err` branch (Item 4(b)) aborts. -/
def ghostForward (sIn : CanonicalSpongeState U) (st : GhostDSₗ) (s : GhostStateₗ) :
    ProbComp (CanonicalSpongeState U × GhostStateₗ) :=
  match popGhostTailByInput st.pendingP sIn with
  | some _ => ghostNoResult sIn st s
  | none =>
      match backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          st.trace st.trΔ st.h_inv sIn (st.trace.length + 1) with
      | .err => pure (dsDefaultAnswer (StmtIn := StmtIn) (U := U) (dsPermQuery sIn), s.abort)
      | .noResult => ghostNoResult sIn st s
      | .some backtrackOut => ghostBacktrackSome sIn backtrackOut st s

/-- **[CO25, §5.4]** The ghost's one-step DS dispatcher, mirroring
`ProverTransform.d2sQueryStep`'s three-way match. -/
def ghostDSStep (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : GhostDSₗ) (s : GhostStateₗ) :
    ProbComp ((duplexSpongeOracle StmtIn U).Range q × GhostStateₗ) :=
  match q with
  | dsHashQuery stmt => ghostHash stmt st s
  | dsPermQuery sIn => ghostForward sIn st s
  | dsPermInvQuery stateOut => ghostPermInv stateOut st s

/-- The duplex-sponge slot: `ghostDSStep` at a live oracle wrapper; a halted one answers
`dsDefaultAnswer` and stays unchanged. -/
def ghostDSSlot (q : (duplexSpongeOracle StmtIn U).Domain) (s : GhostStateₗ) :
    ProbComp ((duplexSpongeOracle StmtIn U).Range q × GhostStateₗ) :=
  match s.ds with
  | none => pure (dsDefaultAnswer (StmtIn := StmtIn) (U := U) q, s)
  | some st => ghostDSStep q st s

/-- **The ghost oracle wrapper of the Claim 5.21 coupling**: ambient `oSpec` queries go to
`oSpecImpl` and are logged while the ghost is live; duplex-sponge queries run `ghostDSSlot`. -/
def ghostImpl (oSpecImpl : QueryImpl oSpec ProbComp) :
    QueryImpl (oSpec + duplexSpongeOracle StmtIn U) (StateT GhostStateₗ ProbComp) := ⟨fun
  | .inl qa => StateT.mk fun s => do
      let r ← oSpecImpl qa
      pure (r, if s.ds.isSome then s.logAmbient ⟨qa, r⟩ else s)
  | .inr qd => StateT.mk fun s => ghostDSSlot (T_H := T_H) (T_P := T_P) qd s⟩

end Handler

/-! ## 4. Face normal forms

One equation per face of `ghostImpl`, matching the `ProverTransform.d2sQueryStep_*_rateOnly`
normal forms. -/

section FaceNormalForms

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [DecidableEq StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local notation "ghostImplₗ" => ghostImpl (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

variable (oSpecImpl : QueryImpl oSpec ProbComp)
  (st : GhostDS StmtIn pSpec U δ T_H T_P)
  (s : GhostState oSpec StmtIn pSpec U δ T_H T_P)

/-! ### Handler-level equations -/

/-- **Ambient face.**  One `oSpecImpl` sample, logged only at a live ghost (as `Hyb₁` logs
nothing after a `D2SQuery` abort); the `D2SQuery` state is untouched. -/
@[simp] lemma ghostImpl_ambient (q : ι) :
    (ghostImplₗ oSpecImpl (.inl q)).run s
      = (do let r ← oSpecImpl q; pure (r, if s.ds.isSome then s.logAmbient ⟨q, r⟩ else s)) :=
  rfl

/-- Ambient face at a live ghost: the entry is logged. -/
lemma ghostImpl_ambient_live (q : ι) (hds : s.ds = some st) :
    (ghostImplₗ oSpecImpl (.inl q)).run s
      = (do let r ← oSpecImpl q; pure (r, s.logAmbient ⟨q, r⟩)) := by
  rw [ghostImpl_ambient, hds]; rfl

/-- **Sticky abort.**  A halted ghost answers by a `default` and stays halted. -/
lemma ghostImpl_dsSlot_abort (q : (duplexSpongeOracle StmtIn U).Domain)
    (hds : s.ds = none) :
    (ghostImplₗ oSpecImpl (.inr q)).run s
      = pure (dsDefaultAnswer (StmtIn := StmtIn) (U := U) q, s) := by
  change ghostDSSlot (T_H := T_H) (T_P := T_P) q s = _
  rw [ghostDSSlot, hds]

/-- The DS slot at a live oracle wrapper is `ghostDSStep`. -/
lemma ghostImpl_dsSlot (q : (duplexSpongeOracle StmtIn U).Domain)
    (hds : s.ds = some st) :
    (ghostImplₗ oSpecImpl (.inr q)).run s
      = ghostDSStep q st s := by
  change ghostDSSlot (T_H := T_H) (T_P := T_P) q s = _
  rw [ghostDSSlot, hds]

/-- **Hash hit** — cf. `d2sQueryStep_hash_hit_rateOnly`. -/
lemma ghostImpl_hash_hit (x : StmtIn) (cap : Vector U (SpongeSize.C U))
    (hds : s.ds = some st) (h : TraceTableOps.inlu st.trΔ.h x = some cap) :
    (ghostImplₗ oSpecImpl
        (.inr (dsHashQuery x))).run s
      = pure (cap, s.setDS
          { st with
            trace := st.trace ++ [⟨dsHashQuery x, cap⟩]
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_any st.h_inv ⟨dsHashQuery x, cap⟩ }) := by
  rw [ghostImpl_dsSlot oSpecImpl st s _ hds]
  change ghostHash x st s = _
  rw [ghostHash, h]

/-- **Hash miss** — cf. `d2sQueryStep_hash_miss_rateOnly`. -/
lemma ghostImpl_hash_miss (x : StmtIn)
    (hds : s.ds = some st) (h : TraceTableOps.inlu st.trΔ.h x = none) :
    (ghostImplₗ oSpecImpl
        (.inr (dsHashQuery x))).run s
      = (do
          let sampled ← freshCapacity (U := U)
          pure (sampled, s.setDS
            { st with
              trace := st.trace ++ [⟨dsHashQuery x, sampled⟩]
              trΔ := { st.trΔ with h := TraceTableOps.insert st.trΔ.h x sampled }
              h_inv := TraceNabla.IsSubsetOfQueryLog_append_hash st.h_inv x sampled })) := by
  rw [ghostImpl_dsSlot oSpecImpl st s _ hds]
  change ghostHash x st s = _
  rw [ghostHash, h]

/-- **`p⁻¹` hit** — cf. `d2sQueryStep_permInv_hit_rateOnly`. -/
lemma ghostImpl_permInv_hit (sOut sIn : CanonicalSpongeState U)
    (hds : s.ds = some st) (h : TraceTableOps.outlu st.trΔ.p sOut = some sIn) :
    (ghostImplₗ oSpecImpl
        (.inr (dsPermInvQuery sOut))).run s
      = pure (sIn, s.setDS
          { st with
            trace := st.trace ++ [⟨dsPermInvQuery sOut, sIn⟩]
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_any st.h_inv
              ⟨dsPermInvQuery sOut, sIn⟩ }) := by
  rw [ghostImpl_dsSlot oSpecImpl st s _ hds]
  change ghostPermInv sOut st s = _
  rw [ghostPermInv, h]

/-- **`p⁻¹` miss** — cf. `d2sQueryStep_permInv_miss_rateOnly`.  The sampled state is stored as
the input of a forward pair. -/
lemma ghostImpl_permInv_miss (sOut : CanonicalSpongeState U)
    (hds : s.ds = some st) (h : TraceTableOps.outlu st.trΔ.p sOut = none) :
    (ghostImplₗ oSpecImpl
        (.inr (dsPermInvQuery sOut))).run s
      = (do
          let sampled ← freshState (U := U)
          pure (sampled, s.setDS
            { st with
              trace := st.trace ++ [⟨dsPermInvQuery sOut, sampled⟩]
              trΔ := { st.trΔ with p := TraceTableOps.insert st.trΔ.p sampled sOut }
              h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm_inv st.h_inv sampled sOut })) := by
  rw [ghostImpl_dsSlot oSpecImpl st s _ hds]
  change ghostPermInv sOut st s = _
  rw [ghostPermInv, h]

/-- **Pending-tail pop** — cf. `d2sQueryStep_rateOnlyCache`.  A pending tail is consumed before
`BackTrack` is inspected, and its rate block is drawn here. -/
lemma ghostImpl_perm_pop (sIn : CanonicalSpongeState U)
    (tail : GhostTail StmtIn pSpec U δ)
    (cacheTail : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (hds : s.ds = some st)
    (hpop : popGhostTailByInput st.pendingP sIn = some (tail, cacheTail)) :
    (ghostImplₗ oSpecImpl
        (.inr (dsPermQuery sIn))).run s
      = ghostPop sIn tail cacheTail st s := by
  rw [ghostImpl_dsSlot oSpecImpl st s _ hds]
  change ghostForward sIn st s = _
  rw [ghostForward, hpop]
  change ghostNoResult sIn st s = _
  rw [ghostNoResult, hpop]

/-- **`BackTrack = err`** — cf. `d2sQueryStep_perm_err_rateOnly`.  The [CO25, §5.4] Item 4(b)
abort, as the sticky `ds := none`. -/
lemma ghostImpl_perm_err (sIn : CanonicalSpongeState U)
    (hds : s.ds = some st)
    (hpop : popGhostTailByInput st.pendingP sIn = none)
    (hbt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      st.trace st.trΔ st.h_inv sIn (st.trace.length + 1) = .err) :
    (ghostImplₗ oSpecImpl
        (.inr (dsPermQuery sIn))).run s
      = pure (dsDefaultAnswer (StmtIn := StmtIn) (U := U) (dsPermQuery sIn), s.abort) := by
  rw [ghostImpl_dsSlot oSpecImpl st s _ hds]
  change ghostForward sIn st s = _
  rw [ghostForward, hpop, hbt]

/-- **`BackTrack = noResult`, forward-table hit** — cf.
`d2sQueryStep_perm_noResult_hit_rateOnly`. -/
lemma ghostImpl_perm_noResult_hit (sIn sOut : CanonicalSpongeState U)
    (hds : s.ds = some st)
    (hpop : popGhostTailByInput st.pendingP sIn = none)
    (hbt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      st.trace st.trΔ st.h_inv sIn (st.trace.length + 1) = .noResult)
    (hinlu : TraceTableOps.inlu st.trΔ.p sIn = some sOut) :
    (ghostImplₗ oSpecImpl
        (.inr (dsPermQuery sIn))).run s
      = pure (sOut, s.setDS
          { st with
            trace := st.trace ++ [⟨dsPermQuery sIn, sOut⟩]
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_any st.h_inv
              ⟨dsPermQuery sIn, sOut⟩ }) := by
  rw [ghostImpl_dsSlot oSpecImpl st s _ hds]
  change ghostForward sIn st s = _
  rw [ghostForward, hpop, hbt]
  change ghostNoResult sIn st s = _
  rw [ghostNoResult, hpop, hinlu]

/-- **`BackTrack = noResult`, fresh** — cf. `d2sQueryStep_perm_noResult_fresh_rateOnly`. -/
lemma ghostImpl_perm_noResult_fresh (sIn : CanonicalSpongeState U)
    (hds : s.ds = some st)
    (hpop : popGhostTailByInput st.pendingP sIn = none)
    (hbt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      st.trace st.trΔ st.h_inv sIn (st.trace.length + 1) = .noResult)
    (hinlu : TraceTableOps.inlu st.trΔ.p sIn = none) :
    (ghostImplₗ oSpecImpl
        (.inr (dsPermQuery sIn))).run s
      = (do
          let sampledOut ← freshState (U := U)
          pure (sampledOut, s.setDS
            { st with
              trace := st.trace ++ [⟨dsPermQuery sIn, sampledOut⟩]
              trΔ := { st.trΔ with p := TraceTableOps.insert st.trΔ.p sIn sampledOut }
              h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm st.h_inv sIn sampledOut })) := by
  rw [ghostImpl_dsSlot oSpecImpl st s _ hds]
  change ghostForward sIn st s = _
  rw [ghostForward, hpop, hbt]
  change ghostNoResult sIn st s = _
  rw [ghostNoResult, hpop, hinlu]

/-- **`BackTrack = some`, not in the codec image, forward-table hit** — cf.
`d2sQueryStep_perm_some_notImage_hit_rateOnly`.  No `gᵢ` query, so no key is logged. -/
lemma ghostImpl_perm_some_notImage_hit (sIn sOut : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hds : s.ds = some st)
    (hpop : popGhostTailByInput st.pendingP sIn = none)
    (hbt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      st.trace st.trΔ st.h_inv sIn (st.trace.length + 1) = .some out)
    (himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = false)
    (hinlu : TraceTableOps.inlu st.trΔ.p sIn = some sOut) :
    (ghostImplₗ oSpecImpl
        (.inr (dsPermQuery sIn))).run s
      = pure (sOut, s.setDS
          { st with
            trace := st.trace ++ [⟨dsPermQuery sIn, sOut⟩]
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_any st.h_inv
              ⟨dsPermQuery sIn, sOut⟩ }) := by
  rw [ghostImpl_dsSlot oSpecImpl st s _ hds]
  change ghostForward sIn st s = _
  rw [ghostForward, hpop, hbt]
  change ghostBacktrackSome sIn out st s = _
  rw [ghostBacktrackSome, himg]
  simp only [Bool.false_eq_true, ite_false]
  rw [hinlu]

/-- **`BackTrack = some`, not in the codec image, fresh** — cf.
`d2sQueryStep_perm_some_notImage_fresh_rateOnly`. -/
lemma ghostImpl_perm_some_notImage_fresh (sIn : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hds : s.ds = some st)
    (hpop : popGhostTailByInput st.pendingP sIn = none)
    (hbt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      st.trace st.trΔ st.h_inv sIn (st.trace.length + 1) = .some out)
    (himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = false)
    (hinlu : TraceTableOps.inlu st.trΔ.p sIn = none) :
    (ghostImplₗ oSpecImpl
        (.inr (dsPermQuery sIn))).run s
      = (do
          let sampledOut ← freshState (U := U)
          pure (sampledOut, s.setDS
            { st with
              trace := st.trace ++ [⟨dsPermQuery sIn, sampledOut⟩]
              trΔ := { st.trΔ with p := TraceTableOps.insert st.trΔ.p sIn sampledOut }
              h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm st.h_inv sIn sampledOut })) := by
  rw [ghostImpl_dsSlot oSpecImpl st s _ hds]
  change ghostForward sIn st s = _
  rw [ghostForward, hpop, hbt]
  change ghostBacktrackSome sIn out st s = _
  rw [ghostBacktrackSome, himg]
  simp only [Bool.false_eq_true, ite_false]
  rw [hinlu]

/-- **`BackTrack = some`, in the codec image, forward-table hit** — cf.
`d2sQueryStep_perm_some_codec_hit_rateOnly`.  [CO25, §5.4] Item 4(e)i–ii: the key is logged
and no block is drawn. -/
lemma ghostImpl_perm_some_codec_hit (sIn sOut : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hds : s.ds = some st)
    (hpop : popGhostTailByInput st.pendingP sIn = none)
    (hbt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      st.trace st.trΔ st.h_inv sIn (st.trace.length + 1) = .some out)
    (himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (hinlu : TraceTableOps.inlu st.trΔ.p sIn = some sOut) :
    (ghostImplₗ oSpecImpl
        (.inr (dsPermQuery sIn))).run s
      = pure (sOut,
          (s.logKey (DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey
              (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out)).setDS
            { st with
              trace := st.trace ++ [⟨dsPermQuery sIn, sOut⟩]
              h_inv := TraceNabla.IsSubsetOfQueryLog_append_any st.h_inv
                ⟨dsPermQuery sIn, sOut⟩ }) := by
  rw [ghostImpl_dsSlot oSpecImpl st s _ hds]
  change ghostForward sIn st s = _
  rw [ghostForward, hpop, hbt]
  change ghostBacktrackSome sIn out st s = _
  rw [ghostBacktrackSome, himg]
  simp only [ite_true]
  rw [hinlu]

/-- **`BackTrack = some`, in the codec image, forward-table miss — the synthesis face** — cf.
`d2sQueryStep_perm_some_miss_rateOnly`.  The key is logged and `ghostSynthesis` draws block `0`. -/
lemma ghostImpl_perm_some_miss (sIn : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hds : s.ds = some st)
    (hpop : popGhostTailByInput st.pendingP sIn = none)
    (hbt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      st.trace st.trΔ st.h_inv sIn (st.trace.length + 1) = .some out)
    (himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (hinlu : TraceTableOps.inlu st.trΔ.p sIn = none) :
    (ghostImplₗ oSpecImpl
        (.inr (dsPermQuery sIn))).run s
      = ghostSynthesis sIn
          (DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey
            (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out) st
          (s.logKey (DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey
            (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out)) := by
  rw [ghostImpl_dsSlot oSpecImpl st s _ hds]
  change ghostForward sIn st s = _
  rw [ghostForward, hpop, hbt]
  change ghostBacktrackSome sIn out st s = _
  rw [ghostBacktrackSome, himg]
  simp only [ite_true]
  rw [hinlu]

omit [∀ i, Fintype (pSpec.Message i)] in
/-- The synthesis face, expanded: one pool block, one fresh capacity, one pending reference. -/
lemma ghostSynthesis_of_blockCount_pos (sIn : CanonicalSpongeState U)
    (κ : GKey StmtIn pSpec U δ)
    (hκ : blockCount (U := U) (δ := δ) κ ≠ 0) :
    ghostSynthesis (T_H := T_H) (T_P := T_P) sIn κ st s
      = (do
          let bp ← (BlockPool.draw κ 0).run s.pool
          let capacity ← freshCapacity (U := U)
          let sOut : CanonicalSpongeState U := d2sSynthesisState (U := U) bp.1 capacity
          pure (sOut,
            { s with
              pool := bp.2
              ds := some
                { st with
                  trace := st.trace ++ [⟨dsPermQuery sIn, sOut⟩]
                  pendingP :=
                    match ghostTailOfCount? κ 1 (blockCount (U := U) (δ := δ) κ - 1) with
                    | none => st.pendingP
                    | some tail => st.pendingP ++ [⟨sOut, tail⟩]
                  trΔ := { st.trΔ with p := TraceTableOps.insert st.trΔ.p sIn sOut }
                  h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm st.h_inv sIn sOut } })) := by
  rw [ghostSynthesis, ite_eq_right hκ]

omit [∀ i, Fintype (pSpec.Message i)] in
/-- The degenerate synthesis face: `L_V(i) = 0` aborts, as `d2sHandleBacktrackAfterG` fails on
an empty block list. -/
lemma ghostSynthesis_of_blockCount_zero (sIn : CanonicalSpongeState U)
    (κ : GKey StmtIn pSpec U δ)
    (hκ : blockCount (U := U) (δ := δ) κ = 0) :
    ghostSynthesis (T_H := T_H) (T_P := T_P) sIn κ st s
      = pure (dsDefaultAnswer (StmtIn := StmtIn) (U := U) (dsPermQuery sIn), s.abort) := by
  rw [ghostSynthesis, ite_eq_left hκ]

end FaceNormalForms

/-! ## 5. The bad predicate and its monotonicity -/

section Bad

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [DecidableEq StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local notation "ghostImplₗ" => ghostImpl (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

variable (oSpecImpl : QueryImpl oSpec ProbComp)
  (st : GhostDS StmtIn pSpec U δ T_H T_P)
  (s : GhostState oSpec StmtIn pSpec U δ T_H T_P)

/-- **The `bad` predicate of the coupling**: an aborted ghost is unconditionally
bad; a live ghost is bad exactly when the bad event `E` of [CO25, §5.7] holds of its trace. -/
def ghostBad : Prop :=
  badOfOptionTrace (StmtIn := StmtIn) (U := U) GhostDS.trace s.ds

omit [VCVCompatible U] [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
@[simp] lemma ghostBad_of_ds_eq_none (h : s.ds = none) : ghostBad s := by
  simp [ghostBad, h]

omit [VCVCompatible U] [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
@[simp] lemma ghostBad_some_iff (h : s.ds = some st) : ghostBad s ↔ E st.trace := by
  simp [ghostBad, h]

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, Fintype (pSpec.Message i)] [VCVCompatible U] in
lemma not_ghostBad_ds_isSome (h : ¬ ghostBad s) : ∃ st, s.ds = some st := by
  rcases hds : s.ds with _ | st
  · exact absurd (ghostBad_of_ds_eq_none s hds) h
  · exact ⟨st, rfl⟩

/-- "One ghost step either halts the oracle wrapper or extends its trace", as a predicate on the
successor state. -/
def TraceGrowsFrom
    (st : GhostDS StmtIn pSpec U δ T_H T_P)
    (s' : GhostState oSpec StmtIn pSpec U δ T_H T_P) : Prop :=
  ∀ st', s'.ds = some st' → ∃ extra, st'.trace = st.trace ++ extra

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **Every live outcome of a ghost step extends the trace.** -/
theorem ghostDSStep_traceGrowsFrom (q : (duplexSpongeOracle StmtIn U).Domain) :
    ∀ z ∈ support (ghostDSStep (T_H := T_H) (T_P := T_P) q st s), TraceGrowsFrom st z.2 := by
  rcases q with x | sIn | sOut
  all_goals
    simp only [ghostDSStep, ghostHash, ghostPermInv, ghostForward, ghostNoResult,
      ghostBacktrackSome, ghostPop, ghostSynthesis]
    repeat' first
      | solve | simp [TraceGrowsFrom, GhostState.setDS, GhostState.abort]
      | split
    all_goals aesop (add simp [TraceGrowsFrom, GhostState.setDS, GhostState.abort])

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- Run-level trace growth: every outcome of one `ghostImpl` step either halts the oracle wrapper or
extends its trace. -/
theorem ghostImpl_run_traceGrowsFrom
    (q : (oSpec + duplexSpongeOracle StmtIn U).Domain) :
    ∀ z ∈ support ((ghostImplₗ oSpecImpl q).run s), ∀ st', z.2.ds = some st' →
      ∃ st extra, s.ds = some st ∧ st'.trace = st.trace ++ extra := by
  rcases q with qa | qd
  · rw [ghostImpl_ambient]
    intro z hz st' hst'
    obtain ⟨r, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have hz' := (mem_support_pure_iff _ _).1 hz
    subst hz'
    have hds' : s.ds = some st' := by
      revert hst'
      dsimp only
      split <;> intro h <;> exact h
    exact ⟨st', [], hds', (List.append_nil _).symm⟩
  · rcases hds : s.ds with _ | st
    · rw [ghostImpl_dsSlot_abort oSpecImpl s qd hds]
      intro z hz st' hst'
      have hz' := (mem_support_pure_iff _ _).1 hz
      subst hz'
      rw [hds] at hst'
      exact absurd hst' (by simp)
    · rw [ghostImpl_dsSlot oSpecImpl st s qd hds]
      intro z hz st' hst'
      obtain ⟨extra, hextra⟩ := ghostDSStep_traceGrowsFrom st s qd z hz st' hst'
      exact ⟨st, extra, rfl, hextra⟩

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **Monotonicity of `ghostBad`** (the `h_mono` premise of `relTriple_simulateQ_run_upToBad`):
once the ghost is bad, every step keeps it bad. -/
theorem ghostBad_mono (q : (oSpec + duplexSpongeOracle StmtIn U).Domain)
    (hbad : ghostBad s) : ∀ z ∈ support ((ghostImplₗ oSpecImpl q).run s), ghostBad z.2 := by
  intro z hz
  refine badOfOptionTrace_mono (StmtIn := StmtIn) (U := U) GhostDS.trace ?_ hbad
  intro st' hst'
  exact ghostImpl_run_traceGrowsFrom oSpecImpl s q z hz st' hst'

end Bad

section StateSelectors

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  [DecidableEq StmtIn]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "GKeyₗ" => GKey StmtIn pSpec U δ

omit [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible U] [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Logging a `gᵢ`-key keeps the pool. -/
lemma pool_logKey (s : GhostStateₗ) (κ : GKeyₗ) : (s.logKey κ).pool = s.pool := rfl

omit [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible U] [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Logging a `gᵢ`-key appends it to the emitted-key list. -/
@[simp] lemma loggedKeys_logKey (s : GhostStateₗ) (κ : GKeyₗ) :
    (s.logKey κ).loggedKeys = s.loggedKeys ++ [κ] := by
  simp [GhostState.loggedKeys, GhostState.logKey]

end StateSelectors

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
