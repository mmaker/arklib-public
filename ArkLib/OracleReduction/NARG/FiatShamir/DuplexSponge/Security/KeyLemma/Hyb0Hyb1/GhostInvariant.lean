/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.CacheOrder
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.KeyDeterminacy
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostChainInvCap
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ScanKeyLog
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostHistory

/-!
# The ghost/real coupling invariant

`realImplLogged` is the lazy real oracle with a phase-tagged log. `GhostRel` relates a ghost state
to a real state by trace and table agreement, cache and pool data, key provenance and log
agreement; it holds only at a live ghost.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS

noncomputable section

/-! ## The real side: the lazy real duplex sponge, with a log

`realImplLogged` is the lazy real oracle `Execution.lazyRealImpl` with a phase-tagged log of every
query. -/

section RealSide

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]

/-- **The real state of the Claim 5.21 coupling**: the lazy hash cache and dual permutation
table of `Execution.LazyRealState`, the tagged query log, and the current phase tag. -/
structure RealState where
  /-- The lazily sampled real oracles. -/
  lazy : Execution.LazyRealState StmtIn U
  /-- The tagged log of ambient and duplex-sponge queries, in `Hyb₀`'s shape. -/
  log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U) := []
  /-- The phase further entries are tagged with. -/
  phase : SourceTag := SourceTag.prover

/-- The real state the coupling starts from. -/
def realInit : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U) :=
  { lazy := Execution.emptyLazyRealState }

/-- **The real oracle of the coupling**: `Execution.lazyRealImpl` with every query/answer pair
appended to the tagged log. -/
def realImplLogged (oSpecImpl : QueryImpl oSpec ProbComp) :
    QueryImpl (oSpec + duplexSpongeOracle StmtIn U)
      (StateT (RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) ProbComp) :=
  ⟨fun q => StateT.mk fun s => do
    let p ← (Execution.lazyRealImpl oSpecImpl q).run s.lazy
    pure (p.1, { s with lazy := p.2, log := s.log ++ [(s.phase, ⟨q, p.1⟩)] })⟩

lemma realImplLogged_run (oSpecImpl : QueryImpl oSpec ProbComp)
    (q : (oSpec + duplexSpongeOracle StmtIn U).Domain)
    (s : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :
    (realImplLogged oSpecImpl q).run s
      = (do
          let p ← (Execution.lazyRealImpl oSpecImpl q).run s.lazy
          pure (p.1, ({ s with lazy := p.2, log := s.log ++ [(s.phase, ⟨q, p.1⟩)] } :
            RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)))) := rfl

end RealSide

/-! ## The invariant `R` -/

section Invariant

open DuplexSpongeFS.TraceTransform

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

/-- The ambient sub-log of a ghost log. -/
def ghostLogAmbient
    (log : GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) :
    TaggedQueryLog oSpec :=
  log.filterMap fun e => match e.2 with | .inl a => some (e.1, a) | .inr _ => none

/-- The ambient sub-log of a real log. -/
def realLogAmbient
    (log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)) :
    TaggedQueryLog oSpec :=
  log.filterMap fun e =>
    match e.2 with
    | ⟨.inl q, r⟩ => some (e.1, ⟨q, r⟩)
    | ⟨.inr _, _⟩ => none

/-- The pending-tail invariant `ProverTransform.D2SRateOnlyCacheInvariant`, restated on
`GhostDS`. -/
structure GhostCacheInvariant
    (st : GhostDS StmtIn pSpec U δ T_H T_P) : Prop where
  /-- Pending tails are keyed uniquely by their next full input state. -/
  keysNodup : (st.pendingP.map GhostCacheEntry.stateIn).Nodup
  /-- Every outstanding key was produced by a retained forward base entry. -/
  origin : ∀ e ∈ st.pendingP, ∃ sourceIn : CanonicalSpongeState U,
    (⟨dsPermQuery sourceIn, e.stateIn⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈
      getBaseTrace st.trace
  /-- No outstanding key has yet been used as a forward query input. -/
  forwardUnseen : ∀ e ∈ st.pendingP, ∀ sOut : CanonicalSpongeState U,
    (⟨dsPermQuery e.stateIn, sOut⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∉
      getBaseTrace st.trace

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, Fintype (pSpec.Message i)] [VCVCompatible StmtIn] [VCVCompatible U] in
/-- Nothing pending. -/
theorem ghostCacheInvariant_default :
    GhostCacheInvariant (default : GhostDS StmtIn pSpec U δ T_H T_P) where
  keysNodup := by simp
  origin := by intro e he; exact absurd he (by simp)
  forwardUnseen := by intro e he; exact absurd he (by simp)

/-- **Key provenance.**  Every drawn key is the `BackTrack` output key at
some input `s₀` that is already in the forward table `tr_∇.p`. -/
def GhostKeyAnchored (pool : BlockPool StmtIn pSpec U δ)
    (st : GhostDS StmtIn pSpec U δ T_H T_P) : Prop :=
  ∀ κ : GKey StmtIn pSpec U δ, pool κ ≠ [] →
    ∃ (s₀ : CanonicalSpongeState U) (d₀ : ℕ)
      (out₀ : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)),
      backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          st.trace st.trΔ st.h_inv s₀ d₀ = .some out₀ ∧
        DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey (δ := δ) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U) out₀ = κ ∧
        TraceTableOps.inlu st.trΔ.p s₀ ≠ none

omit [∀ i, Fintype (pSpec.Message i)] [VCVCompatible StmtIn] [VCVCompatible U]
  [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- Under key provenance on a clean trace, a synthesis (a `BackTrack` output at an input missing
from the forward table) names an undrawn key. -/
theorem GhostKeyAnchored.pool_eq_nil_of_synthesis
    {st : GhostDS StmtIn pSpec U δ T_H T_P}
    {pool : BlockPool StmtIn pSpec U δ}
    (hanchor : GhostKeyAnchored pool st) (hnd : NondegenerateRounds pSpec)
    (hgood : ¬ E st.trace) (hhash : DuplexSpongeFS.Hyb0Hyb1.HashLogFunctional st.trace)
    {input : CanonicalSpongeState U}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (hbt : backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv input
      (st.trace.length + 1) = .some out)
    (hmiss : TraceTableOps.inlu st.trΔ.p input = none) :
    pool (DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey out) = [] := by
  by_contra hnon
  obtain ⟨old, depth, previous, hb, hk, hseen⟩ := hanchor _ hnon
  have hout := DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey_injective hk
  subst previous
  have heq :=
    DuplexSpongeFS.Hyb0Hyb1.backTrackFwd_some_state_unique' hnd hgood hhash hb hbt
  apply hseen
  simpa only [heq] using hmiss

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, Fintype (pSpec.Message i)] [VCVCompatible StmtIn] [VCVCompatible U] in
/-- Nothing drawn. -/
theorem ghostKeyAnchored_empty
    (st : GhostDS StmtIn pSpec U δ T_H T_P) :
    GhostKeyAnchored (BlockPool.empty (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) st :=
  fun _ hκ => absurd rfl hκ

/-- A pending tail's key has already been drawn from. -/
def GhostPendingDrawn (pool : BlockPool StmtIn pSpec U δ)
    (st : GhostDS StmtIn pSpec U δ T_H T_P) : Prop :=
  ∀ e ∈ st.pendingP, pool e.tail.key ≠ []

/-- **Pending walks.**  Each pending key is reached by a squeeze walk of
`nextIdx` recorded forward steps from the end `σ₀` of an honest scan that is an exact fit for the
key's round. -/
def GhostPendingWalks (st : GhostDS StmtIn pSpec U δ T_H T_P) : Prop :=
  ∀ e ∈ st.pendingP, ∃ (stmt : StmtIn) (σ₀ : CanonicalSpongeState U)
      (rem : List (CanonicalSpongeState U × CanonicalSpongeState U)),
    Backtrack.HonestScanPrefix (DuplexSpongeFS.Hyb0Hyb1.forwardIndexNabla st.trace st.trΔ)
      stmt rem σ₀ ∧
      rem.length + 1 = Backtrack.exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) e.tail.key.1 ∧
      SqueezeWalk st.trace σ₀ e.tail.nextIdx e.stateIn

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, Fintype (pSpec.Message i)] [VCVCompatible StmtIn] [VCVCompatible U] in
/-- **`GhostPendingChains` from pending walks**, given that every pending index lies strictly
between `0` and the key's block count. -/
theorem ghostPendingChains_of_walks
    {st : GhostDS StmtIn pSpec U δ T_H T_P}
    (hnd : NondegenerateRounds pSpec) (hE : ¬ DuplexSpongeFS.BadEventDS.E st.trace)
    (hc : DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover st.trace st.trΔ)
    (hpos : ∀ e ∈ st.pendingP, 0 < e.tail.nextIdx)
    (hbound : ∀ e ∈ st.pendingP,
      e.tail.nextIdx < blockCount (U := U) (δ := δ) e.tail.key)
    (hwalks : GhostPendingWalks (T_H := T_H) (T_P := T_P) st) :
    GhostPendingChains (δ := δ) (pSpec := pSpec) st := by
  intro e he
  obtain ⟨stmt, σ₀, rem, hscan, hfit, hw⟩ := hwalks e he
  exact hasMidSqueezeChain_of_squeezeWalk hnd hE hc hscan hfit hw (hpos e he)
    (squeezeCalls_of_blockCount hnd e.tail.key (hbound e he))

/-- **The coupling invariant at a live ghost** whose `D2SQuery` state is `st`. -/
structure GhostRelLive
    (st : GhostDS StmtIn pSpec U δ T_H T_P)
    (s : GhostState oSpec StmtIn pSpec U δ T_H T_P)
    (s' : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) : Prop where
  /-- The ghost is obtained from its initial state by actual supported steps and phase changes. -/
  reachable : GhostReachable s
  /-- The oracle wrapper's `tr` is the duplex-sponge part of the real side's log. -/
  traceEq : st.trace = dsTraceOfLog (TaggedQueryLog.untagged s'.log)
  /-- `tr_∇` mirrors `tr`. -/
  mirror : st.trΔ.MirrorsQueryLog st.trace
  /-- `tr_∇` is a duplicate-free sub-index of `tr`. -/
  normalized : st.trΔ.IsNormalizedSubindex st.trace
  /-- The real hash cache is `tr_∇.h` read as a partial map. -/
  hashAgree : ∀ (x : StmtIn) (v : Vector U (SpongeSize.C U)),
    s'.lazy.hashCache x = some v ↔ TraceTableOps.inlu st.trΔ.h x = some v
  /-- The real dual permutation table holds exactly `tr_∇.p`'s normalized pairs. -/
  permAgree : ∀ x y : CanonicalSpongeState U,
    (x, y) ∈ s'.lazy.permTrace.edges ↔ (x, y) ∈ TraceTableOps.entries st.trΔ.p
  /-- The pending-tail provenance invariants. -/
  cache : GhostCacheInvariant st
  /-- The pool accounts for exactly what has been revealed. -/
  pool : GhostPoolConsistent s.pool st
  /-- The two logs agree on ambient entries. -/
  ambientEq : ghostLogAmbient s.log = realLogAmbient s'.log
  /-- The two sides agree on the phase tag. -/
  phaseEq : s.phase = s'.phase
  /-- The hash log of the ghost's trace is functional. -/
  hashFunctional : DuplexSpongeFS.Hyb0Hyb1.HashLogFunctional st.trace
  /-- The pool's drawn prefixes are the realized forward chains, position by position, for
  some per-key anchor assignment (`GhostPoolChain`). -/
  poolChain : ∃ keyState, GhostPoolChain (T_H := T_H) (T_P := T_P) keyState s.pool st
  /-- Key provenance (`GhostKeyAnchored`). -/
  keyAnchored : GhostKeyAnchored s.pool st
  /-- A pending tail's key has already been drawn from (`GhostPendingDrawn`). -/
  pendingDrawn : GhostPendingDrawn s.pool st
  /-- Each pending key is reached from its own round's squeeze start by exactly `nextIdx`
  recorded forward steps (`GhostPendingWalks`). -/
  pendingWalks : GhostPendingWalks (T_H := T_H) (T_P := T_P) st
  /-- **Key-log agreement**: the `StdTrace` scan's emission list on the real log is the
  ghost's own log (ambient entries, and one `gᵢ`-key per codec-image forward occurrence). -/
  keyLog : scanKeyLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)
    (T_H := T_H) (T_P := T_P) s'.log = s.log

omit [VCVCompatible StmtIn] [∀ i, DecidableEq (pSpec.Message i)] in
/-- On a clean trace, each pending key lies strictly inside its round's squeeze
(`GhostPendingChains`). -/
theorem GhostRelLive.pendingChains
    {st : GhostDS StmtIn pSpec U δ T_H T_P}
    {s : GhostState oSpec StmtIn pSpec U δ T_H T_P}
    {s' : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)}
    (h : GhostRelLive st s s') (hnd : NondegenerateRounds pSpec)
    (hE : ¬ DuplexSpongeFS.BadEventDS.E st.trace) :
    GhostPendingChains (δ := δ) (pSpec := pSpec) st := by
  obtain ⟨keyState, hchain⟩ := h.poolChain
  refine ghostPendingChains_of_walks hnd hE
    (DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover.of_mirrorsQueryLog h.mirror) ?_ ?_ h.pendingWalks
  · intro e he
    rw [← h.pool.pendingUndrawn e he]
    exact List.length_pos_of_ne_nil (h.pendingDrawn e he)
  · intro e he
    have := hchain.pendingBound e he
    omega

/-- **The invariant `R` of the Claim 5.21 coupling**: `GhostRelLive` at a live ghost; a halted
ghost is related to nothing. -/
def GhostRel
    (s : GhostState oSpec StmtIn pSpec U δ T_H T_P)
    (s' : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) : Prop :=
  ∃ st, s.ds = some st ∧ GhostRelLive st s s'

omit [VCVCompatible StmtIn] [∀ i, DecidableEq (pSpec.Message i)] in
/-- **`R` holds at the start of the coupling.**  Empty trace, empty tables, empty pool, empty
logs, both sides in the prover phase. -/
theorem GhostRel.init :
    GhostRel (ghostInit (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      (realInit (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) := by
  refine ⟨default, rfl, ?_⟩
  refine
    { reachable := .init
      traceEq := rfl
      mirror := TraceNabla.MirrorsQueryLog_empty_nil
      normalized := ⟨TraceNabla.IsSubsetOfQueryLog_empty_nil, ?_, ?_⟩
      hashAgree := ?_
      permAgree := ?_
      cache := ghostCacheInvariant_default
      pool := ghostPoolConsistent_empty_default
      ambientEq := rfl
      phaseEq := rfl
      hashFunctional := by intro _ _ _ hmem; exact absurd hmem (by simp)
      poolChain := ⟨fun _ => none, ghostPoolChain_init⟩
      keyAnchored := ghostKeyAnchored_empty _
      pendingDrawn := by intro e he; exact absurd he (by simp)
      pendingWalks := by intro e he; exact absurd he (by simp)
      keyLog := rfl }
  · exact entries_empty_nodup
  · exact entries_empty_nodup
  · intro x v
    constructor
    · intro hx
      exact absurd hx (by simp [Execution.emptyLazyRealState, realInit])
    · intro hx
      exact absurd (TraceTableOps.mem_entries_of_inlu_eq_some hx)
        (TraceTableOps.not_mem_entries_empty _)
  · intro x y
    constructor
    · intro hxy
      exact absurd hxy (by simp [Execution.emptyLazyRealState, realInit,
        OracleComp.RandomPermutation.emptyTrace])
    · intro hxy
      exact absurd hxy (TraceTableOps.not_mem_entries_empty _)

/-! ### The phase flip

The prover-to-verifier transition changes only the phase tag on both sides. -/

/-- Switch the ghost to the verifier phase. -/
def ghostFlip
    (s : GhostState oSpec StmtIn pSpec U δ T_H T_P) :
    GhostState oSpec StmtIn pSpec U δ T_H T_P :=
  { s with phase := SourceTag.verifier }

/-- Switch the real side to the verifier phase. -/
def realFlip (s' : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :
    RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U) :=
  { s' with phase := SourceTag.verifier }

omit [VCVCompatible StmtIn] [∀ i, DecidableEq (pSpec.Message i)] in
/-- The phase flip preserves `GhostRel` and non-badness. -/
theorem ghostFlip_hg
    (s : GhostState oSpec StmtIn pSpec U δ T_H T_P)
    (s' : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
    (hR : GhostRel s s') (hbad : ¬ ghostBad s) :
    GhostRel (ghostFlip s) (realFlip s') ∧ ¬ ghostBad (ghostFlip s) := by
  obtain ⟨st, hds, hlive⟩ := hR
  refine ⟨⟨st, hds, ?_⟩, ?_⟩
  · exact { hlive with reachable := hlive.reachable.phase SourceTag.verifier, phaseEq := rfl }
  · simpa [ghostBad, ghostFlip] using hbad

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, Fintype (pSpec.Message i)] [VCVCompatible StmtIn] [VCVCompatible U] in
/-- The phase flip preserves badness. -/
theorem ghostFlip_hg_bad
    (s : GhostState oSpec StmtIn pSpec U δ T_H T_P)
    (hbad : ghostBad s) : ghostBad (ghostFlip s) := by
  simpa [ghostBad, ghostFlip] using hbad

end Invariant

/-! ## Deferred blocks

At an undrawn index, the ghost's pool draw is one fresh uniform rate block. -/

section BlockLazy

variable {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]

/-! ### A synthesized state splits into its rate and capacity -/

omit [DecidableEq U] [VCVCompatible U] [SpongeUnit U] in
/-- Rate and capacity segments recompose a permutation state. -/
lemma d2sSynthesisState_segments (v : CanonicalSpongeState U) :
    d2sSynthesisState (U := U) (CanonicalSpongeState.rateSegment v)
      (CanonicalSpongeState.capacitySegment v) = v := by
  exact CanonicalSpongeState.rate_capacity_recompose v

end BlockLazy

section BlockLazyFaces

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [DecidableEq StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local instance instSampleableUBLF : SampleableType U := (SampleableType.ofFintype _)

omit [SpongeSize U] in
/-- One fresh draw. -/
lemma freshList_one (β : Type) [SampleableType β] :
    freshList β 1 = ((do let b ← $ᵗ β; pure [b]) : ProbComp (List β)) := by
  simp [freshList_succ]

omit [DecidableEq StmtIn] [DecidableEq U] [∀ i, DecidableEq (pSpec.Message i)]
  [∀ i, Fintype (pSpec.Message i)] in
/-- **The pool draw at an exactly-undrawn index is one fresh uniform block.** -/
lemma draw_run_of_length_eq
    (κ : GKey StmtIn pSpec U δ) (j : ℕ)
    (pool : BlockPool StmtIn pSpec U δ)
    (h : (pool κ).length = j) :
    (BlockPool.draw κ j).run pool
      = (do
          let b ← $ᵗ (Vector U (SpongeSize.R U))
          pure (b, Function.update pool κ (pool κ ++ [b]))) := by
  rw [BlockPool.draw_eq, StateT.run_bind, BlockPool.extend_run, h, Nat.add_sub_cancel_left,
    freshList_one]
  simp only [bind_assoc, pure_bind, StateT.run_pure]
  refine bind_congr fun b => ?_
  have hget : (pool κ ++ [b]).getD j (Vector.replicate (SpongeSize.R U) (0 : U)) = b := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [h]), Option.getD_some,
      List.getElem_append_right (by omega)]
    simp [h]
  rw [hget]

omit [∀ i, DecidableEq (pSpec.Message i)] [∀ i, Fintype (pSpec.Message i)] in
/-- **The cache-pop face at an undrawn block**: one fresh rate block, one fresh capacity. -/
lemma ghostPop_of_undrawn (sIn : CanonicalSpongeState U)
    (tail : GhostTail StmtIn pSpec U δ)
    (cacheTail : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (st : GhostDS StmtIn pSpec U δ T_H T_P)
    (s : GhostState oSpec StmtIn pSpec U δ T_H T_P)
    (h : (s.pool tail.key).length = tail.nextIdx) :
    ghostPop (T_H := T_H) (T_P := T_P) sIn tail cacheTail st s
      = (do
          let b ← $ᵗ (Vector U (SpongeSize.R U))
          let capacity ← freshCapacity (U := U)
          let realized := materializePoppedGhostTail sIn tail cacheTail b capacity
          pure (realized.1,
            { s with
              pool := Function.update s.pool tail.key (s.pool tail.key ++ [b])
              ds := some
                { st with
                  trace := st.trace ++ [⟨dsPermQuery sIn, realized.1⟩]
                  pendingP := realized.2
                  trΔ := { st.trΔ with p := TraceTableOps.insert st.trΔ.p sIn realized.1 }
                  h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm st.h_inv sIn
                    realized.1 } })) := by
  rw [ghostPop, draw_run_of_length_eq tail.key tail.nextIdx s.pool h, bind_assoc]
  refine bind_congr fun b => ?_
  rw [pure_bind]

omit [∀ i, DecidableEq (pSpec.Message i)] [∀ i, Fintype (pSpec.Message i)] in
/-- **The synthesis face at an untouched key**: block `0` is one fresh rate block. -/
lemma ghostSynthesis_of_undrawn (sIn : CanonicalSpongeState U)
    (κ : GKey StmtIn pSpec U δ)
    (st : GhostDS StmtIn pSpec U δ T_H T_P)
    (s : GhostState oSpec StmtIn pSpec U δ T_H T_P)
    (hκ : blockCount (U := U) (δ := δ) κ ≠ 0) (h : (s.pool κ).length = 0) :
    ghostSynthesis (T_H := T_H) (T_P := T_P) sIn κ st s
      = (do
          let b ← $ᵗ (Vector U (SpongeSize.R U))
          let capacity ← freshCapacity (U := U)
          let sOut : CanonicalSpongeState U := d2sSynthesisState (U := U) b capacity
          pure (sOut,
            { s with
              pool := Function.update s.pool κ (s.pool κ ++ [b])
              ds := some
                { st with
                  trace := st.trace ++ [⟨dsPermQuery sIn, sOut⟩]
                  pendingP :=
                    match ghostTailOfCount? κ 1 (blockCount (U := U) (δ := δ) κ - 1) with
                    | none => st.pendingP
                    | some tail => st.pendingP ++ [⟨sOut, tail⟩]
                  trΔ := { st.trΔ with p := TraceTableOps.insert st.trΔ.p sIn sOut }
                  h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm st.h_inv sIn sOut } })) := by
  rw [ghostSynthesis_of_blockCount_pos st s sIn κ hκ,
    draw_run_of_length_eq κ 0 s.pool h, bind_assoc]
  refine bind_congr fun b => ?_
  rw [pure_bind]
  rfl

/-! ### The final read-back of `g` -/

/-- **The final read-back of `g`.**  Complete every key the ghost emitted, then read each logged
key's `gᵢ`-answer off the completed pool, giving `Hyb₁`'s filtered tagged log. -/
def ghostCompleteLog
    (s : GhostState oSpec StmtIn pSpec U δ T_H T_P) :
    ProbComp (TaggedQueryLog (oSpec + gSpec (U := U) StmtIn pSpec δ)) := do
  let p ← (BlockPool.completeAll s.loggedKeys).run s.pool
  pure (ghostLogRebuild p.2 s.log)

end BlockLazyFaces

/-! ## Packaging a ghost run into `Option CanonicalFSOut` -/

section FinalOutput

open DuplexSpongeFS.TraceTransform

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [DecidableEq (GKey StmtIn pSpec U δ)]

/-- **The final packaging of a ghost run.**  Read `g` back (`ghostCompleteLog`), apply
`Hyb₁`'s trace remap to the rebuilt log, and assemble the output as `hybridGameDist` does. -/
def ghostFinalOutput (x : StmtIn) (nargString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (stmtOut? : Option StmtOut)
    (s : GhostState oSpec StmtIn pSpec U δ T_H T_P) :
    ProbComp (Option (BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := do
  let log ← ghostCompleteLog s
  let tr? ← runHybridTraceMap (instSampleable := (SampleableType.ofFintype _))
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (Salt := Salt)
    (hyb1TraceTranslation (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
      (U := U) (δ := δ))
    log
  pure (some (x, stmtOut?, (SaltCodec.encode (Salt := Salt) nargString.1, nargString.2),
    tr?.getD []))

end FinalOutput

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
