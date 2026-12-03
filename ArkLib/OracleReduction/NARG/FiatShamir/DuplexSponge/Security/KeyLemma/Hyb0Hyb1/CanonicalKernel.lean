/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.CanonicalSampling
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostPoolHistory

/-!
# The completion kernel on clean ghost histories

On every clean reachable ghost history, each query preserves the canonical observation after
pool completion.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleComp.ProgramLogic.Relational
namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Native
open DuplexSpongeFS DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.TraceTransform DuplexSpongeFS.Backtrack
open DuplexSpongeFS.KeyLemma.Hyb0Hyb1
open ProtocolSpec OracleComp.ProgramLogic.Relational
noncomputable section

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} [VCVCompatible StmtIn]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local instance instSampleableUCanonicalKernel : SampleableType U := (SampleableType.ofFintype _)
local notation "GSpec" => gSpec (U := U) StmtIn pSpec δ
local notation "Source" => oSpec + duplexSpongeOracle StmtIn U
local notation "QS" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Memo" => QS × PUnit
local notation "Cache" => QueryCache (gSpec (U := U) StmtIn pSpec δ)
local notation "Entry" => SourceTag × Sigma (oSpec + GSpec)
local notation "CS" => State Memo Cache Entry

local notation "GS" => GhostState oSpec StmtIn pSpec U δ T_H T_P
local notation "GDS" => GhostDS StmtIn pSpec U δ T_H T_P
local notation "Pool" => BlockPool StmtIn pSpec U δ
local notation "GEntry" => GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)
local notation "GTail" => GhostTail StmtIn pSpec U δ
local notation "Key" => GKey StmtIn pSpec U δ
local notation "keyOf" => DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)

/-- Lift a pointwise comparison on completed pools through the completion kernel. -/
lemma completionReadout_of_completed (impl : QueryImpl oSpec ProbComp)
    (q : (Source).Domain) (s : GS)
    (step : ∀ completed ∈ support ((BlockPool.completeAll s.loggedKeys).run s.pool),
      (letI : MeasurableSpace ((Source).Range q × CS) := ⊤;
        𝒟[(canonicalImpl impl q).run (readout {s with pool := completed.2} completed.2)] =
          𝒟[(fun z => (z.1, readout z.2 z.2.pool)) <$>
            (ghostEagerImpl impl q).run {s with pool := completed.2}])) :
    (letI : MeasurableSpace ((Source).Range q × CS) := ⊤;
      𝒟[(ghostImpl impl q).run s >>= fun z =>
        completionReadout z.2 >>= fun target => pure (z.1, target)] =
      𝒟[completionReadout s >>= fun target => (canonicalImpl impl q).run target]) := by
  let : MeasurableSpace ((Source).Range q × CS) := ⊤
  let : MeasurableSpace ((Source).Range q × GS) := ⊤
  have complete := ((evalDistEq_iff_evalDist_eq.mpr
    (GhostCompletion.completion_intertwine impl q s)).map
    (fun z => (z.1, readout z.2 z.2.pool))).evalDist_eq
  refine Eq.trans (by
    simpa only [completionReadout_eq_completionKernel, map_bind, map_pure, bind_map_left,
      bind_assoc, pure_bind, bind_pure_comp, Functor.map_map, Function.comp_def] using complete) ?_
  simp only [GhostCompletion.completionKernel, completionReadout, bind_assoc, pure_bind]
  apply evalDist_bind_congr_of_support
  intro completed supported
  exact (step completed supported).symm

/-- The completed ghost synthesis at a fresh key has the native full-state readout law. -/
lemma canonical_readout_synthesis (impl : QueryImpl oSpec ProbComp) (s : GS) (gs : GDS)
    (input : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (live : s.ds = some gs)
    (backtrack : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      gs.trace gs.trΔ gs.h_inv input (gs.trace.length + 1) = .some out)
    (pop : popGhostTailByInput gs.pendingP input = none)
    (image : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (lookup : TraceTableOps.inlu gs.trΔ.p input = none)
    (positive : pSpec.Lᵥᵢ (U := U) out.roundIdx ≠ 0)
    (saturated : EagerPoolSaturated s) (empty : s.pool (keyOf out) = [])
    (fresh : keyOf out ∉ s.loggedKeys)
    (absent : ∀ entry ∈ gs.pendingP, entry.tail.key ≠ keyOf out) :
    (letI : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤;
      letI : MeasurableSpace
          ((Source).Range (.inr (dsPermQuery input)) × CS) := ⊤;
      𝒟[(canonicalImpl impl (.inr (dsPermQuery input))).run (readout s s.pool)] =
        𝒟[(fun z => (z.1, readout z.2 z.2.pool)) <$>
          (ghostEagerImpl impl (.inr (dsPermQuery input))).run s]) := by
  let : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤
  let : MeasurableSpace
      ((Source).Range (.inr (dsPermQuery input)) × CS) := ⊤
  let : MeasurableSpace (CanonicalSpongeState U × GS) := ⊤
  have hpop : popRateOnlyTailByInput (materializedDS s.pool gs).rateCacheP input = none := by
    change popRateOnlyTailByInput (materializedCache s.pool gs.pendingP) input = _
    rw [materializedCache_pop, pop]
    rfl
  have miss : observedKeyCache s.pool s.loggedKeys (keyOf out) = none := by
    simp [observedKeyCache, fresh]
  have native := canonical_synthesis_fresh impl input (materializedDS s.pool gs) ⟨⟩ out
    backtrack hpop image lookup positive (observedKeyCache s.pool s.loggedKeys) miss
    (ghostLogRebuild s.pool s.log) s.phase
  have hL : blockCount (U := U) (δ := δ) (keyOf out) ≠ 0 := positive
  have ghost := ((evalDistEq_iff_evalDist_eq.mpr
    (evalDist_ghostEagerImpl_run_synthesis impl input out gs s live pop backtrack image lookup
      saturated empty hL)).map (fun z => (z.1, readout z.2 z.2.pool))).evalDist_eq
  rw [ghost]
  refine Eq.trans (by simpa only [readout, live, Option.map_some] using native) ?_
  simp only [map_bind, map_pure]
  apply evalDist_bind_congr_of_support
  intro blocks supported
  apply evalDist_bind_congr
  intro cap
  have read := readout_synthesis s gs input (keyOf out) blocks cap fresh absent
    (length_of_mem_support_freshList _ _ supported)
  dsimp only at read
  erw [read]
  rfl

/-- The fresh synthesis face commutes with the completion kernel. -/
lemma completionReadout_synthesis (impl : QueryImpl oSpec ProbComp) (s : GS) (gs : GDS)
    (input : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (live : s.ds = some gs)
    (backtrack : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      gs.trace gs.trΔ gs.h_inv input (gs.trace.length + 1) = .some out)
    (pop : popGhostTailByInput gs.pendingP input = none)
    (image : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (lookup : TraceTableOps.inlu gs.trΔ.p input = none)
    (positive : pSpec.Lᵥᵢ (U := U) out.roundIdx ≠ 0)
    (empty : s.pool (keyOf out) = []) (fresh : keyOf out ∉ s.loggedKeys)
    (absent : ∀ entry ∈ gs.pendingP, entry.tail.key ≠ keyOf out) :
    (letI : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤;
      letI : MeasurableSpace
          ((Source).Range (.inr (dsPermQuery input)) × CS) := ⊤;
      𝒟[(ghostImpl impl (.inr (dsPermQuery input))).run s >>= fun z =>
        completionReadout z.2 >>= fun target => pure (z.1, target)] =
      𝒟[completionReadout s >>= fun target =>
        (canonicalImpl impl (.inr (dsPermQuery input))).run target]) := by
  apply completionReadout_of_completed
  intro completed supported
  have saturated : EagerPoolSaturated ({s with pool := completed.2} : GS) := by
    intro key mem
    exact BlockPool.completeAll_run_saturates _ _ supported mem
  have stillEmpty : completed.2 (keyOf out) = [] :=
    (BlockPool.completeAll_run_apply_of_not_mem _ _ _ fresh supported).trans empty
  exact canonical_readout_synthesis impl {s with pool := completed.2} gs input out
    live backtrack pop image lookup positive saturated stillEmpty fresh absent

theorem canonical_codec_hit (impl : QueryImpl oSpec ProbComp)
    (input output : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (qs : QS) (memo : PUnit) (c : Cache) (value : (GSpec).Range (keyOf out))
    (l : List Entry) (phase : SourceTag)
    (bt : backTrackFwd (δ := δ) qs.trace qs.trΔ qs.h_inv input (qs.trace.length + 1) = .some out)
    (pop : popRateOnlyTailByInput qs.rateCacheP input = none)
    (image : d2sInCodecImagePredicate out = true)
    (lookup : TraceTableOps.inlu qs.trΔ.p input = some output)
    (hit : c (keyOf out) = some value) :
    (canonicalImpl impl (.inr (dsPermQuery input))).run ⟨some (qs, memo), c, l, phase⟩ =
      pure (output, (⟨some ({qs with
        trace := qs.trace ++ [⟨dsPermQuery input, output⟩],
        h_inv := TraceNabla.IsSubsetOfQueryLog_append_any qs.h_inv
          ⟨dsPermQuery input, output⟩}, memo), c,
        l ++ [(phase, (⟨.inr (keyOf out), value⟩ : Sigma (oSpec + GSpec)))], phase⟩ : CS)) := by
  apply canonical_ds_of_g_hit impl (dsPermQuery input) qs _ memo (keyOf out) output
  · rw [d2sQueryStep_perm_some_codec_hit_rateOnly input output out qs bt pop image lookup]
    erw [optionT_run_liftM_bind]
    rfl
  · exact hit

/-- At a codec hit, completion exposes the observed verifier-message answer, and the query
appends its tagged log entry before the table answer is returned. -/
theorem canonical_readout_codec_hit (impl : QueryImpl oSpec ProbComp)
    (s : GS) (gs : GDS) (pool : Pool) (input output : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (live : s.ds = some gs)
    (pop : popGhostTailByInput gs.pendingP input = none)
    (bt : backTrackFwd (δ := δ) gs.trace gs.trΔ gs.h_inv input (gs.trace.length + 1) = .some out)
    (image : d2sInCodecImagePredicate out = true)
    (lookup : TraceTableOps.inlu gs.trΔ.p input = some output)
    (mem : keyOf out ∈ s.loggedKeys) :
    (canonicalImpl impl (.inr (dsPermQuery input))).run (readout s pool) =
      pure (output, readout ((s.logKey (keyOf out)).setDS {gs with
        trace := gs.trace ++ [⟨dsPermQuery input, output⟩],
        h_inv := TraceNabla.IsSubsetOfQueryLog_append_any gs.h_inv
          ⟨dsPermQuery input, output⟩}) pool) := by
  rw [readout_setDS, readout_logKey_of_mem s pool (keyOf out) mem]
  simp only [readout, live, Option.map_some]
  apply canonical_codec_hit
  · exact bt
  · change popRateOnlyTailByInput (materializedCache pool gs.pendingP) input = none
    rw [materializedCache_pop, pop]
    rfl
  · exact image
  · exact lookup
  · simp [observedKeyCache, QueryCache.ofFn_apply, mem]

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Completing concatenated key lists completes them in sequence. -/
theorem completeAll_append (left right : List Key) (pool : Pool) :
    (BlockPool.completeAll (left ++ right)).run pool = (do
      let p ← (BlockPool.completeAll left).run pool
      (BlockPool.completeAll right).run p.2) := by
  induction left generalizing pool with
  | nil => simp
  | cons key left ih =>
    simp only [List.cons_append, BlockPool.completeAll_cons, StateT.run_bind, ih, bind_assoc]

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Completing a key that an earlier part of the list already completed draws nothing. -/
theorem completeAll_append_mem {A : Type} [MeasurableSpace A]
    (keys : List Key) (key : Key) (pool : Pool) (mem : key ∈ keys) (F : Pool → ProbComp A) :
    𝒟[(BlockPool.completeAll (keys ++ [key])).run pool >>= fun p => F p.2] =
      𝒟[(BlockPool.completeAll keys).run pool >>= fun p => F p.2] := by
  rw [completeAll_append]
  simp only [BlockPool.completeAll_cons, BlockPool.completeAll_nil, StateT.run_bind,
    StateT.run_pure, bind_assoc, pure_bind]
  apply evalDist_bind_congr_of_support
  intro p hp
  have sat := BlockPool.completeAll_run_saturates keys pool hp mem
  rw [BlockPool.materialize_eq, StateT.run_bind, BlockPool.extend_of_le key _ p.2 sat,
    pure_bind]
  rfl

/-- Codec hits commute with the completion kernel. -/
theorem completionReadout_codec_hit (impl : QueryImpl oSpec ProbComp)
    (s : GS) (gs : GDS) (input output : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (live : s.ds = some gs)
    (pop : popGhostTailByInput gs.pendingP input = none)
    (bt : backTrackFwd (δ := δ) gs.trace gs.trΔ gs.h_inv input (gs.trace.length + 1) = .some out)
    (image : d2sInCodecImagePredicate out = true)
    (lookup : TraceTableOps.inlu gs.trΔ.p input = some output)
    (mem : keyOf out ∈ s.loggedKeys) :
    (letI : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤;
      letI : MeasurableSpace
          ((Source).Range (.inr (dsPermQuery input)) × CS) := ⊤;
      𝒟[do let r ← (ghostImpl impl (.inr (dsPermQuery input))).run s
            let t ← completionReadout r.2
            pure (r.1, t)] =
        𝒟[do
          let t ← completionReadout s
          (canonicalImpl impl (.inr (dsPermQuery input))).run t]) := by
  let : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤
  let : MeasurableSpace
      ((Source).Range (.inr (dsPermQuery input)) × CS) := ⊤
  rw [ghostImpl_perm_some_codec_hit impl gs s input output out live pop bt image lookup]
  simp only [pure_bind, completionReadout, bind_assoc,
    canonical_readout_codec_hit impl s gs _ input output out live pop bt image lookup mem]
  have law := completeAll_append_mem (A := CanonicalSpongeState U × CS)
    s.loggedKeys (keyOf out) s.pool mem (fun pool =>
      pure (output, readout ((s.logKey (keyOf out)).setDS {gs with
        trace := gs.trace ++ [⟨dsPermQuery input, output⟩],
        h_inv := TraceNabla.IsSubsetOfQueryLog_append_any gs.h_inv
          ⟨dsPermQuery input, output⟩}) pool))
  simpa [GhostState.setDS, GhostState.logKey, GhostState.loggedKeys,
    List.filterMap_append] using law

/-- The ambient readout logs the query with its phase tag. -/
theorem canonical_readout_ambient (impl : QueryImpl oSpec ProbComp)
    (s : GS) (gs : GDS) (pool : Pool) (q : ι) (live : s.ds = some gs) :
    (canonicalImpl impl (.inl q)).run (readout s pool) = (do
      let a ← impl q
      pure (a, readout (s.logAmbient ⟨q, a⟩) pool)) := by
  simp only [readout_logAmbient]
  simpa only [readout, live, Option.map_some] using
    canonical_ambient impl q (materializedDS pool gs, ⟨⟩)
      (observedKeyCache pool s.loggedKeys) (ghostLogRebuild pool s.log) s.phase

/-- Ambient sampling commutes with completion in distribution. -/
theorem completionReadout_ambient (impl : QueryImpl oSpec ProbComp)
    (s : GS) (gs : GDS) (q : ι) (live : s.ds = some gs) :
    (letI : MeasurableSpace ((oSpec).Range q × CS) := ⊤;
      letI : MeasurableSpace
          ((Source).Range (.inl q) × CS) := ⊤;
      𝒟[do let r ← (ghostImpl impl (.inl q)).run s
            let t ← completionReadout r.2
            pure (r.1, t)] =
        𝒟[do
          let t ← completionReadout s
          (canonicalImpl impl (.inl q)).run t]) := by
  let : MeasurableSpace ((oSpec).Range q × CS) := ⊤
  let : MeasurableSpace
      ((Source).Range (.inl q) × CS) := ⊤
  simp only [ghostImpl_ambient_live impl gs s q live, bind_assoc, pure_bind,
    completionReadout, canonical_readout_ambient impl s gs _ q live]
  simpa [GhostState.logAmbient, GhostState.loggedKeys, List.filterMap_append] using
    (OracleComp.evalDist_bind_bind_swap (impl q)
      ((BlockPool.completeAll s.loggedKeys).run s.pool)
      (fun a p => pure (a, readout (s.logAmbient ⟨q, a⟩) p.2)))

/-- A deterministic ghost face and its native readout face commute with the completion
kernel. -/
theorem completionReadout_query_of_pure (impl : QueryImpl oSpec ProbComp)
    (q : (Source).Domain) (s s' : GS) (a : (Source).Range q)
    (ghost : (ghostImpl impl q).run s = pure (a, s'))
    (samePool : s'.pool = s.pool) (sameKeys : s'.loggedKeys = s.loggedKeys)
    (native : ∀ pool, (canonicalImpl impl q).run (readout s pool) =
      pure (a, readout s' pool)) :
    (do let r ← (ghostImpl impl q).run s
        let t ← completionReadout r.2
        pure (r.1, t)) =
      (do let t ← completionReadout s; (canonicalImpl impl q).run t) := by
  rw [ghost]
  simp only [pure_bind, completionReadout, samePool, sameKeys, bind_assoc]
  apply bind_congr
  intro p
  simp only [native]

/-- The canonical hash hit is the materialized ghost hash hit. -/
theorem canonical_readout_hash_hit (impl : QueryImpl oSpec ProbComp)
    (s : GS) (gs : GDS) (pool : Pool) (x : StmtIn) (cap : Vector U (SpongeSize.C U))
    (live : s.ds = some gs) (lookup : TraceTableOps.inlu gs.trΔ.h x = some cap) :
    (canonicalImpl impl (.inr (dsHashQuery x))).run (readout s pool) =
      pure (cap, readout (s.setDS {gs with
        trace := gs.trace ++ [⟨dsHashQuery x, cap⟩],
        h_inv := TraceNabla.IsSubsetOfQueryLog_append_any gs.h_inv ⟨dsHashQuery x, cap⟩})
          pool) := by
  simp only [readout, live, Option.map_some, GhostState.setDS]
  apply canonical_ds_of_pure
  exact d2sQueryStep_hash_hit_rateOnly x cap (materializedDS pool gs) lookup

/-- The canonical inverse hit is the materialized ghost inverse hit. -/
theorem canonical_readout_inverse_hit (impl : QueryImpl oSpec ProbComp)
    (s : GS) (gs : GDS) (pool : Pool) (out input : CanonicalSpongeState U)
    (live : s.ds = some gs) (lookup : TraceTableOps.outlu gs.trΔ.p out = some input) :
    (canonicalImpl impl (.inr (dsPermInvQuery out))).run (readout s pool) =
      pure (input, readout (s.setDS {gs with
        trace := gs.trace ++ [⟨dsPermInvQuery out, input⟩],
        h_inv := TraceNabla.IsSubsetOfQueryLog_append_any gs.h_inv
          ⟨dsPermInvQuery out, input⟩}) pool) := by
  simp only [readout, live, Option.map_some, GhostState.setDS]
  apply canonical_ds_of_pure
  exact d2sQueryStep_permInv_hit_rateOnly out input (materializedDS pool gs) lookup

/-- Sampled faces that leave the pool unchanged commute with the completion kernel. -/
lemma completionReadout_query_of_sample {A : Type} (impl : QueryImpl oSpec ProbComp)
    (q : (Source).Domain) (s : GS) (sample : ProbComp A)
    (answer : A → (Source).Range q) (update : A → GS)
    (ghost : (ghostImpl impl q).run s = (fun a => (answer a, update a)) <$> sample)
    (samePool : ∀ a, (update a).pool = s.pool)
    (sameKeys : ∀ a, (update a).loggedKeys = s.loggedKeys)
    (native : ∀ pool, (letI : MeasurableSpace ((Source).Range q × CS) := ⊤;
      𝒟[(canonicalImpl impl q).run (readout s pool)] =
        𝒟[(fun a => (answer a, readout (update a) pool)) <$> sample])) :
    (letI : MeasurableSpace ((Source).Range q × CS) := ⊤;
      𝒟[do let r ← (ghostImpl impl q).run s
            let t ← completionReadout r.2
            pure (r.1, t)] =
        𝒟[do
          let t ← completionReadout s
          (canonicalImpl impl q).run t]) := by
  let : MeasurableSpace ((Source).Range q × CS) := ⊤
  rw [ghost]
  simp only [bind_map_left, completionReadout, bind_assoc, pure_bind, samePool, sameKeys]
  calc
    _ = 𝒟[(BlockPool.completeAll s.loggedKeys).run s.pool >>= fun p => sample >>= fun a =>
        pure (answer a, readout (update a) p.2)] :=
      OracleComp.evalDist_bind_bind_swap sample ((BlockPool.completeAll s.loggedKeys).run s.pool)
        (fun a p => pure (answer a, readout (update a) p.2))
    _ = _ := by
      apply evalDist_bind_congr_of_support
      intro p _
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using (native p.2).symm

/-- A hash miss draws one capacity vector and leaves the native caches and log unchanged. -/
lemma canonical_readout_hash_miss (impl : QueryImpl oSpec ProbComp)
    (s : GS) (gs : GDS) (pool : Pool) (stmt : StmtIn)
    (live : s.ds = some gs) (lookup : TraceTableOps.inlu gs.trΔ.h stmt = none) :
    (letI : MeasurableSpace (Vector U (SpongeSize.C U) × CS) := ⊤;
      letI : MeasurableSpace
          ((Source).Range (.inr (dsHashQuery stmt)) × CS) := ⊤;
      𝒟[(canonicalImpl impl (.inr (dsHashQuery stmt))).run (readout s pool)] =
        𝒟[do
          let cap ← freshCapacity (U := U)
          pure (cap, readout (s.setDS {gs with
            trace := gs.trace ++ [(⟨dsHashQuery stmt, cap⟩ : Sigma
              (duplexSpongeOracle StmtIn U))]
            trΔ := {gs.trΔ with h := TraceTableOps.insert gs.trΔ.h stmt cap}
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_hash gs.h_inv stmt cap}) pool)]) := by
  let : MeasurableSpace (Vector U (SpongeSize.C U) × CS) := ⊤
  let : MeasurableSpace
      ((Source).Range (.inr (dsHashQuery stmt)) × CS) := ⊤
  let next : Vector U (SpongeSize.C U) → GDS := fun cap => {gs with
    trace := gs.trace ++ [(⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U))]
    trΔ := {gs.trΔ with h := TraceTableOps.insert gs.trΔ.h stmt cap}
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_hash gs.h_inv stmt cap}
  have raw : (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (dsHashQuery stmt)).run
        (materializedDS pool gs)).run) = (do
      let cap ← d2sSampleCapacity (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      pure (some (cap, materializedDS pool (next cap)))) := by
    rw [d2sQueryStep_hash_miss_rateOnly stmt (materializedDS pool gs) lookup]
    erw [optionT_run_liftM_bind]
    rfl
  rw [d2sSampleCapacity_eq_d2sIidVector] at raw
  have native := canonical_ds_of_iid impl (SpongeSize.C U) (dsHashQuery stmt)
    (materializedDS pool gs) ⟨⟩ id (fun cap => materializedDS pool (next cap))
    (by simpa only [bind_pure_comp, id_eq] using raw)
    (observedKeyCache pool s.loggedKeys) (ghostLogRebuild pool s.log) s.phase
  simpa only [readout, live, Option.map_some, bind_pure_comp, GhostState.setDS,
    GhostState.loggedKeys, next, freshCapacity, id_eq] using native

/-- An inverse miss inserts the sampled state as the input of the recorded pair. -/
lemma canonical_readout_inverse_miss (impl : QueryImpl oSpec ProbComp)
    (s : GS) (gs : GDS) (pool : Pool) (output : CanonicalSpongeState U)
    (live : s.ds = some gs) (lookup : TraceTableOps.outlu gs.trΔ.p output = none) :
    (letI : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤;
      letI : MeasurableSpace
          ((Source).Range (.inr (dsPermInvQuery output)) × CS) := ⊤;
      𝒟[(canonicalImpl impl (.inr (dsPermInvQuery output))).run (readout s pool)] =
        𝒟[do
          let input ← freshState (U := U)
          pure (input, readout (s.setDS {gs with
            trace := gs.trace ++ [(⟨dsPermInvQuery output, input⟩ : Sigma
              (duplexSpongeOracle StmtIn U))]
            trΔ := {gs.trΔ with p := TraceTableOps.insert gs.trΔ.p input output}
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm_inv gs.h_inv input output})
              pool)]) := by
  let : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤
  let : MeasurableSpace
      ((Source).Range (.inr (dsPermInvQuery output)) × CS) := ⊤
  let next : CanonicalSpongeState U → GDS := fun input => {gs with
    trace := gs.trace ++ [(⟨dsPermInvQuery output, input⟩ : Sigma
      (duplexSpongeOracle StmtIn U))]
    trΔ := {gs.trΔ with p := TraceTableOps.insert gs.trΔ.p input output}
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm_inv gs.h_inv input output}
  have raw : (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (dsPermInvQuery output)).run
        (materializedDS pool gs)).run) = (do
      let input ← d2sSampleState (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      pure (some (input, materializedDS pool (next input)))) := by
    rw [d2sQueryStep_permInv_miss_rateOnly output (materializedDS pool gs) lookup]
    erw [optionT_run_liftM_bind]
    rfl
  rw [d2sSampleState_eq_d2sIidVector] at raw
  have native := canonical_ds_of_iid impl (SpongeSize.N U) (dsPermInvQuery output)
    (materializedDS pool gs) ⟨⟩ id (fun input => materializedDS pool (next input))
    (by simpa only [bind_pure_comp, id_eq] using raw)
    (observedKeyCache pool s.loggedKeys) (ghostLogRebuild pool s.log) s.phase
  simpa only [readout, live, Option.map_some, bind_pure_comp, GhostState.setDS,
    GhostState.loggedKeys, next, freshState, id_eq] using native

/-- With no pending reference and no recognized source, a fresh forward query samples one state
and leaves the caches and log unchanged. -/
lemma canonical_readout_noResult_fresh (impl : QueryImpl oSpec ProbComp)
    (s : GS) (gs : GDS) (pool : Pool) (input : CanonicalSpongeState U)
    (live : s.ds = some gs)
    (pop : popGhostTailByInput gs.pendingP input = none)
    (bt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) gs.trace
      gs.trΔ gs.h_inv input (gs.trace.length + 1) = .noResult)
    (lookup : TraceTableOps.inlu gs.trΔ.p input = none) :
    (letI : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤;
      letI : MeasurableSpace
          ((Source).Range (.inr (dsPermQuery input)) × CS) := ⊤;
      𝒟[(canonicalImpl impl (.inr (dsPermQuery input))).run (readout s pool)] =
        𝒟[do
          let output ← freshState (U := U)
          pure (output, readout (s.setDS {gs with
            trace := gs.trace ++ [(⟨dsPermQuery input, output⟩ : Sigma
              (duplexSpongeOracle StmtIn U))]
            trΔ := {gs.trΔ with p := TraceTableOps.insert gs.trΔ.p input output}
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm gs.h_inv input output}) pool)]) := by
  let : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤
  let : MeasurableSpace
      ((Source).Range (.inr (dsPermQuery input)) × CS) := ⊤
  let next : CanonicalSpongeState U → GDS := fun output => {gs with
    trace := gs.trace ++ [(⟨dsPermQuery input, output⟩ : Sigma
      (duplexSpongeOracle StmtIn U))]
    trΔ := {gs.trΔ with p := TraceTableOps.insert gs.trΔ.p input output}
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm gs.h_inv input output}
  have raw : (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (dsPermQuery input)).run
        (materializedDS pool gs)).run) = (do
      let output ← d2sSampleState (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      pure (some (output, materializedDS pool (next output)))) := by
    have cache : popRateOnlyTailByInput (materializedDS pool gs).rateCacheP input = none := by
      rw [materializedDS, materializedCache_pop, pop]
      rfl
    rw [d2sQueryStep_perm_noResult_fresh_rateOnly input (materializedDS pool gs) bt cache lookup]
    erw [optionT_run_liftM_bind]
    rfl
  rw [d2sSampleState_eq_d2sIidVector] at raw
  have native := canonical_ds_of_iid impl (SpongeSize.N U) (dsPermQuery input)
    (materializedDS pool gs) ⟨⟩ id (fun output => materializedDS pool (next output))
    (by simpa only [bind_pure_comp, id_eq] using raw)
    (observedKeyCache pool s.loggedKeys) (ghostLogRebuild pool s.log) s.phase
  simpa only [readout, live, Option.map_some, bind_pure_comp, GhostState.setDS,
    GhostState.loggedKeys, next, freshState, id_eq] using native

/-- A fresh forward query whose `BackTrack` output is outside the codec image samples one state
and creates no verifier-message cache or log entry. -/
lemma canonical_readout_notImage_fresh (impl : QueryImpl oSpec ProbComp)
    (s : GS) (gs : GDS) (pool : Pool) (input : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (live : s.ds = some gs)
    (pop : popGhostTailByInput gs.pendingP input = none)
    (bt : backTrackFwd (δ := δ) gs.trace gs.trΔ gs.h_inv input (gs.trace.length + 1) = .some out)
    (image : d2sInCodecImagePredicate out = false)
    (lookup : TraceTableOps.inlu gs.trΔ.p input = none) :
    (letI : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤;
      letI : MeasurableSpace
          ((Source).Range (.inr (dsPermQuery input)) × CS) := ⊤;
      𝒟[(canonicalImpl impl (.inr (dsPermQuery input))).run (readout s pool)] =
        𝒟[do
          let output ← freshState (U := U)
          pure (output, readout (s.setDS {gs with
            trace := gs.trace ++ [(⟨dsPermQuery input, output⟩ : Sigma
              (duplexSpongeOracle StmtIn U))]
            trΔ := {gs.trΔ with p := TraceTableOps.insert gs.trΔ.p input output}
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm gs.h_inv input output}) pool)]) := by
  let : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤
  let : MeasurableSpace
      ((Source).Range (.inr (dsPermQuery input)) × CS) := ⊤
  let next : CanonicalSpongeState U → GDS := fun output => {gs with
    trace := gs.trace ++ [(⟨dsPermQuery input, output⟩ : Sigma
      (duplexSpongeOracle StmtIn U))]
    trΔ := {gs.trΔ with p := TraceTableOps.insert gs.trΔ.p input output}
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm gs.h_inv input output}
  have raw : (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (dsPermQuery input)).run
        (materializedDS pool gs)).run) = (do
      let output ← d2sSampleState (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      pure (some (output, materializedDS pool (next output)))) := by
    have cache : popRateOnlyTailByInput (materializedDS pool gs).rateCacheP input = none := by
      rw [materializedDS, materializedCache_pop, pop]
      rfl
    rw [d2sQueryStep_perm_some_notImage_fresh_rateOnly input out
      (materializedDS pool gs) bt cache image lookup]
    erw [optionT_run_liftM_bind]
    rfl
  rw [d2sSampleState_eq_d2sIidVector] at raw
  have native := canonical_ds_of_iid impl (SpongeSize.N U) (dsPermQuery input)
    (materializedDS pool gs) ⟨⟩ id (fun output => materializedDS pool (next output))
    (by simpa only [bind_pure_comp, id_eq] using raw)
    (observedKeyCache pool s.loggedKeys) (ghostLogRebuild pool s.log) s.phase
  simpa only [readout, live, Option.map_some, bind_pure_comp, GhostState.setDS,
    GhostState.loggedKeys, next, freshState, id_eq] using native

/-- A pop from a completed pool samples only the capacity. -/
lemma ghostEager_pop_of_completed (impl : QueryImpl oSpec ProbComp) (s : GS) (gs : GDS)
    (input : CanonicalSpongeState U) (tail : GTail) (rest : List GEntry)
    (live : s.ds = some gs)
    (pop : popGhostTailByInput gs.pendingP input = some (tail, rest))
    (saturated : EagerPoolSaturated s)
    (length : tail.nextIdx < (s.pool tail.key).length) :
    (ghostEagerImpl impl (.inr (dsPermQuery input))).run s =
      ghostPop (T_H := T_H) (T_P := T_P) input tail rest gs s := by
  have drawn : BlockPool.drawn s.pool tail.key tail.nextIdx =
      some (materializedTail s.pool tail).nextRate := by
    simp [BlockPool.drawn, materializedTail, List.getD_eq_getElem?_getD, length]
  rw [ghostEagerImpl_run, ghostImpl_perm_pop impl gs s input tail rest live pop]
  simp only [ghostPop, BlockPool.draw_of_drawn tail.key tail.nextIdx s.pool drawn,
    pure_bind, bind_assoc]
  apply bind_congr
  intro cap
  rw [BlockPool.completeAll_run_of_saturated]
  · rfl
  · simpa only [EagerPoolSaturated, GhostState.loggedKeys] using saturated

/-- The completion-kernel law at a pending delivery: the reserved rate is read, not
resampled. -/
lemma completionReadout_pop (impl : QueryImpl oSpec ProbComp) (s : GS) (gs : GDS)
    (input : CanonicalSpongeState U) (tail : GTail) (rest : List GEntry)
    (live : s.ds = some gs)
    (pop : popGhostTailByInput gs.pendingP input = some (tail, rest))
    (logged : tail.key ∈ s.loggedKeys)
    (budget : tail.nextIdx + tail.remaining + 1 ≤ blockCount (U := U) (δ := δ) tail.key) :
    (letI : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤;
      letI : MeasurableSpace
          ((Source).Range (.inr (dsPermQuery input)) × CS) := ⊤;
      𝒟[(ghostImpl impl (.inr (dsPermQuery input))).run s >>= fun z =>
        completionReadout z.2 >>= fun target => pure (z.1, target)] =
      𝒟[completionReadout s >>= fun target =>
        (canonicalImpl impl (.inr (dsPermQuery input))).run target]) := by
  apply completionReadout_of_completed
  intro completed supported
  have saturated : EagerPoolSaturated ({s with pool := completed.2} : GS) := by
    intro key mem
    exact BlockPool.completeAll_run_saturates _ _ supported mem
  have length : tail.nextIdx + tail.remaining + 1 ≤ (completed.2 tail.key).length :=
    budget.trans (saturated tail.key logged)
  rw [ghostEager_pop_of_completed impl {s with pool := completed.2} gs input tail rest
    live pop saturated (by change tail.nextIdx < (completed.2 tail.key).length; omega)]
  exact canonical_readout_pop impl {s with pool := completed.2} gs input tail rest live pop length

/-- The local completion-kernel law holds on every clean reachable ghost history. -/
lemma completionReadout_step_clean (hnd : NondegenerateRounds pSpec)
    (impl : QueryImpl oSpec ProbComp) (q : (Source).Domain) (s : GS)
    (reachable : GhostReachable s) (good : ¬ ghostBad s) :
    (letI : MeasurableSpace ((Source).Range q × CS) := ⊤;
      𝒟[(ghostImpl impl q).run s >>= fun z =>
        completionReadout z.2 >>= fun target => pure (z.1, target)] =
      𝒟[completionReadout s >>= fun target => (canonicalImpl impl q).run target]) := by
  let : MeasurableSpace ((Source).Range q × CS) := ⊤
  cases live : s.ds with
  | none => exact (good (ghostBad_of_ds_eq_none s live)).elim
  | some gs =>
    have clean : ¬ BadEventDS.E gs.trace := by
      simpa only [ghostBad, badOfOptionTrace, live, Option.elim_some] using good
    rcases q with ambient | stmt | input | output
    · exact completionReadout_ambient impl s gs ambient live
    · cases lookup : TraceTableOps.inlu gs.trΔ.h stmt with
      | none =>
        /- Full hash-miss completion/readout intertwining. The sampled capacity, unchanged g-cache,
        reference-cache materialization and actual hash-table insertion remain joint. -/
        let next : Vector U (SpongeSize.C U) → GS := fun cap => s.setDS {gs with
          trace := gs.trace ++ [⟨dsHashQuery stmt, cap⟩]
          trΔ := {gs.trΔ with h := TraceTableOps.insert gs.trΔ.h stmt cap}
          h_inv := TraceNabla.IsSubsetOfQueryLog_append_hash gs.h_inv stmt cap}
        apply completionReadout_query_of_sample impl (.inr (dsHashQuery stmt)) s
          (freshCapacity (U := U)) id next
        · rw [ghostImpl_hash_miss impl gs s stmt live lookup]
          simp only [bind_pure_comp, id_eq, next]
        · intro cap; rfl
        · intro cap; rfl
        · intro pool
          simpa only [id_eq, next, bind_pure_comp] using
            canonical_readout_hash_miss impl s gs pool stmt live lookup
      | some cap =>
        /- Hash hits commute with completion. -/
        apply congrArg evalDist
        apply completionReadout_query_of_pure impl (.inr (dsHashQuery stmt)) s
          (s.setDS {gs with
            trace := gs.trace ++ [⟨dsHashQuery stmt, cap⟩],
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_any gs.h_inv ⟨dsHashQuery stmt, cap⟩}) cap
        · exact ghostImpl_hash_hit impl gs s stmt cap live lookup
        · rfl
        · rfl
        · intro pool
          exact canonical_readout_hash_hit impl s gs pool stmt cap live lookup
    · cases pop : popGhostTailByInput gs.pendingP input with
      | some pair =>
        rcases pair with ⟨tail, rest⟩
        /- Reachability supplies every reservation premise of the full pop kernel law. -/
        obtain ⟨entry, mem, _, tailEq⟩ :=
          popGhostTailByInput_some_mem gs.pendingP input tail rest pop
        have logged := reachable.keyRegistry.pending gs live entry mem
        have budget := ((reachable.ledger gs live).2.2 entry mem).2.2.1
        rw [tailEq] at logged budget
        exact completionReadout_pop impl s gs input tail rest live pop logged budget.le
      | none =>
        cases backtrack : backTrackFwd (δ := δ) (pSpec := pSpec) gs.trace gs.trΔ gs.h_inv input
            (gs.trace.length + 1) with
        | err =>
          exact (DuplexSpongeFS.Hyb0Hyb1.backTrackFwd_ne_err_of_not_E (δ := δ) (pSpec :=
            pSpec) clean gs.h_inv input
            (gs.trace.length + 1) backtrack).elim
        | noResult =>
          cases lookup : TraceTableOps.inlu gs.trΔ.p input with
          | none =>
            /- Fresh forward query: completion commutes with the step. -/
            let next : CanonicalSpongeState U → GS := fun output => s.setDS {gs with
              trace := gs.trace ++ [⟨dsPermQuery input, output⟩]
              trΔ := {gs.trΔ with p := TraceTableOps.insert gs.trΔ.p input output}
              h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm gs.h_inv input output}
            apply completionReadout_query_of_sample impl (.inr (dsPermQuery input)) s
              (freshState (U := U)) id next
            · rw [ghostImpl_perm_noResult_fresh impl gs s input live pop backtrack lookup]
              simp only [bind_pure_comp, id_eq, next]
            · intro output; rfl
            · intro output; rfl
            · intro pool
              simpa only [id_eq, next, bind_pure_comp] using
                canonical_readout_noResult_fresh impl s gs pool input live pop backtrack lookup
          | some answer =>
            /- With no pending tail and no recovered source, a table hit only records the same edge.
            The completed latent pool and exact-vector g-cache remain joint with the
            native state. -/
            apply congrArg evalDist
            apply completionReadout_query_of_pure impl (.inr (dsPermQuery input)) s
              (s.setDS {gs with
                trace := gs.trace ++ [⟨dsPermQuery input, answer⟩],
                h_inv := TraceNabla.IsSubsetOfQueryLog_append_any gs.h_inv ⟨dsPermQuery input,
                  answer⟩}) answer
            · exact ghostImpl_perm_noResult_hit impl gs s input answer live pop backtrack lookup
            · rfl
            · rfl
            · intro pool
              have cache :
                  popRateOnlyTailByInput (materializedDS pool gs).rateCacheP input = none := by
                rw [materializedDS, materializedCache_pop, pop]
                rfl
              simp only [readout, live, Option.map_some, GhostState.setDS]
              apply canonical_ds_of_pure
              exact d2sQueryStep_perm_noResult_hit_rateOnly input answer (materializedDS pool gs)
                backtrack cache lookup
        | some out =>
          cases image : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U :=
            U) out with
          | false =>
            cases lookup : TraceTableOps.inlu gs.trΔ.p input with
            | none =>
              /- The full non-image fresh-forward kernel law uses one native state sample and one
              shared pool completion, preserving every terminal cache and trace coordinate. -/
              let next : CanonicalSpongeState U → GS := fun output => s.setDS {gs with
                trace := gs.trace ++ [⟨dsPermQuery input, output⟩]
                trΔ := {gs.trΔ with p := TraceTableOps.insert gs.trΔ.p input output}
                h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm gs.h_inv input output}
              apply completionReadout_query_of_sample impl (.inr (dsPermQuery input)) s
                (freshState (U := U)) id next
              · rw [ghostImpl_perm_some_notImage_fresh impl gs s input out
                  live pop backtrack image lookup]
                simp only [bind_pure_comp, id_eq, next]
              · intro output; rfl
              · intro output; rfl
              · intro pool
                simpa only [id_eq, next, bind_pure_comp] using
                  canonical_readout_notImage_fresh impl s gs pool input out
                    live pop backtrack image lookup
            | some answer =>
              /- A recovered source outside the codec image does not issue a g
              callback. Its table-hit
              face therefore commutes with completion by the same exact deterministic native law. -/
              apply congrArg evalDist
              apply completionReadout_query_of_pure impl (.inr (dsPermQuery input)) s
                (s.setDS {gs with
                  trace := gs.trace ++ [⟨dsPermQuery input, answer⟩],
                  h_inv := TraceNabla.IsSubsetOfQueryLog_append_any gs.h_inv ⟨dsPermQuery input,
                    answer⟩}) answer
              · exact ghostImpl_perm_some_notImage_hit impl gs s input answer out
                  live pop backtrack image lookup
              · rfl
              · rfl
              · intro pool
                have cache :
                  popRateOnlyTailByInput (materializedDS pool gs).rateCacheP input = none := by
                  rw [materializedDS, materializedCache_pop, pop]
                  rfl
                simp only [readout, live, Option.map_some, GhostState.setDS]
                apply canonical_ds_of_pure
                exact d2sQueryStep_perm_some_notImage_hit_rateOnly input answer out
                  (materializedDS pool gs)
                  backtrack cache image lookup
          | true =>
            cases lookup : TraceTableOps.inlu gs.trΔ.p input with
            | none =>
              /- Reachability and source uniqueness supply freshness for the synthesis. -/
              have fresh := reachable.synthesis_key_fresh hnd gs live clean backtrack lookup
              apply completionReadout_synthesis impl s gs input out live backtrack pop image lookup
              · intro zero
                have fit := DuplexSpongeFS.Lookahead.verifierMessageSize_le_Lvi_mul_R (U := U)
                  (pSpec := pSpec) out.roundIdx
                rw [zero, Nat.zero_mul] at fit
                exact Nat.not_le_of_lt (hnd.verifierMessagePos out.roundIdx) fit
              · exact fresh.1
              · exact fresh.2
              · intro entry mem equal
                exact fresh.2 (equal ▸ reachable.keyRegistry.pending gs live entry mem)
            | some answer =>
              exact completionReadout_codec_hit impl s gs input answer out
                live pop backtrack image lookup
                (reachable.codec_hit_logged hnd gs live clean backtrack image lookup)
    · cases lookup : TraceTableOps.outlu gs.trΔ.p output with
      | none =>
        /- Full inverse-miss completion/readout intertwining keeps the sampled input on the
        correct side of the permutation relation. -/
        let next : CanonicalSpongeState U → GS := fun input => s.setDS {gs with
          trace := gs.trace ++ [⟨dsPermInvQuery output, input⟩]
          trΔ := {gs.trΔ with p := TraceTableOps.insert gs.trΔ.p input output}
          h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm_inv gs.h_inv input output}
        apply completionReadout_query_of_sample impl (.inr (dsPermInvQuery output)) s
          (freshState (U := U)) id next
        · rw [ghostImpl_permInv_miss impl gs s output live lookup]
          simp only [bind_pure_comp, id_eq, next]
        · intro input; rfl
        · intro input; rfl
        · intro pool
          simpa only [id_eq, next, bind_pure_comp] using
            canonical_readout_inverse_miss impl s gs pool output live lookup
      | some input =>
        /- Inverse hits commute with the completion kernel. -/
        apply congrArg evalDist
        apply completionReadout_query_of_pure impl (.inr (dsPermInvQuery output)) s
          (s.setDS {gs with
            trace := gs.trace ++ [⟨dsPermInvQuery output, input⟩],
            h_inv := TraceNabla.IsSubsetOfQueryLog_append_any gs.h_inv
              ⟨dsPermInvQuery output, input⟩}) input
        · exact ghostImpl_permInv_hit impl gs s output input live lookup
        · rfl
        · rfl
        · intro pool
          exact canonical_readout_inverse_hit impl s gs pool output input live lookup

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Native
