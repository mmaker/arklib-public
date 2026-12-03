/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.CanonicalReadout
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.EagerSampling
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.CouplingPoolBlind

/-!
# Native query laws under the canonical observer

At a pop the native handler reads the reserved rate and samples a capacity. At a synthesis the
sampled message, its padding and the native tail have the law of one fresh block vector, as on
the ghost side after completion.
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

local instance instSampleableUCanonicalSampling : SampleableType U := (SampleableType.ofFintype _)
local notation "GSpec" => gSpec (U := U) StmtIn pSpec δ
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

local notation "Aux" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "Inj" => stepInj (oSpec := oSpec) (U := U) GSpec
local notation "blind" => poolBlindImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "isG" => isGSpecQuery (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)

omit [SpongeSize U] [∀ i, VCVCompatible (pSpec.Message i)] in
lemma cache_auxiliary_joint {A : Type} (impl : QueryImpl oSpec ProbComp)
    (X : OracleComp Aux A) (hX : IsQueryBoundP X isG 0) (c : Cache) :
    poolBlindView <$> loggedRun (hybVerifierMessageCacheImpl (U := U) impl) c (simulateQ Inj X) =
      (fun a => ((a, []), c)) <$> simulateQ blind X :=
  loggedRun_auxiliary_of_noG _ (hybVerifierMessageCacheImpl_run_unitSlot impl ())
    (hybVerifierMessageCacheImpl_run_unifSlot impl) X hX c

/-- Auxiliary-only native work leaves the verifier-message cache and the log unchanged. -/
lemma canonical_ds_of_noG {A : Type} (impl : QueryImpl oSpec ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain) (qs : QS) (memo : PUnit)
    (X : OracleComp Aux A) (hX : IsQueryBoundP X isG 0)
    (answer : A → (duplexSpongeOracle StmtIn U).Range q) (next : A → QS)
    (raw : (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q).run qs).run) =
        (fun x => some (answer x, next x)) <$> X)
    (c : Cache) (l : List Entry) (phase : SourceTag) :
    (canonicalImpl impl (.inr q)).run ⟨some (qs, memo), c, l, phase⟩ =
      (fun x => (answer x, (⟨some (next x, memo), c, l, phase⟩ : CS))) <$>
        simulateQ blind X := by
  let finish : (A × QueryLog (oSpec + GSpec)) × Cache →
      (duplexSpongeOracle StmtIn U).Range q × CS := fun z =>
    (answer z.1.1, ⟨some (next z.1.1, memo), z.2,
      l ++ z.1.2.map (fun e => (phase, e)), phase⟩)
  calc
    _ = finish <$> (poolBlindView <$>
        loggedRun (hybVerifierMessageCacheImpl (U := U) impl) c (simulateQ Inj X)) := by
      rw [canonical_step_live]
      simp only [sourceRun, simulateQ_spec_query]
      rw [source_ds, raw]
      simp only [simulateQ_map, Functor.map_map]
      erw [loggedRun_map]
      simp only [bind_map_left, Option.map_some]
      simp only [finish, poolBlindView, emit, bind_pure_comp]
    _ = _ := by
      rw [cache_auxiliary_joint impl X hX c]
      simp [finish, Functor.map_map]

/-- The unit-slot draws of a native update can be replaced by one uniform vector. -/
lemma canonical_ds_of_iid (impl : QueryImpl oSpec ProbComp) (k : ℕ)
    (q : (duplexSpongeOracle StmtIn U).Domain) (qs : QS) (memo : PUnit)
    (answer : Vector U k → (duplexSpongeOracle StmtIn U).Range q)
    (next : Vector U k → QS)
    (raw : (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q).run qs).run) =
        (fun x => some (answer x, next x)) <$>
          d2sIidVector (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) k)
    (c : Cache) (l : List Entry) (phase : SourceTag) :
    (letI : MeasurableSpace ((duplexSpongeOracle StmtIn U).Range q × CS) := ⊤;
      letI : MeasurableSpace
          ((oSpec + duplexSpongeOracle StmtIn U).Range (.inr q) × CS) := ⊤;
      𝒟[(canonicalImpl impl (.inr q)).run ⟨some (qs, memo), c, l, phase⟩] =
        𝒟[(fun x => (answer x, (⟨some (next x, memo), c, l, phase⟩ : CS))) <$>
          ($ᵗ (Vector U k) : ProbComp _)]) := by
  let : MeasurableSpace ((duplexSpongeOracle StmtIn U).Range q × CS) := ⊤
  let : MeasurableSpace ((oSpec + duplexSpongeOracle StmtIn U).Range (.inr q) × CS) := ⊤
  have hbound := isG_d2sSampleVector (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) k
  rw [d2sSampleVector_eq_d2sIidVector] at hbound
  rw [canonical_ds_of_noG impl q qs memo _ hbound answer next raw c l phase]
  exact ((evalDistEq_iff_evalDist_eq.mpr
    (evalDist_simulateQ_d2sIidVector blind (poolBlindImpl_unit (U := U)
      (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) k)).map _).evalDist_eq

lemma materializedDS_pop_raw (pool : Pool) (gs : GDS) (input : CanonicalSpongeState U)
    (tail : GTail) (rest : List GEntry)
    (hpop : popGhostTailByInput gs.pendingP input = some (tail, rest))
    (hlen : tail.nextIdx + tail.remaining + 1 ≤ (pool tail.key).length) :
    (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (dsPermQuery input)).run
        (materializedDS pool gs)).run) = (do
      let cap ← d2sSampleCapacity (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      let result := materializePoppedGhostTail input tail rest
        (materializedTail pool tail).nextRate cap
      let next : GDS := {gs with
        trace := gs.trace ++ [⟨dsPermQuery input, result.1⟩]
        pendingP := result.2
        trΔ := {gs.trΔ with p := TraceTableOps.insert gs.trΔ.p input result.1}
        h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm gs.h_inv input result.1}
      pure (some (result.1, materializedDS pool next))) := by
  have hp : popRateOnlyTailByInput (materializedDS pool gs).rateCacheP input =
      some (materializedTail pool tail, materializedCache pool rest) := by
    change popRateOnlyTailByInput (materializedCache pool gs.pendingP) input = _
    rw [materializedCache_pop, hpop]
    rfl
  rw [d2sQueryStep_rateOnlyCache input _ _ _ hp]
  simp only [StateT.run_bind, StateT.run_lift, OptionT.run_bind, OptionT.run_lift,
    Option.elimM, bind_assoc, pure_bind, Option.elim_some, StateT.run_set,
    StateT.run_pure, OptionT.run_pure]
  apply bind_congr
  intro cap
  rw [materializedCache_materialize_pop pool input tail rest cap hlen]
  rfl

/-- The ghost's pop, read through a completed pool, has the law of the native pop: the reserved
block is read, and only the capacity is sampled. -/
lemma canonical_readout_pop (impl : QueryImpl oSpec ProbComp) (s : GS)
    (gs : GDS) (input : CanonicalSpongeState U) (tail : GTail) (rest : List GEntry)
    (live : s.ds = some gs)
    (hpop : popGhostTailByInput gs.pendingP input = some (tail, rest))
    (hlen : tail.nextIdx + tail.remaining + 1 ≤ (s.pool tail.key).length) :
    (letI : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤;
      letI : MeasurableSpace
          ((oSpec + duplexSpongeOracle StmtIn U).Range
            (.inr (dsPermQuery input)) × CS) := ⊤;
      𝒟[(canonicalImpl impl (.inr (dsPermQuery input))).run (readout s s.pool)] =
        𝒟[(fun z => (z.1, readout z.2 z.2.pool)) <$>
          ghostPop (T_H := T_H) (T_P := T_P) input tail rest gs s]) := by
  let : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤
  let : MeasurableSpace
      ((oSpec + duplexSpongeOracle StmtIn U).Range (.inr (dsPermQuery input)) × CS) := ⊤
  have hi : tail.nextIdx < (s.pool tail.key).length := by omega
  have drawn : BlockPool.drawn s.pool tail.key tail.nextIdx =
      some (materializedTail s.pool tail).nextRate := by
    simp [BlockPool.drawn, materializedTail, List.getD_eq_getElem?_getD, hi]
  rw [ghostPop, BlockPool.draw_of_drawn tail.key tail.nextIdx s.pool drawn, pure_bind]
  let result := fun cap => materializePoppedGhostTail input tail rest
    (materializedTail s.pool tail).nextRate cap
  let next : Vector U (SpongeSize.C U) → GDS := fun cap => {gs with
    trace := gs.trace ++ [⟨dsPermQuery input, (result cap).1⟩]
    pendingP := (result cap).2
    trΔ := {gs.trΔ with p := TraceTableOps.insert gs.trΔ.p input (result cap).1}
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm gs.h_inv input (result cap).1}
  have raw := materializedDS_pop_raw s.pool gs input tail rest hpop hlen
  rw [d2sSampleCapacity_eq_d2sIidVector] at raw
  have native := canonical_ds_of_iid impl (SpongeSize.C U) (dsPermQuery input)
    (materializedDS s.pool gs) ⟨⟩ (fun cap => (result cap).1)
    (fun cap => materializedDS s.pool (next cap))
    (by simpa only [bind_pure_comp, result, next] using raw)
    (observedKeyCache s.pool s.loggedKeys) (ghostLogRebuild s.pool s.log) s.phase
  simpa only [Functor.map_map, Function.comp_apply, map_bind, map_pure, readout, live,
    Option.map_some, bind_pure_comp, GhostState.setDS,
    GhostState.loggedKeys,
    result, next, freshCapacity] using native

/-- A fresh verifier-message query followed by auxiliary-only work samples the cache answer
once, and the native result, DS state and log all use that answer. -/
lemma canonical_ds_of_g_miss_aux {A : Type} (impl : QueryImpl oSpec ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain) (qs : QS) (memo : PUnit)
    (key : Key) (X : (GSpec).Range key → OracleComp Aux A)
    (hX : ∀ message, IsQueryBoundP (X message) isG 0)
    (answer : (GSpec).Range key → A → (duplexSpongeOracle StmtIn U).Range q)
    (next : (GSpec).Range key → A → QS)
    (raw : (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q).run qs).run) = (do
        let message ← liftM (OracleSpec.query (spec := Aux) (.inl key))
        (fun x => some (answer message x, next message x)) <$> X message))
    (c : Cache) (miss : c key = none) (l : List Entry) (phase : SourceTag) :
    (canonicalImpl impl (.inr q)).run ⟨some (qs, memo), c, l, phase⟩ = (do
      let message ← ($ᵗ ((GSpec).Range key) : ProbComp _)
      let x ← simulateQ blind (X message)
      pure (answer message x,
        (⟨some (next message x, memo), c.cacheQuery key message,
          l ++ [(phase, (⟨.inr key, message⟩ : Sigma (oSpec + GSpec)))], phase⟩ : CS))) := by
  rw [canonical_step_live]
  simp only [sourceRun, simulateQ_spec_query]
  rw [source_ds, raw]
  simp only [simulateQ_bind, simulateQ_map, map_bind, loggedRun_bind, bind_assoc]
  erw [simulateQ_stepInj_query, loggedRun_query,
    hybVerifierMessageCacheImpl_run_verifierMessageSlot_none impl key c miss]
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  intro message
  let finish : (A × QueryLog (oSpec + GSpec)) × Cache →
      (duplexSpongeOracle StmtIn U).Range q × CS := fun z =>
    (answer message z.1.1, ⟨some (next message z.1.1, memo), z.2,
      l ++ ((phase, (⟨.inr key, message⟩ : Sigma (oSpec + GSpec))) ::
        z.1.2.map (fun e => (phase, e))), phase⟩)
  calc
    _ = finish <$> (poolBlindView <$>
        loggedRun (hybVerifierMessageCacheImpl (U := U) impl) (c.cacheQuery key message)
          (simulateQ Inj (X message))) := by
      simp only [Functor.map_map]
      erw [loggedRun_map]
      simp only [bind_map_left, Option.map_some]
      simp [finish, poolBlindView, emit,
        filterD2SVerifierMessagePlusUnitQueryLog, bind_pure_comp]
    _ = _ := by
      rw [cache_auxiliary_joint impl _ (hX message)]
      simp [finish, Functor.map_map]

/-- The native synthesis sampler after the verifier-message query: reshaping and capacity. -/
def synthesisAux {i : pSpec.ChallengeIdx}
    (message : Vector U (verifierMessageSize (pSpec := pSpec) i)) :
    OracleComp Aux (Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) i) × Vector U
      (SpongeSize.C U)) := do
  let blocks ← d2sRateBlocksFromVerifierMessage (U := U) (StmtIn := StmtIn)
    (pSpec := pSpec) (δ := δ) message
  let cap ← d2sSampleCapacity (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
  pure (blocks, cap)

omit [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)]
  [LawfulTraceNablaImpl T_H T_P StmtIn U] in
lemma synthesisAux_noG {i : pSpec.ChallengeIdx}
    (message : Vector U (verifierMessageSize (pSpec := pSpec) i)) :
    IsQueryBoundP (synthesisAux (δ := δ) (StmtIn := StmtIn) message) isG 0 :=
  isQueryBoundP_bind (n := 0) (m := 0) (isG_d2sRateBlocksFromVerifierMessage message)
    (fun _ _ => isQueryBoundP_bind (n := 0) (m := 0) isG_d2sSampleCapacity
      (fun _ _ => isQueryBoundP_pure _ _ 0))

/-- With a positive block count, the raw synthesis is one verifier-message query followed by
its auxiliary sampling. -/
lemma synthesis_raw (input : CanonicalSpongeState U) (qs : QS)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (backtrack : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      qs.trace qs.trΔ qs.h_inv input (qs.trace.length + 1) = .some out)
    (pop : popRateOnlyTailByInput qs.rateCacheP input = none)
    (image : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (lookup : TraceTableOps.inlu qs.trΔ.p input = none)
    (positive : pSpec.Lᵥᵢ (U := U) out.roundIdx ≠ 0) :
    (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (dsPermQuery input)).run qs).run) = (do
        let message ← liftM (OracleSpec.query (spec := Aux) (.inl (keyOf out)))
        (fun pair => some (d2sSynthesisState (U := U)
          (pair.1.toList.getD 0 (Vector.replicate (SpongeSize.R U) (0 : U))) pair.2,
            synthesisNativeState input qs pair.1.toList pair.2)) <$>
          synthesisAux (δ := δ) (StmtIn := StmtIn) message) := by
  rw [d2sQueryStep_perm_some_miss_rateOnly_run input out qs backtrack pop image lookup,
    d2sQueryG]
  apply bind_congr
  intro message
  simp only [synthesisAux, map_bind, map_pure]
  apply bind_congr
  intro blocks
  cases listCase : blocks.toList with
  | nil =>
    have length := congrArg List.length listCase
    simp only [Vector.length_toList, List.length_nil] at length
    exact (positive length).elim
  | cons first rest =>
    apply bind_congr
    intro cap
    dsimp only [synthesisNativeState]
    erw [listCase]
    rfl

/-- The canonical synthesis law at a fresh key: the message, its padding and the native tail
come from one fresh block vector. -/
lemma canonical_synthesis_fresh (impl : QueryImpl oSpec ProbComp)
    (input : CanonicalSpongeState U) (qs : QS) (memo : PUnit)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (backtrack : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      qs.trace qs.trΔ qs.h_inv input (qs.trace.length + 1) = .some out)
    (pop : popRateOnlyTailByInput qs.rateCacheP input = none)
    (image : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (lookup : TraceTableOps.inlu qs.trΔ.p input = none)
    (positive : pSpec.Lᵥᵢ (U := U) out.roundIdx ≠ 0)
    (c : Cache) (miss : c (keyOf out) = none) (l : List Entry) (phase : SourceTag) :
    (letI : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤;
      letI : MeasurableSpace
          ((oSpec + duplexSpongeOracle StmtIn U).Range
            (.inr (dsPermQuery input)) × CS) := ⊤;
      𝒟[(canonicalImpl impl (.inr (dsPermQuery input))).run ⟨some (qs, memo), c, l, phase⟩] =
        𝒟[do
          let blocks ← freshList (Vector U (SpongeSize.R U))
            (blockCount (U := U) (δ := δ) (keyOf out))
          let cap ← freshCapacity (U := U)
          let answer := d2sSynthesisState (U := U)
            (blocks.getD 0 (Vector.replicate (SpongeSize.R U) (0 : U))) cap
          let message := BlockPool.blocksToVerifierMessage (U := U) out.roundIdx blocks
          pure (answer, (⟨some (synthesisNativeState input qs blocks cap, memo),
            c.cacheQuery (keyOf out) message,
            l ++ [(phase, (⟨.inr (keyOf out), message⟩ : Sigma (oSpec + GSpec)))], phase⟩ :
              CS))]) := by
  let : MeasurableSpace (CanonicalSpongeState U × CS) := ⊤
  let : MeasurableSpace
      ((oSpec + duplexSpongeOracle StmtIn U).Range (.inr (dsPermQuery input)) × CS) := ⊤
  let K := fun (message : (GSpec).Range (keyOf out)) (blocks : List (Vector U
    (SpongeSize.R U))) => do
    let cap ← freshCapacity (U := U)
    let answer := d2sSynthesisState (U := U)
      (blocks.getD 0 (Vector.replicate (SpongeSize.R U) (0 : U))) cap
    pure (answer, (⟨some (synthesisNativeState input qs blocks cap, memo),
      c.cacheQuery (keyOf out) message,
      l ++ [(phase, (⟨.inr (keyOf out), message⟩ : Sigma (oSpec + GSpec)))], phase⟩ : CS))
  have native := canonical_ds_of_g_miss_aux impl (dsPermQuery input) qs memo (keyOf out)
    (fun message => synthesisAux (δ := δ) (StmtIn := StmtIn) message)
    synthesisAux_noG
    (fun _ pair => d2sSynthesisState (U := U)
      (pair.1.toList.getD 0 (Vector.replicate (SpongeSize.R U) (0 : U))) pair.2)
    (fun _ pair => synthesisNativeState input qs pair.1.toList pair.2)
    (synthesis_raw input qs out backtrack pop image lookup positive) c miss l phase
  rw [native]
  let : MeasurableSpace (Vector U (verifierMessageSize (pSpec := pSpec) (keyOf out).1)) := ⊤
  have messageLaw :
      (letI : MeasurableSpace ((GSpec).Range (keyOf out)) := ⊤;
        𝒟[($ᵗ ((GSpec).Range (keyOf out)) : ProbComp _)] =
          𝒟[($ᵗ (Vector U (verifierMessageSize (pSpec := pSpec) (keyOf out).1)) : ProbComp
            _)]) := by
    let : MeasurableSpace ((GSpec).Range (keyOf out)) := ⊤
    rw [SampleableType.evalDist_uniformSample, SampleableType.evalDist_uniformSample]
    rfl
  refine Eq.trans ((evalDistEq_iff_evalDist_eq.mpr messageLaw).bind_left
    (β := CanonicalSpongeState U × CS) _).evalDist_eq ?_
  refine Eq.trans ?_ (uniform_rateBlocks_joint (keyOf out) K)
  apply evalDist_bind_congr
  intro message
  simp only [synthesisAux, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  apply evalDist_bind_congr
  intro blocks
  exact ((evalDistEq_iff_evalDist_eq.mpr
    (by
      rw [d2sSampleCapacity_eq_d2sIidVector]
      exact evalDist_simulateQ_d2sIidVector blind (poolBlindImpl_unit (U := U)
        (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) (SpongeSize.C U))).bind_left
    (fun cap => pure (d2sSynthesisState (U := U)
      (blocks.toList.getD 0 (Vector.replicate (SpongeSize.R U) (0 : U))) cap,
        (⟨some (synthesisNativeState input qs blocks.toList cap, memo),
          c.cacheQuery (keyOf out) message,
          l ++ [(phase, (⟨.inr (keyOf out), message⟩ : Sigma (oSpec + GSpec)))], phase⟩ :
            CS)))).evalDist_eq

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Native
