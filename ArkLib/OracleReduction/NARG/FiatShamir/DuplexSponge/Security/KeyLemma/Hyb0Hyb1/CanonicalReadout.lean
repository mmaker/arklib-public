/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.CanonicalObserver
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostCompletion

/-!
# Readout of a completed ghost pool

A completed pool supplies every pending native tail, cache entry and logged answer of the
canonical observation.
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

/-- Read every reserved tail block from the completed pool. -/
def materializedTail (pool : Pool) (tail : GTail) : RateOnlyTail (U := U) :=
  ⟨(pool tail.key).getD tail.nextIdx (Vector.replicate (SpongeSize.R U) (0 : U)),
    ((pool tail.key).drop (tail.nextIdx + 1)).take tail.remaining⟩

def materializedCache (pool : Pool) (entries : List GEntry) : List (RateOnlyCacheEntry (U := U)) :=
  entries.map fun e => ⟨e.stateIn, materializedTail pool e.tail⟩

def materializedDS (pool : Pool) (gs : GDS) : QS :=
  {trace := gs.trace, rateCacheP := materializedCache pool gs.pendingP,
    trΔ := gs.trΔ, h_inv := gs.h_inv, _phantom := none}

/-- Observed key membership, including zero-length answers, determines cache membership. -/
def observedKeyCache (pool : Pool) (keys : List Key) : Cache :=
  QueryCache.ofFn fun κ => if κ ∈ keys then
    some (BlockPool.blocksToVerifierMessage (U := U) κ.1 (pool κ)) else none

-- Materialization preserves the actual first-match cache lookup, including list order.
omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] in
lemma materializedCache_pop (pool : Pool) (entries : List GEntry)
    (input : CanonicalSpongeState U) :
    popRateOnlyTailByInput (materializedCache pool entries) input =
      (popGhostTailByInput entries input).map
        (fun p => (materializedTail pool p.1, materializedCache pool p.2)) := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    by_cases hi : entry.stateIn = input
    · simp [materializedCache, popRateOnlyTailByInput, popGhostTailByInput, hi]
    · simp only [materializedCache, List.map_cons, popRateOnlyTailByInput,
        popGhostTailByInput, hi, ite_false] at ih ⊢
      rw [ih]
      cases popGhostTailByInput entries input <;> rfl

/-- The joint readout of the canonical observation from a ghost state and a completed pool. -/
def readout (s : GS) (pool : Pool) : CS :=
  ⟨s.ds.map (fun gs => (materializedDS pool gs, ⟨⟩)), observedKeyCache pool s.loggedKeys,
    ghostLogRebuild pool s.log, s.phase⟩

/-- Complete the ghost's pool, then apply the joint readout. -/
def completionReadout (s : GS) : ProbComp CS := do
  let p ← (BlockPool.completeAll s.loggedKeys).run s.pool
  pure (readout s p.2)

omit [∀ i, VCVCompatible (pSpec.Message i)] in
@[simp] theorem materializedDS_trace (pool : Pool) (gs : GDS) :
    (materializedDS pool gs).trace = gs.trace := rfl

omit [∀ i, VCVCompatible (pSpec.Message i)] in
@[simp] theorem materializedDS_trΔ (pool : Pool) (gs : GDS) :
    (materializedDS pool gs).trΔ = gs.trΔ := rfl

omit [∀ i, VCVCompatible (pSpec.Message i)] in
@[simp] theorem readout_setDS (s : GS) (pool : Pool) (gs : GDS) :
    readout (s.setDS gs) pool =
      {readout s pool with live := some (materializedDS pool gs, ⟨⟩)} := rfl

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Ambient logging appends the tagged entry and leaves the verifier-message cache. -/
theorem readout_logAmbient (s : GS) (pool : Pool) (e : Sigma oSpec) :
    readout (s.logAmbient e) pool =
      {readout s pool with log := (readout s pool).log ++
        [(s.phase, (⟨Sum.inl e.1, e.2⟩ : Sigma (oSpec + GSpec)))]} := by
  simp [readout, GhostState.logAmbient, GhostState.loggedKeys, ghostLogRebuild,
    List.filterMap_append, List.map_append]

omit [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] in
lemma materializedTail_advance (pool : Pool) (tail : GTail)
    (hlen : tail.nextIdx + tail.remaining + 1 ≤ (pool tail.key).length) :
    (materializedTail pool tail).advance? =
      tail.advance?.map (materializedTail pool) := by
  rcases tail with ⟨κ, idx, rem⟩
  cases rem with
  | zero => simp [materializedTail, GhostTail.advance?, RateOnlyTail.advance?]
  | succ rem =>
    have hi : idx + 1 < (pool κ).length := by dsimp at hlen; omega
    have hd := List.drop_eq_getElem_cons hi
    have hg : (pool κ).getD (idx + 1) (Vector.replicate (SpongeSize.R U) (0 : U)) =
        (pool κ)[idx + 1] := by simp [List.getD_eq_getElem?_getD, hi]
    simp only [materializedTail, GhostTail.advance?, Option.map_some]
    rw [hd]
    simp only [List.take_succ_cons, RateOnlyTail.advance?]
    rw [hg]

omit [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] in
lemma materializedCache_materialize_pop (pool : Pool) (input : CanonicalSpongeState U)
    (tail : GTail) (rest : List GEntry) (cap : Vector U (SpongeSize.C U))
    (hlen : tail.nextIdx + tail.remaining + 1 ≤ (pool tail.key).length) :
    materializePoppedRateOnlyTail input (materializedTail pool tail)
        (materializedCache pool rest) cap =
      (fun p => (p.1, materializedCache pool p.2))
        (materializePoppedGhostTail input tail rest (materializedTail pool tail).nextRate cap) := by
  unfold materializePoppedRateOnlyTail materializePoppedGhostTail materializeRateOnlyCacheEntry
    materializeRateOnlyTail
  rw [materializedTail_advance pool tail hlen]
  cases tail.advance? <;> rfl

omit [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)]
  [LawfulTraceNablaImpl T_H T_P StmtIn U] in
lemma materializedCache_pool_congr (pool pool' : Pool) (entries : List GEntry)
    (same : ∀ entry ∈ entries, pool entry.tail.key = pool' entry.tail.key) :
    materializedCache pool entries = materializedCache pool' entries := by
  apply List.map_congr_left
  intro entry hentry
  simp only [materializedTail, same entry hentry]

omit [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)]
  [LawfulTraceNablaImpl T_H T_P StmtIn U] in
lemma materializedCache_update_of_absent [DecidableEq Key] (pool : Pool) (key : Key)
    (blocks : List (Vector U (SpongeSize.R U))) (entries : List GEntry)
    (absent : ∀ entry ∈ entries, entry.tail.key ≠ key) :
    materializedCache (Function.update pool key blocks) entries =
      materializedCache pool entries := by
  apply materializedCache_pool_congr
  intro entry hentry
  exact Function.update_of_ne (absent entry hentry) _ _

omit [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)]
  [LawfulTraceNablaImpl T_H T_P StmtIn U] in
lemma materializedTail_ofCount (pool : Pool) (key : Key)
    (blocks : List (Vector U (SpongeSize.R U)))
    (atKey : pool key = blocks)
    (length : blocks.length = blockCount (U := U) (δ := δ) key) :
    (ghostTailOfCount? key 1 (blockCount (U := U) (δ := δ) key - 1)).map
        (materializedTail pool) =
      RateOnlyTail.ofBlocks? blocks.tail := by
  rw [← length]
  cases blocks with
  | nil => simp [ghostTailOfCount?, RateOnlyTail.ofBlocks?]
  | cons first blocks =>
    cases blocks with
    | nil => simp [ghostTailOfCount?, RateOnlyTail.ofBlocks?]
    | cons second blocks =>
      simp [ghostTailOfCount?, RateOnlyTail.ofBlocks?, materializedTail, atKey]

/-- Readout of the native synthesis update, with all tail blocks stored. -/
def synthesisNativeState (input : CanonicalSpongeState U) (qs : QS)
    (blocks : List (Vector U (SpongeSize.R U))) (cap : Vector U (SpongeSize.C U)) : QS :=
  let answer := d2sSynthesisState (U := U)
    (blocks.getD 0 (Vector.replicate (SpongeSize.R U) (0 : U))) cap
  {qs with
    trace := qs.trace ++ [⟨dsPermQuery input, answer⟩]
    rateCacheP := match RateOnlyTail.ofBlocks? blocks.tail with
      | none => qs.rateCacheP
      | some tail => qs.rateCacheP ++ [⟨answer, tail⟩]
    trΔ := {qs.trΔ with p := TraceTableOps.insert qs.trΔ.p input answer}
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm qs.h_inv input answer}

/-- The ghost's synthesis update records the tail blocks by reference. -/
def synthesisGhostState (input : CanonicalSpongeState U) (key : Key) (gs : GDS)
    (answer : CanonicalSpongeState U) : GDS :=
  {gs with
    trace := gs.trace ++ [⟨dsPermQuery input, answer⟩]
    pendingP := match ghostTailOfCount? key 1 (blockCount (U := U) (δ := δ) key - 1) with
      | none => gs.pendingP
      | some tail => gs.pendingP ++ [⟨answer, tail⟩]
    trΔ := {gs.trΔ with p := TraceTableOps.insert gs.trΔ.p input answer}
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm gs.h_inv input answer}

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- A new pool key changes no existing reserved tail, and reading its reservation is the native
synthesis. -/
lemma materializedDS_synthesis [DecidableEq Key] (pool : Pool) (gs : GDS)
    (input : CanonicalSpongeState U) (key : Key) (blocks : List (Vector U (SpongeSize.R U)))
    (cap : Vector U (SpongeSize.C U))
    (absent : ∀ entry ∈ gs.pendingP, entry.tail.key ≠ key)
    (length : blocks.length = blockCount (U := U) (δ := δ) key) :
    materializedDS (Function.update pool key blocks)
      (synthesisGhostState input key gs (d2sSynthesisState (U := U)
        (blocks.getD 0 (Vector.replicate (SpongeSize.R U) (0 : U))) cap)) =
      synthesisNativeState input (materializedDS pool gs) blocks cap := by
  have old := materializedCache_update_of_absent pool key blocks gs.pendingP absent
  have newTail := materializedTail_ofCount (Function.update pool key blocks) key blocks
    (Function.update_self _ _ _) length
  cases tailCase : ghostTailOfCount? key 1 (blockCount (U := U) (δ := δ) key - 1) with
  | none =>
    simp only [tailCase, Option.map_none] at newTail
    simp only [synthesisGhostState, synthesisNativeState, materializedDS, tailCase,
      ← newTail, old]
  | some tail =>
    simp only [tailCase, Option.map_some] at newTail
    simp only [synthesisGhostState, synthesisNativeState, materializedDS, tailCase,
      ← newTail, materializedCache, List.map_append, List.map_cons, List.map_nil]
    congr 1
    exact congrArg (fun entries => entries ++ [⟨d2sSynthesisState (U := U)
      (blocks.getD 0 (Vector.replicate (SpongeSize.R U) (0 : U))) cap,
      materializedTail (Function.update pool key blocks) tail⟩]) old

omit [∀ i, VCVCompatible (pSpec.Message i)] [LawfulTraceNablaImpl T_H T_P StmtIn U] in
lemma observedKeyCache_update [DecidableEq Key] (pool : Pool) (keys : List Key)
    (key : Key) (blocks : List (Vector U (SpongeSize.R U))) :
    observedKeyCache (Function.update pool key blocks) (keys ++ [key]) =
      (observedKeyCache pool keys).cacheQuery key
        (BlockPool.blocksToVerifierMessage (U := U) key.1 blocks) := by
  apply QueryCache.ext
  intro other
  by_cases hit : other = key
  · subst other
    erw [QueryCache.cacheQuery_self]
    simp [observedKeyCache, QueryCache.ofFn]
  · erw [QueryCache.cacheQuery_of_ne _ _ hit]
    simp [observedKeyCache, QueryCache.ofFn, hit]

omit [∀ i, VCVCompatible (pSpec.Message i)] in
lemma rebuiltLog_pool_congr (pool pool' : Pool) (s : GS)
    (same : ∀ key ∈ s.loggedKeys, pool key = pool' key) :
    ghostLogRebuild pool s.log = ghostLogRebuild pool' s.log := by
  apply List.map_congr_left
  rintro ⟨phase, entry⟩ hentry
  cases entry with
  | inl ambient => rfl
  | inr key =>
    have logged : key ∈ s.loggedKeys := by
      exact List.mem_filterMap.mpr ⟨(phase, .inr key), hentry, rfl⟩
    simp only [same key logged]

omit [∀ i, VCVCompatible (pSpec.Message i)] in
lemma rebuiltLog_update_of_fresh [DecidableEq Key] (pool : Pool) (s : GS)
    (key : Key) (blocks : List (Vector U (SpongeSize.R U))) (fresh : key ∉ s.loggedKeys) :
    ghostLogRebuild (Function.update pool key blocks) s.log = ghostLogRebuild pool s.log := by
  apply rebuiltLog_pool_congr
  intro other logged
  have neq : other ≠ key := by intro equal; exact fresh (equal ▸ logged)
  exact Function.update_of_ne neq _ _

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Full-state synthesis readout: observed answers at other keys are unchanged, and the new
answer is the readback of the blocks stored in the native tail. -/
lemma readout_synthesis [DecidableEq Key] (s : GS) (gs : GDS)
    (input : CanonicalSpongeState U) (key : Key) (blocks : List (Vector U (SpongeSize.R U)))
    (cap : Vector U (SpongeSize.C U))
    (fresh : key ∉ s.loggedKeys)
    (absent : ∀ entry ∈ gs.pendingP, entry.tail.key ≠ key)
    (length : blocks.length = blockCount (U := U) (δ := δ) key) :
    let answer := d2sSynthesisState (U := U)
      (blocks.getD 0 (Vector.replicate (SpongeSize.R U) (0 : U))) cap
    let next : GS := {s.logKey key with
      ds := some (synthesisGhostState input key gs answer)
      pool := Function.update s.pool key blocks}
    readout next next.pool =
      (⟨some (synthesisNativeState input (materializedDS s.pool gs) blocks cap, ⟨⟩),
        (observedKeyCache s.pool s.loggedKeys).cacheQuery key
          (BlockPool.blocksToVerifierMessage (U := U) key.1 blocks),
        ghostLogRebuild s.pool s.log ++
          [(s.phase, (⟨.inr key, BlockPool.blocksToVerifierMessage (U := U) key.1 blocks⟩ :
            Sigma (oSpec + GSpec)))], s.phase⟩ : CS) := by
  have hds := materializedDS_synthesis s.pool gs input key blocks cap absent length
  have cache := observedKeyCache_update s.pool s.loggedKeys key blocks
  have keys : (s.logKey key).loggedKeys = s.loggedKeys ++ [key] := by
    simp [GhostState.loggedKeys, GhostState.logKey]
  have logs : ghostLogRebuild (Function.update s.pool key blocks) (s.logKey key).log =
      ghostLogRebuild s.pool s.log ++
        [(s.phase, (⟨.inr key, BlockPool.blocksToVerifierMessage (U := U) key.1 blocks⟩ :
          Sigma (oSpec + GSpec)))] := by
    change ghostLogRebuild (Function.update s.pool key blocks)
      (s.log ++ [(s.phase, .inr key)]) = _
    rw [ghostLogRebuild, List.map_append]
    change ghostLogRebuild (Function.update s.pool key blocks) s.log ++ _ = _
    rw [rebuiltLog_update_of_fresh s.pool s key blocks fresh]
    simp
  dsimp only
  change (⟨some (materializedDS (Function.update s.pool key blocks)
      (synthesisGhostState input key gs _), ⟨⟩),
    observedKeyCache (Function.update s.pool key blocks) (s.logKey key).loggedKeys,
    ghostLogRebuild (Function.update s.pool key blocks) (s.logKey key).log, s.phase⟩ : CS) = _
  rw [hds, keys, cache, logs]

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Completion followed by readout is the completion kernel. -/
lemma completionReadout_eq_completionKernel (s : GS) :
    completionReadout s = (fun t => readout t t.pool) <$>
      GhostCompletion.completionKernel s := by
  simp [completionReadout, GhostCompletion.completionKernel, map_eq_bind_pure_comp,
    bind_assoc, readout, GhostState.loggedKeys]

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- The readout is bad exactly when the ghost is bad, whatever the pool. -/
theorem canonicalBad_readout (s : GS) (pool : Pool) :
    canonicalBad (readout s pool) ↔ ghostBad s := by
  cases live : s.ds <;> simp [canonicalBad, readout, live, ghostBad,
    DuplexSpongeFS.KeyLemma.Hyb0Hyb1.badOfOptionTrace, materializedDS]

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- A phase flip changes only the phase; the source tags of the log are kept. -/
theorem readout_flip (s : GS) (pool : Pool) :
    readout {s with phase := .verifier} pool = flip (readout s pool) := rfl

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- The completion kernel commutes with the phase flip. -/
theorem completionReadout_flip (s : GS) :
    completionReadout {s with phase := .verifier} = flip <$> completionReadout s := by
  simp only [completionReadout, GhostState.loggedKeys, readout_flip,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Every output of the completion kernel is bad exactly when the ghost is bad. -/
theorem completionReadout_bad {s : GS} {t : CS}
    (ht : t ∈ support (completionReadout s)) : canonicalBad t ↔ ghostBad s := by
  simp only [completionReadout, mem_support_bind_iff] at ht
  obtain ⟨p, _, hp⟩ := ht
  have eq := (mem_support_pure_iff _ _).mp hp
  subst eq
  exact canonicalBad_readout s p.2

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Logging an already observed key keeps the cache domain and adds its answer to the log. -/
theorem readout_logKey_of_mem (s : GS) (pool : Pool) (key : Key) (mem : key ∈ s.loggedKeys) :
    readout (s.logKey key) pool =
      {readout s pool with log := (readout s pool).log ++
        [(s.phase, (⟨.inr key, BlockPool.blocksToVerifierMessage (U := U) key.1 (pool key)⟩ :
          Sigma (oSpec + GSpec)))]} := by
  have cache : observedKeyCache pool (s.loggedKeys ++ [key]) = observedKeyCache pool
    s.loggedKeys := by
    apply QueryCache.ext
    intro other
    by_cases same : other = key
    · subst other
      simp [observedKeyCache, QueryCache.ofFn_apply, mem]
    · simp [observedKeyCache, QueryCache.ofFn_apply, same]
  simpa only [readout, GhostState.logKey, GhostState.loggedKeys, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil, List.append_nil, ghostLogRebuild, List.map_append,
    List.map_cons, List.map_nil] using congrArg
      (fun c => (⟨s.ds.map (fun gs => (materializedDS pool gs, ⟨⟩)), c,
        ghostLogRebuild pool s.log ++ [(s.phase, (⟨.inr key,
          BlockPool.blocksToVerifierMessage (U := U) key.1 (pool key)⟩ : Sigma (oSpec + GSpec)))],
        s.phase⟩ : CS)) cache

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- The completion kernel maps the initial ghost state to the native initial state. -/
lemma completionReadout_init : completionReadout (ghostInit : GS) = pure init := by
  have initial : materializedDS (BlockPool.empty : Pool) (default : GDS) = default ∧
      observedKeyCache (BlockPool.empty : Pool) [] = ∅ := ⟨rfl, rfl⟩
  simpa [completionReadout, ghostInit, GhostState.loggedKeys, BlockPool.completeAll_nil,
    StateT.run_pure, readout, materializedDS, materializedCache, observedKeyCache,
    ghostLogRebuild, init] using initial

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Native
