/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostDrawComm

/-!
# Completing the ghost pool

Completing the logged keys is a kernel on the whole ghost state, and it commutes with every ghost
query.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleComp.ProgramLogic.Relational
namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1
open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack
noncomputable section
section EagerHandler

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  [DecidableEq StmtIn]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "ghostImplₗ" => ghostImpl (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

variable (oSpecImpl : QueryImpl oSpec ProbComp)

/-- **The eager ghost handler.**  `ghostImpl`, then complete every logged key in the pool. -/
def ghostEagerImpl (oSpecImpl : QueryImpl oSpec ProbComp) :
    QueryImpl (oSpec + duplexSpongeOracle StmtIn U) (StateT GhostStateₗ ProbComp) :=
  ⟨fun t => StateT.mk fun s => do
    let p ← (ghostImplₗ oSpecImpl t).run s
    let r ← (BlockPool.completeAll p.2.loggedKeys).run p.2.pool
    pure (p.1, { p.2 with pool := r.2 })⟩

local notation "ghostEagerImplₗ" => ghostEagerImpl (oSpec := oSpec) (δ := δ) (T_H := T_H)
  (T_P := T_P) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- `ghostEagerImpl` in explicit `.run` form. -/
lemma ghostEagerImpl_run (t : (oSpec + duplexSpongeOracle StmtIn U).Domain)
    (s : GhostStateₗ) :
    (ghostEagerImplₗ oSpecImpl t).run s
      = (do
          let p ← (ghostImplₗ oSpecImpl t).run s
          let r ← (BlockPool.completeAll p.2.loggedKeys).run p.2.pool
          pure (p.1, { p.2 with pool := r.2 })) := rfl

/-- **Every emitted key is fully drawn.** -/
def EagerPoolSaturated (s : GhostStateₗ) : Prop :=
  ∀ κ ∈ s.loggedKeys, blockCount (U := U) (δ := δ) κ ≤ (s.pool κ).length

end EagerHandler

namespace GhostCompletion
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS DuplexSpongeFS.Hyb0Hyb1
noncomputable section
variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, VCVCompatible (pSpec.Message i)]
local notation "GS" => GhostState oSpec StmtIn pSpec U δ T_H T_P
local notation "Key" => GKey StmtIn pSpec U δ
local notation "Pool" => BlockPool StmtIn pSpec U δ

variable {γ : Type} [MeasurableSpace γ]

/-- Complete the logged keys of a ghost state, keeping its cache, traces, logs and phase. -/
def completionKernel (s : GS) : ProbComp GS := do
  let p ← (BlockPool.completeAll s.loggedKeys).run s.pool
  pure { s with pool := p.2 }

lemma ghost_log_prefix (impl : QueryImpl oSpec ProbComp)
    (q : (oSpec + duplexSpongeOracle StmtIn U).Domain) (s : GS)
    {z : (oSpec + duplexSpongeOracle StmtIn U).Range q × GS}
    (hz : z ∈ support ((ghostImpl impl q).run s)) : s.log <+: z.2.log := by
  classical
  rcases q with qa | qd
  · rw [ghostImpl_ambient] at hz
    obtain ⟨answer, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have heq := (mem_support_pure_iff _ _).mp hz
    subst heq
    split
    · exact List.prefix_append _ _
    · rfl
  · cases hds : s.ds with
    | none =>
      rw [ghostImpl_dsSlot_abort impl s qd hds, mem_support_pure_iff] at hz
      subst hz
      rfl
    | some st =>
      rw [ghostImpl_dsSlot impl st s qd hds] at hz
      rcases qd with x | input | output
      all_goals
        simp only [ghostDSStep, ghostHash, ghostPermInv, ghostForward, ghostNoResult,
          ghostBacktrackSome, ghostPop, ghostSynthesis] at hz
        repeat' first
          | solve | simp [GhostState.setDS, GhostState.abort, GhostState.logKey,
              ] at hz ⊢
          | split at hz
        all_goals aesop (add simp [GhostState.setDS, GhostState.abort, GhostState.logKey,
          List.prefix_append])

lemma loggedKeys_mono (impl : QueryImpl oSpec ProbComp)
    (q : (oSpec + duplexSpongeOracle StmtIn U).Domain) (s : GS)
    {z : (oSpec + duplexSpongeOracle StmtIn U).Range q × GS}
    (hz : z ∈ support ((ghostImpl impl q).run s)) : s.loggedKeys ⊆ z.2.loggedKeys := by
  obtain ⟨later, hlog⟩ := ghost_log_prefix impl q s hz
  change s.log.filterMap _ ⊆ z.2.log.filterMap _
  rw [← hlog, List.filterMap_append]
  exact List.subset_append_left _ _

omit [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Completing a key that a later completion list also completes is absorbed by it. -/
lemma extend_complete_absorbed (κ : Key) (keys : List Key) (hk : κ ∈ keys)
    (pool : Pool) (Φ : Pool → ProbComp γ) :
    𝒟[(BlockPool.extend κ (blockCount (U := U) (δ := δ) κ)).run pool >>= fun r =>
      (BlockPool.completeAll keys).run r.2 >>= fun p => Φ p.2] =
    𝒟[(BlockPool.completeAll keys).run pool >>= fun p => Φ p.2] := by
  rw [BlockPool.evalDist_extend_completeAll_swap]
  apply evalDist_bind_congr_of_support
  intro p hp
  rw [BlockPool.extend_of_le _ _ _ (BlockPool.completeAll_run_saturates keys pool hp hk), pure_bind]

omit [∀ i, VCVCompatible (pSpec.Message i)] in
lemma complete_subset_absorbed (old keys : List Key) (hsub : old ⊆ keys)
    (pool : Pool) (Φ : Pool → ProbComp γ) :
    𝒟[(BlockPool.completeAll old).run pool >>= fun r =>
      (BlockPool.completeAll keys).run r.2 >>= fun p => Φ p.2] =
    𝒟[(BlockPool.completeAll keys).run pool >>= fun p => Φ p.2] := by
  induction old generalizing pool with
  | nil => simp only [BlockPool.completeAll_nil, StateT.run_pure, pure_bind]
  | cons κ old ih =>
    rw [BlockPool.completeAll_cons_extend, StateT.run_bind, bind_assoc]
    refine Eq.trans (evalDist_bind_congr _ _ _ fun p => ih (fun k hk => hsub (by simp [hk])) p.2) ?_
    exact extend_complete_absorbed κ keys (hsub (by simp)) pool Φ

omit [VCVCompatible StmtIn] [LawfulTraceNablaImpl T_H T_P StmtIn U] in
lemma complete_ghost_comm [DecidableEq U] [DecidableEq StmtIn]
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (impl : QueryImpl oSpec ProbComp) (keys : List Key)
    (q : (oSpec + duplexSpongeOracle StmtIn U).Domain) (s : GS)
    (C : (oSpec + duplexSpongeOracle StmtIn U).Range q × GS → ProbComp γ) :
    𝒟[(BlockPool.completeAll keys).run s.pool >>= fun r =>
      (ghostImpl impl q).run { s with pool := r.2 } >>= C] =
    𝒟[(ghostImpl impl q).run s >>= fun p =>
      (BlockPool.completeAll keys).run p.2.pool >>= fun r => C (p.1, { p.2 with pool :=
        r.2 })] := by
  induction keys generalizing s with
  | nil => simp only [BlockPool.completeAll_nil, StateT.run_pure, pure_bind]
  | cons κ keys ih =>
    simp only [BlockPool.completeAll_cons_extend, StateT.run_bind, bind_assoc]
    refine Eq.trans (evalDist_bind_congr _ _ _ fun p => ih { s with pool := p.2 }) ?_
    simpa only [bind_assoc] using
      poolCommutesAt_bind (poolCommutes_ghostImpl impl q κ _ s)
        (fun p => (BlockPool.completeAll keys).run p.2.pool >>= fun r =>
          C (p.1, { p.2 with pool := r.2 }))

/-- Completion followed by an eager step equals a ghost step followed by completion, as a
joint law of answer and full state. -/
lemma completion_intertwine (impl : QueryImpl oSpec ProbComp)
    (q : (oSpec + duplexSpongeOracle StmtIn U).Domain) (s : GS) :
    (letI : MeasurableSpace ((oSpec + duplexSpongeOracle StmtIn U).Range q × GS) := ⊤;
      𝒟[(ghostImpl impl q).run s >>= fun p => completionKernel p.2 >>= fun t => pure (p.1, t)] =
        𝒟[completionKernel s >>= fun t => (ghostEagerImpl impl q).run t]) := by
  let : MeasurableSpace ((oSpec + duplexSpongeOracle StmtIn U).Range q × GS) := ⊤
  simp only [completionKernel, ghostEagerImpl_run, bind_assoc, pure_bind]
  symm
  refine Eq.trans (complete_ghost_comm impl s.loggedKeys q s
    (fun p => (BlockPool.completeAll p.2.loggedKeys).run p.2.pool >>= fun r =>
      pure (p.1, { p.2 with pool := r.2 }))) ?_
  apply evalDist_bind_congr_of_support
  intro p hp
  exact complete_subset_absorbed s.loggedKeys p.2.loggedKeys (loggedKeys_mono impl q s hp)
    p.2.pool (fun pool => pure (p.1, { p.2 with pool := pool }))

end
end GhostCompletion

section SynNF

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  [DecidableEq StmtIn]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

-- `show` is used to change a goal to the definitionally equal unfolding of a record update or of
-- `BlockPool.draw`; that is what it is for here.

local instance instSampleableUGhostCompletion : SampleableType U := (SampleableType.ofFintype _)

local notation "GhostStateᵦ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "GhostDSᵦ" => GhostDS StmtIn pSpec U δ T_H T_P

local notation "BlockPoolᵦ" => BlockPool StmtIn pSpec U δ

local notation "GKeyᵦ" => GKey StmtIn pSpec U δ

local notation "ghostEagerImplᵦ" => ghostEagerImpl (oSpec := oSpec) (δ := δ) (T_H := T_H)
  (T_P := T_P) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

local notation "gKeyOfᵦ" => DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey (δ := δ)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

variable (oSpecImpl : QueryImpl oSpec ProbComp)

/-! ## The ghost's synthesis step -/

/-- The synthesized state the ghost returns: block `0` of the key as the rate segment, and one
fresh capacity. -/
def ghostSynAns (cs : List (Vector U (SpongeSize.R U))) (cap : Vector U (SpongeSize.C U)) :
    CanonicalSpongeState U :=
  d2sSynthesisState (U := U) (cs.getD 0 (Vector.replicate (SpongeSize.R U) (0 : U))) cap

/-- The ghost's state after a synthesis from a key with an empty pool: the key is logged, its
blocks `ds` are in the pool, and blocks `1 …` are stashed by reference. -/
def ghostSynStateAt (sIn : CanonicalSpongeState U) (κ : GKeyᵦ) (gs : GhostDSᵦ)
    (s₂ : GhostStateᵦ) (sOut : CanonicalSpongeState U)
    (ds : List (Vector U (SpongeSize.R U))) : GhostStateᵦ :=
  { s₂.logKey κ with
    pool := Function.update s₂.pool κ ds
    ds := some
      { gs with
        trace := gs.trace ++ [⟨dsPermQuery sIn, sOut⟩]
        pendingP :=
          match ghostTailOfCount? κ 1 (blockCount (U := U) (δ := δ) κ - 1) with
          | none => gs.pendingP
          | some tail => gs.pendingP ++ [⟨sOut, tail⟩]
        trΔ := { gs.trΔ with p := TraceTableOps.insert gs.trΔ.p sIn sOut }
        h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm gs.h_inv sIn sOut } }

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Installing a pool and a `D2SQuery` state does not change which keys have been logged. -/
theorem loggedKeys_synState (s₂ : GhostStateᵦ) (κ : GKeyᵦ) (p : BlockPoolᵦ)
    (d : Option GhostDSᵦ) :
    ({ s₂.logKey κ with pool := p, ds := d } : GhostStateᵦ).loggedKeys
      = s₂.loggedKeys ++ [κ] :=
  loggedKeys_logKey s₂ κ

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **The eager ghost's step at a synthesis from an undrawn key** is `L_V(i)` fresh blocks
followed by one fresh capacity. -/
theorem evalDist_ghostEagerImpl_run_synthesis (sIn : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (gs : GhostDSᵦ) (s₂ : GhostStateᵦ) (hgs : s₂.ds = some gs)
    (hpopG : popGhostTailByInput gs.pendingP sIn = none)
    (hbtG : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      gs.trace gs.trΔ gs.h_inv sIn (gs.trace.length + 1) = .some out)
    (himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (hinluG : TraceTableOps.inlu gs.trΔ.p sIn = none)
    (hsat : EagerPoolSaturated s₂) (hempty : s₂.pool (gKeyOfᵦ out) = [])
    (hL : blockCount (U := U) (δ := δ) (gKeyOfᵦ out) ≠ 0) :
    (letI : MeasurableSpace (CanonicalSpongeState U × GhostStateᵦ) := ⊤;
    letI : MeasurableSpace ((oSpec + duplexSpongeOracle StmtIn U).Range
      (Sum.inr (dsPermQuery sIn)) × GhostStateᵦ) := ⊤;
    𝒟[(ghostEagerImplᵦ oSpecImpl (Sum.inr (dsPermQuery sIn))).run s₂]
      = 𝒟[freshList (Vector U (SpongeSize.R U)) (blockCount (U := U) (δ := δ) (gKeyOfᵦ out))
            >>= fun ds => freshCapacity (U := U) >>= fun cap =>
              pure (ghostSynAns ds cap,
                ghostSynStateAt sIn (gKeyOfᵦ out) gs s₂ (ghostSynAns ds cap) ds)]) := by
  let : MeasurableSpace (CanonicalSpongeState U × GhostStateᵦ) := ⊤
  let : MeasurableSpace ((oSpec + duplexSpongeOracle StmtIn U).Range
      (Sum.inr (dsPermQuery sIn)) × GhostStateᵦ) := ⊤
  let κ := gKeyOfᵦ out
  let keys := s₂.loggedKeys ++ [κ]
  change blockCount κ ≠ 0 at hL
  -- (1) The raw shape: one block, one capacity, then completion of the logged keys.
  have emitted (pool : BlockPoolᵦ) :
      (ghostImpl oSpecImpl (.inr (dsPermQuery sIn))).run {s₂ with pool := pool} =
        ghostSynthesis sIn κ gs ({s₂ with pool := pool}.logKey κ) :=
    ghostImpl_perm_some_miss oSpecImpl gs _ sIn out hgs hpopG hbtG himg hinluG
  have hkeys {z} (hz : z ∈ support
      ((ghostImpl oSpecImpl (.inr (dsPermQuery sIn))).run s₂)) :
      z.2.loggedKeys = keys := by
    have he := emitted s₂.pool
    rw [he, ghostSynthesis_of_blockCount_pos gs _ sIn κ hL] at hz
    obtain ⟨bp, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨cap, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [mem_support_pure_iff] at hz
    subst z
    exact loggedKeys_synState s₂ κ _ _
  -- (2) Move that completion first, so the key materializes before its reserved read.
  calc
    _ = 𝒟[(BlockPool.completeAll keys).run s₂.pool >>= fun p =>
        (ghostImpl oSpecImpl (.inr (dsPermQuery sIn))).run {s₂ with pool := p.2}] := by
      have hc := GhostCompletion.complete_ghost_comm oSpecImpl keys
        (.inr (dsPermQuery sIn)) s₂ (fun z => pure z)
      simp only [bind_pure] at hc
      rw [hc, ghostEagerImpl_run]
      change 𝒟[(ghostImpl oSpecImpl (.inr (dsPermQuery sIn))).run s₂ >>= _] = _
      apply evalDist_bind_congr_of_support
      intro z hz
      rw [hkeys hz]
    -- (3) Shared completion commutation handles the independent draws. Padding is read once.
    _ = _ := by
      rw [completeAll_run_append_of_saturated _ _ _ hsat,
        BlockPool.materialize_run, hempty]
      simp only [List.length_nil, Nat.sub_zero, List.nil_append, bind_assoc, pure_bind]
      apply evalDist_bind_congr_of_support
      intro bs hbs
      have hlen := length_of_mem_support_freshList _ _ hbs
      rw [emitted, ghostSynthesis_of_blockCount_pos gs _ sIn κ hL,
        BlockPool.draw_of_drawn κ 0 _ (b := bs.getD 0
          (Vector.replicate (SpongeSize.R U) (0 : U))) (by
            simp only [BlockPool.drawn, pool_logKey, Function.update_self]
            have hb : 0 < bs.length := by change bs.length = blockCount κ at hlen; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
            rfl)]
      simp only [pure_bind]
      apply evalDist_bind_congr
      intro cap
      simp only [ghostSynStateAt, ghostSynAns, GhostState.logKey]
      cases ht : ghostTailOfCount? κ 1 (blockCount κ - 1) <;>
        simp only [← show gKeyOfᵦ out = κ from rfl]

end SynNF

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
