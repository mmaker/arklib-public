/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostInvariant
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.EagerChunkLaw

/-!
# Early pool extension commutes with the ghost

A keyed `BlockPool` extension commutes in distribution with every ghost query and with a final
completion, and blocks past a key's budget do not change its read-out.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS

noncomputable section

/-! ## 1. Commutation laws for the block pool

An extension of a key may be moved past a draw at any key and past a whole
`BlockPool.completeAll`. -/

section PoolComm

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : ℕ}
  [DecidableEq (GKey StmtIn pSpec U δ)] {γ : Type}
  [MeasurableSpace γ]

namespace BlockPool

/-- `draw` in explicit `run` form: one `extend`, then a total read-out. -/
lemma draw_run_eq (κ : GKey StmtIn pSpec U δ) (j : ℕ)
    (pool : BlockPool StmtIn pSpec U δ) :
    (draw κ j).run pool
      = (extend κ (j + 1)).run pool >>= fun q =>
          pure (q.1.getD j (Vector.replicate (SpongeSize.R U) (0 : U)), q.2) := by
  rw [draw_eq, StateT.run_bind]
  simp only [StateT.run_pure]

/-- **Composition of `extend`s at one key**, in `.run`-applied bind form. -/
lemma extend_run_bind_extend_run
    (κ : GKey StmtIn pSpec U δ) (m m' : ℕ)
    (pool : BlockPool StmtIn pSpec U δ) :
    ((extend κ m).run pool >>= fun r => (extend κ m').run r.2)
      = (extend κ (max m m')).run pool := by
  rw [← extend_bind_extend κ m m', StateT.run_bind]

/-- **Early-draw commutation in the pool.**  A keyed extension may be moved past a keyed draw,
at any pair of keys and any index. -/
theorem evalDist_extend_draw_run_comm
    (κ κ' : GKey StmtIn pSpec U δ) (m j : ℕ)
    (pool : BlockPool StmtIn pSpec U δ)
    (Φ : Vector U (SpongeSize.R U) →
      BlockPool StmtIn pSpec U δ → ProbComp γ) :
    𝒟[(extend κ m).run pool >>= fun r => (draw κ' j).run r.2 >>= fun bp => Φ bp.1 bp.2]
      = 𝒟[(draw κ' j).run pool >>= fun bp => (extend κ m).run bp.2 >>= fun r => Φ bp.1 r.2] := by
  classical
  simp only [draw_run_eq, bind_assoc, pure_bind]
  by_cases hκ : κ = κ'
  · subst hκ
    -- Same key: both orders collapse to a single `extend`, and the block delivered is the same.
    rw [← bind_assoc, extend_run_bind_extend_run]
    have hRblock : 𝒟[(extend κ (j + 1)).run pool >>= fun q => (extend κ m).run q.2 >>= fun r =>
          Φ (q.1.getD j (Vector.replicate (SpongeSize.R U) (0 : U))) r.2]
        = 𝒟[(extend κ (j + 1)).run pool >>= fun q => (extend κ m).run q.2 >>= fun r =>
          Φ (r.1.getD j (Vector.replicate (SpongeSize.R U) (0 : U))) r.2] := by
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun q hq => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun r hr => ?_
      have hqlen : q.1.length = max (j + 1) (pool κ).length := extend_run_length hq
      obtain ⟨cs, -, hr1, -⟩ := extend_run_structure hr
      have hq2 : q.2 κ = q.1 := extend_run_apply_self hq
      have hrq : r.1 = q.1 ++ cs := by rw [hr1, hq2]
      rw [hrq, List.getD_append _ _ _ _ (by omega)]
    rw [hRblock, ← bind_assoc, extend_run_bind_extend_run, Nat.max_comm]
  · exact evalDist_extend_run_swap hκ m (j + 1) pool
      (fun _ l q => Φ (l.getD j (Vector.replicate (SpongeSize.R U) (0 : U))) q)

/-! ### Pushing an extension past a completion -/

/-- `completeAll` on a cons, with the discarded verifier message peeled off. -/
lemma completeAll_cons_extend
    (κ : GKey StmtIn pSpec U δ)
    (ks : List (GKey StmtIn pSpec U δ)) :
    completeAll (κ :: ks)
      = (do let _ ← extend κ (blockCount (U := U) (δ := δ) κ); completeAll ks) := by
  rw [completeAll_cons, materialize_bind_eq_extend_bind]

/-- Materializing never shrinks, reorders or rewrites a key's drawn prefix. -/
lemma materialize_run_isPrefix
    {κ : GKey StmtIn pSpec U δ}
    {pool : BlockPool StmtIn pSpec U δ}
    {p : Vector U (verifierMessageSize (pSpec := pSpec) κ.1) ×
      BlockPool StmtIn pSpec U δ}
    (hp : p ∈ support ((materialize κ).run pool))
    (κ' : GKey StmtIn pSpec U δ) :
    pool κ' <+: p.2 κ' := by
  rw [materialize_eq, StateT.run_bind] at hp
  obtain ⟨q, hq, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  simp only [StateT.run_pure, mem_support_pure_iff] at hp
  subst hp
  exact extend_run_isPrefix hq κ'

/-- Completing keys never shrinks, reorders or rewrites any key's drawn prefix. -/
lemma completeAll_run_isPrefix :
    ∀ (keys : List (GKey StmtIn pSpec U δ))
      (pool : BlockPool StmtIn pSpec U δ)
      {p : PUnit × BlockPool StmtIn pSpec U δ},
      p ∈ support ((completeAll keys).run pool) →
      ∀ κ', pool κ' <+: p.2 κ'
  | [], pool, p, hp, κ' => by
      simp only [completeAll_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      rw [hp]
  | k :: ks, pool, p, hp, κ' => by
      rw [completeAll_cons, StateT.run_bind] at hp
      obtain ⟨q, hq, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
      exact (materialize_run_isPrefix hq κ').trans
        (completeAll_run_isPrefix ks q.2 hp κ')

/-- **Completion saturates.**  After `completeAll keys` every listed key holds at least its
`L_V(i)` rate blocks. -/
lemma completeAll_run_saturates :
    ∀ (keys : List (GKey StmtIn pSpec U δ))
      (pool : BlockPool StmtIn pSpec U δ)
      {p : PUnit × BlockPool StmtIn pSpec U δ},
      p ∈ support ((completeAll keys).run pool) →
      ∀ {κ}, κ ∈ keys → blockCount (U := U) (δ := δ) κ ≤ (p.2 κ).length
  | [], _, _, _, _, hκ => absurd hκ (by simp)
  | k :: ks, pool, p, hp, κ, hκ => by
      rw [completeAll_cons, StateT.run_bind] at hp
      obtain ⟨q, hq, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
      rcases List.mem_cons.mp hκ with rfl | hmem
      · have h1 : (q.2 κ).length = max (blockCount (U := U) (δ := δ) κ) (pool κ).length :=
          materialize_run_length hq
        have h2 : q.2 κ <+: p.2 κ := completeAll_run_isPrefix ks q.2 hp κ
        have := h2.length_le
        omega
      · exact completeAll_run_saturates ks q.2 hp hmem

/-- **Push-to-end.**  A keyed extension may be moved past a whole `completeAll`, whatever the
number of blocks it draws. -/
theorem evalDist_extend_completeAll_swap
    (κ : GKey StmtIn pSpec U δ) (m : ℕ) :
    ∀ (keys : List (GKey StmtIn pSpec U δ))
      (pool : BlockPool StmtIn pSpec U δ)
      (Φ : BlockPool StmtIn pSpec U δ → ProbComp γ),
      𝒟[(extend κ m).run pool >>= fun r => (completeAll keys).run r.2 >>= fun p => Φ p.2]
        = 𝒟[(completeAll keys).run pool >>= fun p =>
            (extend κ m).run p.2 >>= fun r => Φ r.2] := by
  classical
  intro keys
  induction keys with
  | nil =>
      intro pool Φ
      simp only [completeAll_nil, StateT.run_pure, pure_bind]
  | cons k ks ih =>
      intro pool Φ
      simp only [completeAll_cons_extend, StateT.run_bind, bind_assoc]
      by_cases hk : k = κ
      · subst hk
        rw [← bind_assoc, extend_run_bind_extend_run]
        have hswap := evalDist_bind_congr
          ((extend k (blockCount (U := U) (δ := δ) k)).run pool) _ _
          (fun e => (ih e.2 Φ).symm)
        rw [hswap]
        conv_rhs =>
          arg 1
          rw [← bind_assoc, ← bind_assoc, extend_run_bind_extend_run, bind_assoc]
        rw [Nat.max_comm]
      · rw [evalDist_extend_run_swap (fun h => hk h.symm) m
          (blockCount (U := U) (δ := δ) k) pool
          (fun _ _ q => (completeAll ks).run q >>= fun p => Φ p.2)]
        exact evalDist_bind_congr _ _ _ (fun e => ih e.2 Φ)

omit [VCVCompatible U] [HasProverMessageSize pSpec] in
/-- **`g(κ)` ignores blocks past the key's budget.**  Once a key holds enough blocks to cover
its verifier message, appending more of them does not change the read-out. -/
lemma blocksToVerifierMessage_append (i : pSpec.ChallengeIdx)
    (bs cs : List (Vector U (SpongeSize.R U)))
    (h : verifierMessageSize (pSpec := pSpec) i ≤ bs.length * (SpongeSize.R U)) :
    blocksToVerifierMessage (U := U) i (bs ++ cs) = blocksToVerifierMessage (U := U) i bs := by
  rw [blocksToVerifierMessage, blocksToVerifierMessage, blockUnits_append]
  exact padTake_append_of_le _ _ _ _ (by rw [length_blockUnits]; exact h)

end BlockPool

end PoolComm

/-! ## 2. Early-draw commutation for the ghost handler

`PoolCommutesAt F κ m s` says that a keyed extension before the state transformer `F` has the same
joint law as the same extension after it. -/

section GhostComm

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [DecidableEq StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "BlockPoolₗ" => BlockPool StmtIn pSpec U δ

local notation "GKeyₗ" => GKey StmtIn pSpec U δ

section Predicates

variable {α β : Type}

/-- **Early-extension commutation at one state.**  Topping key `κ` up to `m` blocks before
running `F` has the same joint (answer, next state) law as doing it afterwards (compared under
the discrete σ-algebra). -/
def PoolCommutesAt (F : GhostStateₗ → ProbComp (α × GhostStateₗ))
    (κ : GKeyₗ) (m : ℕ) (s : GhostStateₗ) : Prop :=
  letI : MeasurableSpace (α × GhostStateₗ) := ⊤
  𝒟[(BlockPool.extend κ m).run s.pool >>= fun r => F { s with pool := r.2 }]
    = 𝒟[F s >>= fun p => (BlockPool.extend κ m).run p.2.pool >>= fun r =>
        pure (p.1, { p.2 with pool := r.2 })]

/-- `PoolCommutesAt` at every key, target and state. -/
def PoolCommutes (F : GhostStateₗ → ProbComp (α × GhostStateₗ)) : Prop :=
  ∀ (κ : GKeyₗ) (m : ℕ) (s : GhostStateₗ), PoolCommutesAt F κ m s

/-- **The pool shape of a ghost face**, uniformly in the incoming pool: the face either leaves
the pool alone, or performs exactly one keyed draw at the head and installs the resulting pool. -/
def GhostFaceShape (F : GhostStateₗ → ProbComp (α × GhostStateₗ)) (s : GhostStateₗ) : Prop :=
  (∃ (β : Type) (base : ProbComp β) (ans : β → α) (nxt : β → GhostStateₗ),
      ∀ q : BlockPoolₗ, F { s with pool := q }
        = base >>= fun x => pure (ans x, { nxt x with pool := q }))
    ∨ (∃ (β : Type) (κ' : GKeyₗ) (j : ℕ) (base : ProbComp β)
          (ans : Vector U (SpongeSize.R U) → β → α)
          (nxt : Vector U (SpongeSize.R U) → β → GhostStateₗ),
      ∀ q : BlockPoolₗ, F { s with pool := q }
        = (BlockPool.draw κ' j).run q >>= fun bp =>
            base >>= fun x => pure (ans bp.1 x, { nxt bp.1 x with pool := bp.2 }))

omit [∀ i, DecidableEq (pSpec.Message i)] [∀ i, Fintype (pSpec.Message i)] in
/-- A handler that leaves the pool alone has the pool-free face shape. -/
lemma GhostFaceShape.of_pool_independent
    {F : GhostStateₗ → ProbComp (α × GhostStateₗ)} {s : GhostStateₗ}
    (h : ∀ q, F { s with pool := q } = F s >>= fun z => pure (z.1, { z.2 with pool := q })) :
    GhostFaceShape F s :=
  Or.inl ⟨_, F s, Prod.fst, Prod.snd, h⟩

omit [∀ i, DecidableEq (pSpec.Message i)] [∀ i, Fintype (pSpec.Message i)] in
/-- **`PoolCommutesAt` in continuation form**: the identity survives binding any continuation. -/
lemma poolCommutesAt_bind {F : GhostStateₗ → ProbComp (α × GhostStateₗ)}
    {κ : GKeyₗ} {m : ℕ} {s : GhostStateₗ} (h : PoolCommutesAt F κ m s)
    {ω : Type} [MeasurableSpace ω] (C : α × GhostStateₗ → ProbComp ω) :
    𝒟[(BlockPool.extend κ m).run s.pool >>= fun r => F { s with pool := r.2 } >>= C]
      = 𝒟[F s >>= fun p => (BlockPool.extend κ m).run p.2.pool >>= fun r =>
          C (p.1, { p.2 with pool := r.2 })] := by
  simpa only [bind_assoc, pure_bind] using ((evalDistEq_iff_evalDist_eq.mpr
    h).bind_left C).evalDist_eq

/-! ### From the face shape to the two laws -/

omit [∀ i, DecidableEq (pSpec.Message i)] [∀ i, Fintype (pSpec.Message i)] in
/-- **Every face commutes with an early extension.** -/
theorem poolCommutesAt_of_shape {F : GhostStateₗ → ProbComp (α × GhostStateₗ)}
    {s : GhostStateₗ} (h : GhostFaceShape F s) (κ : GKeyₗ) (m : ℕ) :
    PoolCommutesAt F κ m s := by
  let : MeasurableSpace (α × GhostStateₗ) := ⊤
  rcases h with ⟨β, base, ans, nxt, hF⟩ | ⟨β, κ', j, base, ans, nxt, hF⟩
  · change 𝒟[(BlockPool.extend κ m).run s.pool >>= fun r => F { s with pool := r.2 }] = _
    simp only [hF, bind_assoc, pure_bind]
    exact OracleComp.evalDist_bind_bind_swap _ _ _
  · change 𝒟[(BlockPool.extend κ m).run s.pool >>= fun r => F { s with pool := r.2 }] = _
    simp only [hF, bind_assoc, pure_bind]
    rw [BlockPool.evalDist_extend_draw_run_comm (γ := α × GhostStateₗ) κ κ' m j s.pool
      (fun b q => base >>= fun x => pure (ans b x, { nxt b x with pool := q }))]
    exact evalDist_bind_congr _ _ _ fun bp => OracleComp.evalDist_bind_bind_swap _ _ _

end Predicates

/-! ### The face-by-face shape analysis

Only the cache pop and the synthesis miss touch the pool, each with one keyed draw at the head. -/

section FaceShape

variable (oSpecImpl : QueryImpl oSpec ProbComp)

local notation "ghostImplₗ" => ghostImpl (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

local notation "GhostDSₗ" => GhostDS StmtIn pSpec U δ T_H T_P

local notation "GhostTailₗ" => GhostTail StmtIn pSpec U δ

local notation "GhostCacheEntryₗ" =>
  GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)

/-- Abbreviation for the `gᵢ`-key a `BackTrack` output names (`backtrackOutputGKey`). -/
private abbrev bkey
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) : GKeyₗ :=
  DuplexSpongeFS.Hyb0Hyb1.backtrackOutputGKey
    (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out

/-- The `D2SQuery` state `ghostSynthesis` installs (at `L_V(i) > 0`), as a function of the block
it drew and the fresh capacity it sampled. -/
private def synthNextDS (st : GhostDSₗ) (sIn : CanonicalSpongeState U) (κ : GKeyₗ)
    (b : Vector U (SpongeSize.R U)) (cap : Vector U (SpongeSize.C U)) : GhostDSₗ :=
  let sOut : CanonicalSpongeState U := d2sSynthesisState (U := U) b cap
  { st with
    trace := st.trace ++ [⟨dsPermQuery sIn, sOut⟩]
    pendingP :=
      match ghostTailOfCount? κ 1 (blockCount (U := U) (δ := δ) κ - 1) with
      | none => st.pendingP
      | some tl => st.pendingP ++ [⟨sOut, tl⟩]
    trΔ := { st.trΔ with p := TraceTableOps.insert st.trΔ.p sIn sOut }
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm st.h_inv sIn sOut }

/-- The `D2SQuery` state `ghostPop` installs, as a function of the block it drew and the fresh
capacity it sampled. -/
private def popNextDS (st : GhostDSₗ) (sIn : CanonicalSpongeState U)
    (tail : GhostTailₗ) (cacheTail : List GhostCacheEntryₗ)
    (b : Vector U (SpongeSize.R U)) (cap : Vector U (SpongeSize.C U)) : GhostDSₗ :=
  let realized := materializePoppedGhostTail sIn tail cacheTail b cap
  { st with
    trace := st.trace ++ [⟨dsPermQuery sIn, realized.1⟩]
    pendingP := realized.2
    trΔ := { st.trΔ with p := TraceTableOps.insert st.trΔ.p sIn realized.1 }
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_perm st.h_inv sIn realized.1 }

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **Every `ghostImpl` face has a `GhostFaceShape`**; no face branches on the pool. -/
theorem ghostFaceShape_ghostImpl
    (t : (oSpec + duplexSpongeOracle StmtIn U).Domain) (s : GhostStateₗ) :
    GhostFaceShape (fun s' => (ghostImplₗ oSpecImpl t).run s') s := by
  rcases t with qa | qd
  · apply GhostFaceShape.of_pool_independent
    intro q
    cases h : s.ds.isSome <;> simp [ghostImpl, GhostState.logAmbient, h]
  · rcases hds : s.ds with _ | st
    · apply GhostFaceShape.of_pool_independent
      intro q
      simp [ghostImpl, ghostDSSlot, hds]
    · rcases qd with x | sIn | sOut
      · apply GhostFaceShape.of_pool_independent
        intro q
        simp [ghostImpl, ghostDSSlot, hds, ghostDSStep, ghostHash,
          GhostState.setDS]
        split <;> simp_all
      · rcases hpop : popGhostTailByInput st.pendingP sIn with _ | ⟨tail, cacheTail⟩
        · rcases hbt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
              st.trace st.trΔ st.h_inv sIn (st.trace.length + 1) with _ | _ | out
          · apply GhostFaceShape.of_pool_independent
            intro q
            simp [ghostImpl, ghostDSSlot, hds, ghostDSStep, ghostForward,
              hpop, hbt, GhostState.abort]
          · apply GhostFaceShape.of_pool_independent
            intro q
            simp [ghostImpl, ghostDSSlot, hds, ghostDSStep, ghostForward,
              hpop, hbt, ghostNoResult, GhostState.setDS]
            split <;> simp_all
          · by_cases himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec)
                (U := U) out = true
            · rcases hinlu : TraceTableOps.inlu st.trΔ.p sIn with _ | sOut
              · by_cases hκ : blockCount (U := U) (δ := δ) (bkey out) = 0
                · apply GhostFaceShape.of_pool_independent
                  intro q
                  simp [ghostImpl, ghostDSSlot, hds, ghostDSStep, ghostForward, hpop,
                    hbt, ghostBacktrackSome, himg, hinlu, ghostSynthesis, hκ,
                    GhostState.logKey, GhostState.abort]
                · refine Or.inr ⟨Vector U (SpongeSize.C U), bkey out, 0, freshCapacity (U := U),
                    fun b cap => d2sSynthesisState (U := U) b cap,
                    fun b cap => { s.logKey (bkey out) with
                      ds := some (synthNextDS st sIn (bkey out) b cap) }, fun q => ?_⟩
                  dsimp only
                  rw [ghostImpl_perm_some_miss oSpecImpl st { s with pool := q } sIn out
                    hds hpop hbt himg hinlu,
                    ghostSynthesis_of_blockCount_pos st _ sIn _ hκ]
                  rfl
              · apply GhostFaceShape.of_pool_independent
                intro q
                simp [ghostImpl, ghostDSSlot, hds, ghostDSStep, ghostForward, hpop,
                  hbt, ghostBacktrackSome, himg, hinlu, GhostState.logKey, GhostState.setDS]
            · apply GhostFaceShape.of_pool_independent
              intro q
              simp [ghostImpl, ghostDSSlot, hds, ghostDSStep, ghostForward, hpop, hbt,
                ghostBacktrackSome, himg, ghostNoResult, GhostState.setDS]
              split <;> simp_all
        · refine Or.inr ⟨Vector U (SpongeSize.C U), tail.key, tail.nextIdx, freshCapacity (U := U),
            fun b cap => (materializePoppedGhostTail sIn tail cacheTail b cap).1,
            fun b cap => { s with ds := some (popNextDS st sIn tail cacheTail b cap) },
            fun q => ?_⟩
          dsimp only
          rw [ghostImpl_perm_pop oSpecImpl st { s with pool := q } sIn tail cacheTail hds hpop]
          rfl
      · apply GhostFaceShape.of_pool_independent
        intro q
        simp [ghostImpl, ghostDSSlot, hds, ghostDSStep, ghostPermInv,
          GhostState.setDS]
        split <;> simp_all

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **Early-draw commutation: an early keyed extension commutes with one ghost query.** -/
theorem poolCommutes_ghostImpl (t : (oSpec + duplexSpongeOracle StmtIn U).Domain) :
    PoolCommutes (fun s => (ghostImplₗ oSpecImpl t).run s) :=
  fun κ m s => poolCommutesAt_of_shape (ghostFaceShape_ghostImpl oSpecImpl t s) κ m

end FaceShape

end GhostComm

section SaturatedReads

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [Codec pSpec U] {δ : ℕ}
local notation "GKeyₗ" => GKey StmtIn pSpec U δ
local notation "BlockPoolₗ" => BlockPool StmtIn pSpec U δ
variable [DecidableEq (GKey StmtIn pSpec U δ)]

/-- **A completion of already-saturated keys is `pure`**: no sampling, no state change. -/
theorem BlockPool.completeAll_run_of_saturated :
    ∀ (ks : List GKeyₗ) (pool : BlockPoolₗ),
      (∀ κ ∈ ks, blockCount (U := U) (δ := δ) κ ≤ (pool κ).length) →
      (BlockPool.completeAll ks).run pool = pure (⟨⟩, pool)
  | [], _, _ => rfl
  | κ :: ks, pool, h => by
      rw [BlockPool.completeAll_cons_extend, StateT.run_bind,
        BlockPool.extend_of_le κ (blockCount (U := U) (δ := δ) κ) pool (h κ (by simp)),
        pure_bind]
      exact BlockPool.completeAll_run_of_saturated ks pool
        (fun κ' hκ' => h κ' (List.mem_cons_of_mem _ hκ'))

/-- **Materializing an already-saturated key is a pure read.** -/
theorem materialize_run_of_saturated (κ : GKeyₗ) (pool : BlockPoolₗ)
    (h : blockCount (U := U) (δ := δ) κ ≤ (pool κ).length) :
    (BlockPool.materialize κ).run pool
      = pure (BlockPool.blocksToVerifierMessage (U := U) κ.1 (pool κ), pool) := by
  rw [BlockPool.materialize_eq, StateT.run_bind,
    BlockPool.extend_of_le κ (blockCount (U := U) (δ := δ) κ) pool h, pure_bind]
  rfl

/-- **Completing a saturated prefix and then one new key is that key's materialization.** -/
theorem completeAll_run_append_of_saturated :
    ∀ (ks : List GKeyₗ) (κ : GKeyₗ) (pool : BlockPoolₗ),
      (∀ κ' ∈ ks, blockCount (U := U) (δ := δ) κ' ≤ (pool κ').length) →
      (BlockPool.completeAll (ks ++ [κ])).run pool
        = (BlockPool.materialize κ).run pool >>= fun z => pure (⟨⟩, z.2)
  | [], κ, pool, _ => by
      rw [List.nil_append, BlockPool.completeAll_cons, StateT.run_bind]
      exact bind_congr fun z => rfl
  | κ' :: ks, κ, pool, h => by
      rw [List.cons_append, BlockPool.completeAll_cons, StateT.run_bind,
        materialize_run_of_saturated κ' pool (h κ' (by simp)), pure_bind]
      exact completeAll_run_append_of_saturated ks κ pool
        (fun κ'' hκ'' => h κ'' (List.mem_cons_of_mem _ hκ''))

end SaturatedReads

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.BlockPool
open DuplexSpongeFS.ProverTransform
noncomputable section
variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [Codec pSpec U] {δ : ℕ}
local notation "Key" => GKey StmtIn pSpec U δ
local notation "Pool" => BlockPool StmtIn pSpec U δ

lemma completeAll_run_apply_of_not_mem [DecidableEq Key] (keys : List Key) (pool : Pool)
    (key : Key) (absent : key ∉ keys) {result : PUnit × Pool}
    (supported : result ∈ support ((completeAll keys).run pool)) :
    result.2 key = pool key := by
  induction keys generalizing pool with
  | nil =>
    simp only [completeAll_nil, StateT.run_pure, mem_support_pure_iff] at supported
    rw [supported]
  | cons first keys ih =>
    simp only [completeAll_cons, StateT.run_bind, materialize_eq,
      bind_assoc, pure_bind] at supported
    obtain ⟨middle, firstSupport, supported⟩ := (mem_support_bind_iff _ _ _).mp supported
    have neq : key ≠ first := by intro equal; exact absent (by simp [equal])
    have tailAbsent : key ∉ keys := by intro mem; exact absent (List.mem_cons_of_mem _ mem)
    exact (ih middle.2 tailAbsent supported).trans (extend_run_apply_of_ne firstSupport neq)

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.BlockPool
