/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostChainInvDef
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostHandler
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.LookAheadSpec
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.OracleComp.Constructions.SampleableType

/-!
# `LookAhead`'s law and the chain-indexed block pool

LookAhead's remainder sampling has the law of `BlockPool.materialize` on the realized chain.
`GhostPoolChain` relates each key's drawn blocks to its maximal forward chain.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.Hyb0Hyb1 DuplexSpongeFS.Lookahead DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.DSTraceStorage

noncomputable section

/-! ## 1. The `Unit →ₒ U` samplers under `d2sUnitSampleImpl`

Under `d2sUnitSampleImpl`, `Lookahead`'s unit-vector and rate-block samplers are uniform. -/

section Samplers

variable {U : Type} [SampleableType U]

/-- The §5.4 realization answers the `Unit →ₒ U` slot by `𝒰(Σ)`. -/
@[simp] lemma simulateQ_d2sUnitSampleImpl_query :
    simulateQ (d2sUnitSampleImpl (U := U)) (query (spec := (Unit →ₒ U)) ())
      = ($ᵗ U : ProbComp U) :=
  simulateQ_spec_query (r := ProbComp) _ _

/-- `Lookahead.sampleArrayExact m`, read as a `Vector U m`. -/
def sampleVectorExact (m : ℕ) : OracleComp (Unit →ₒ U) (Vector U m) := do
  let ⟨xs, hxs⟩ ← sampleArrayExact (U := U) m
  pure ⟨xs, hxs⟩

omit [SampleableType U] in
@[simp] lemma sampleVectorExact_zero :
    sampleVectorExact (U := U) 0 = pure #v[] := rfl

omit [SampleableType U] in
/-- The head unit is drawn **first** and lands **last** — the coordinate reversal relative to the
`SampleableType (Vector U (m+1))` instance. -/
lemma sampleVectorExact_succ (m : ℕ) :
    sampleVectorExact (U := U) (m + 1)
      = (do
          let u ← query (spec := (Unit →ₒ U)) ()
          let v ← sampleVectorExact (U := U) m
          pure (v.push u)) := by
  simp only [sampleVectorExact, sampleArrayExact, bind_assoc, pure_bind]
  rfl

/-- **`Lookahead`'s unit-vector sampler is uniform.**  Under `d2sUnitSampleImpl` the `m`
units of `sampleArrayExact m` are a uniform `Σ^m`, despite being drawn in the opposite order to
the `SampleableType` instance. -/
theorem evalDist_simulateQ_sampleVectorExact (m : ℕ) :
    (letI : MeasurableSpace (Vector U m) := ⊤
    𝒟[simulateQ (d2sUnitSampleImpl (U := U)) (sampleVectorExact (U := U) m)]
      = 𝒟[($ᵗ (Vector U m) : ProbComp (Vector U m))]) := by
  have h : ∀ k, simulateQ (d2sUnitSampleImpl (U := U)) (sampleVectorExact (U := U) k)
      = Vector.replicateRevM ($ᵗ U : ProbComp U) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [sampleVectorExact_succ, simulateQ_bind, simulateQ_pure,
        simulateQ_d2sUnitSampleImpl_query, ih, Vector.replicateRevM]
  rw [h]
  exact OracleComp.evalDist_replicateRevM_uniform m

/-- **`Lookahead.sampleRateVector` is a uniform rate block.** -/
theorem evalDist_simulateQ_sampleRateVector [SpongeSize U] :
    (letI : MeasurableSpace (Vector U (SpongeSize.R U)) := ⊤
    𝒟[simulateQ (d2sUnitSampleImpl (U := U)) (sampleRateVector (U := U))]
      = 𝒟[($ᵗ (Vector U (SpongeSize.R U)) : ProbComp (Vector U (SpongeSize.R U)))]) :=
  evalDist_simulateQ_sampleVectorExact (SpongeSize.R U)

/-- **`Lookahead`'s remainder sampler is `freshList`**: the block list of
`sampleRateVectorsExact m` has the law of `m` independent uniform rate blocks. -/
theorem evalDist_simulateQ_sampleRateVectorsExact [SpongeSize U] (m : ℕ) :
    (letI : MeasurableSpace (List (Vector U (SpongeSize.R U))) := ⊤
    𝒟[simulateQ (d2sUnitSampleImpl (U := U)) (sampleRateVectorsExact (U := U) m) >>=
        fun p => (pure p.1 : ProbComp (List (Vector U (SpongeSize.R U))))]
      = 𝒟[freshList (Vector U (SpongeSize.R U)) m]) := by
  let : MeasurableSpace (List (Vector U (SpongeSize.R U))) := ⊤
  induction m with
  | zero =>
      rw [sampleRateVectorsExact, simulateQ_pure, pure_bind, freshList_zero]
  | succ m ih =>
      simp only [sampleRateVectorsExact, simulateQ_bind, simulateQ_pure,
        bind_assoc, pure_bind, freshList_succ]
      refine (((evalDistEq_iff_evalDist_eq.mpr
        evalDist_simulateQ_sampleRateVector).bind_left _).evalDist_eq).trans ?_
      apply evalDist_bind_congr
      intro head
      simpa only [bind_assoc, pure_bind] using
        ((evalDistEq_iff_evalDist_eq.mpr ih).bind_left
          (fun blocks => (pure (head :: blocks) : ProbComp (List (Vector U
            (SpongeSize.R U)))))).evalDist_eq

end Samplers

/-! ## 2. `LookAhead` as materialization

On the realized chain, `LookAhead` has the law of `BlockPool.materialize` on a pool holding the
chain's blocks. -/

section LookAheadValue

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U] [VCVCompatible U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : ℕ}
  {T_P : Type} [LawfulTraceTable T_P (CanonicalSpongeState U) (CanonicalSpongeState U)]

/-- The alphabet sampler `(SampleableType.ofFintype _)`, as in `BlockPool`. -/
local instance instSampleableULA : SampleableType U := (SampleableType.ofFintype _)

/-- The rate segments the maximal forward chain out of `cur` delivers, in order — [CO25, §5.3]
Step 2(c)'s `[s_{R,out,0}, …, s_{R,out,m−1}]`. -/
def chainRates (trΔp : T_P) (fuel : ℕ) (cur : CanonicalSpongeState U) :
    List (Vector U (SpongeSize.R U)) :=
  (forwardChain (U := U) trΔp fuel cur).map (fun q => q.2.rateSegment)

omit [VCVCompatible U] [SpongeUnit U] in
@[simp] lemma chainRates_length (trΔp : T_P) (fuel : ℕ) (cur : CanonicalSpongeState U) :
    (chainRates (U := U) trΔp fuel cur).length
      = (forwardChain (U := U) trΔp fuel cur).length := by
  simp [chainRates]

omit [DecidableEq U] [pSpec.HasProverMessageSize] in
/-- **`LookAhead` on a chain, free form.** `LookAhead` on a nonempty forward chain: keep the chain's
realized rate blocks, top the list up to `L_V(i)` blocks with independent uniform ones, and read off
the first `ℓ_V(i)` units. -/
private lemma evalDist_simulateQ_sampleRemainder (m : ℕ) (i : pSpec.ChallengeIdx)
    (bs : List (Vector U (SpongeSize.R U))) :
    (letI : MeasurableSpace (ExperimentOutput (Vector U (verifierMessageSize i))) := ⊤
    𝒟[simulateQ (d2sUnitSampleImpl (U := U)) (do
        let fresh ← sampleRateVectorsExact (U := U) m
        pure (ExperimentOutput.some
          (BlockPool.blocksToVerifierMessage (U := U) i (bs ++ fresh.1))))]
      = 𝒟[do
          let fresh ← freshList (Vector U (SpongeSize.R U)) m
          pure (ExperimentOutput.some
            (BlockPool.blocksToVerifierMessage (U := U) i (bs ++ fresh)))]) := by
  let : MeasurableSpace (ExperimentOutput (Vector U (verifierMessageSize i))) := ⊤
  simpa only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind] using
    ((evalDistEq_iff_evalDist_eq.mpr (evalDist_simulateQ_sampleRateVectorsExact m)).bind_left
      (fun fresh => pure (ExperimentOutput.some
        (BlockPool.blocksToVerifierMessage (U := U) i (bs ++ fresh))))).evalDist_eq

omit [pSpec.HasProverMessageSize] in
theorem evalDist_simulateQ_lookAhead_of_chain
    {trΔp : T_P} {state : CanonicalSpongeState U} {i : pSpec.ChallengeIdx}
    (hSuccUnique : ∀ s : CanonicalSpongeState U,
      (successorCandidates (T_P := T_P) (U := U) trΔp s).length ≤ 1)
    (hne : forwardChain (U := U) trΔp (pSpec.Lᵥᵢ (U := U) i) state ≠ []) :
    (letI : MeasurableSpace (ExperimentOutput (Vector U (verifierMessageSize i))) := ⊤
    𝒟[simulateQ (d2sUnitSampleImpl (U := U))
        (lookAhead (pSpec := pSpec) (U := U) trΔp state i)]
      = 𝒟[do
          let fresh ← freshList (Vector U (SpongeSize.R U))
            (pSpec.Lᵥᵢ (U := U) i - (chainRates (U := U) trΔp (pSpec.Lᵥᵢ (U := U) i) state).length)
          pure (ExperimentOutput.some
            (BlockPool.blocksToVerifierMessage (U := U) i
              (chainRates (U := U) trΔp (pSpec.Lᵥᵢ (U := U) i) state ++ fresh)))]) := by
  classical
  rw [lookAhead_eq_of_chain hSuccUnique hne]
  exact evalDist_simulateQ_sampleRemainder _ i _

/-- **`LookAhead` on a chain, pool form.**  If the pool holds at `κ` exactly the rate blocks the
forward chain out of `state` delivers, then `LookAhead` at `κ.1` from `state` and materializing
`κ` have the same distribution. -/
theorem evalDist_simulateQ_lookAhead_eq_materialize
    [DecidableEq (GKey StmtIn pSpec U δ)]
    {trΔp : T_P} {state : CanonicalSpongeState U}
    (κ : GKey StmtIn pSpec U δ)
    (pool : BlockPool StmtIn pSpec U δ)
    (hSuccUnique : ∀ s : CanonicalSpongeState U,
      (successorCandidates (T_P := T_P) (U := U) trΔp s).length ≤ 1)
    (hne : forwardChain (U := U) trΔp (blockCount (U := U) (δ := δ) κ) state ≠ [])
    (hpool : pool κ = chainRates (U := U) trΔp (blockCount (U := U) (δ := δ) κ) state) :
    (letI : MeasurableSpace (ExperimentOutput (Vector U (verifierMessageSize κ.1))) := ⊤
    𝒟[simulateQ (d2sUnitSampleImpl (U := U))
        (lookAhead (pSpec := pSpec) (U := U) trΔp state κ.1)]
      = 𝒟[(BlockPool.materialize (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) κ).run'
            pool >>= fun v => (pure (ExperimentOutput.some v) : ProbComp _)]) := by
  rw [evalDist_simulateQ_lookAhead_of_chain hSuccUnique hne, BlockPool.materialize_run']
  simp only [bind_assoc, pure_bind, hpool, chainRates_length]
  rfl

end LookAheadValue

/-! ## 3. The chain-indexed pool

`ChainStates` is the positional view of the maximal forward chain that `forwardChain` returns as
a list of edges. -/

section ChainStates

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  {T_P : Type} [LawfulTraceTable T_P (CanonicalSpongeState U) (CanonicalSpongeState U)]

/-- One step of the maximal forward chain: the unique recorded successor of `cur`, provided
there is exactly one and it is not a capacity self-loop ([CO25, §5.3 Step 1(d)]). -/
def chainStep (trΔp : T_P) (cur : CanonicalSpongeState U) : Option (CanonicalSpongeState U) :=
  match successorCandidates (T_P := T_P) (U := U) trΔp cur with
  | [next] => if cur.capacitySegment = next.capacitySegment then none else some next
  | _ => none

omit [SpongeUnit U] in
lemma chainStep_of_single {trΔp : T_P} {cur next : CanonicalSpongeState U}
    (hs : successorCandidates (T_P := T_P) (U := U) trΔp cur = [next])
    (hloop : cur.capacitySegment ≠ next.capacitySegment) :
    chainStep (U := U) trΔp cur = some next := by
  rw [chainStep, hs]
  exact ite_eq_right hloop

omit [SpongeUnit U] in
lemma chainStep_of_nil {trΔp : T_P} {cur : CanonicalSpongeState U}
    (hs : successorCandidates (T_P := T_P) (U := U) trΔp cur = []) :
    chainStep (U := U) trΔp cur = none := by
  rw [chainStep, hs]

omit [SpongeUnit U] in
lemma chainStep_of_loop {trΔp : T_P} {cur next : CanonicalSpongeState U}
    (hs : successorCandidates (T_P := T_P) (U := U) trΔp cur = [next])
    (hloop : cur.capacitySegment = next.capacitySegment) :
    chainStep (U := U) trΔp cur = none := by
  rw [chainStep, hs]
  exact ite_eq_left hloop

omit [SpongeUnit U] in
lemma chainStep_of_multi {trΔp : T_P} {cur a b : CanonicalSpongeState U}
    {t : List (CanonicalSpongeState U)}
    (hs : successorCandidates (T_P := T_P) (U := U) trΔp cur = a :: b :: t) :
    chainStep (U := U) trΔp cur = none := by
  rw [chainStep, hs]

omit [SpongeUnit U] in
/-- Inverting `chainStep`: a step exists exactly when the successor lookup is a singleton that is
not a capacity self-loop. -/
lemma chainStep_eq_some {trΔp : T_P} {cur next : CanonicalSpongeState U}
    (h : chainStep (U := U) trΔp cur = some next) :
    successorCandidates (T_P := T_P) (U := U) trΔp cur = [next] ∧
      cur.capacitySegment ≠ next.capacitySegment := by
  match hsc : successorCandidates (T_P := T_P) (U := U) trΔp cur with
  | [] => rw [chainStep_of_nil hsc] at h; exact absurd h (by simp)
  | [a] =>
      by_cases hloop : cur.capacitySegment = a.capacitySegment
      · rw [chainStep_of_loop hsc hloop] at h; exact absurd h (by simp)
      · rw [chainStep_of_single hsc hloop] at h
        have ha : a = next := by simpa using h
        subst ha
        exact ⟨rfl, hloop⟩
  | _ :: _ :: _ => rw [chainStep_of_multi hsc] at h; exact absurd h (by simp)

/-- **The positional view of the maximal forward chain.**  `ChainStates trΔp s₀ j` is the state
reached after `j` unique non-looping forward steps from `s₀`, and `none` as soon as the walk
stops (no successor, a fork, or a capacity self-loop). -/
def ChainStates (trΔp : T_P) (s₀ : CanonicalSpongeState U) :
    ℕ → Option (CanonicalSpongeState U)
  | 0 => some s₀
  | j + 1 => (ChainStates trΔp s₀ j).bind (chainStep (U := U) trΔp)

omit [SpongeUnit U] in
@[simp] lemma chainStates_zero (trΔp : T_P) (s₀ : CanonicalSpongeState U) :
    ChainStates (U := U) trΔp s₀ 0 = some s₀ := rfl

omit [SpongeUnit U] in
lemma chainStates_succ (trΔp : T_P) (s₀ : CanonicalSpongeState U) (j : ℕ) :
    ChainStates (U := U) trΔp s₀ (j + 1)
      = (ChainStates (U := U) trΔp s₀ j).bind (chainStep (U := U) trΔp) := rfl

omit [SpongeUnit U] in
@[simp] lemma chainStates_one (trΔp : T_P) (s₀ : CanonicalSpongeState U) :
    ChainStates (U := U) trΔp s₀ 1 = chainStep (U := U) trΔp s₀ := rfl

omit [SpongeUnit U] in
/-- **Peeling the first step.**  Walking `j+1` steps from `s₀` is one step followed by `j` steps
from the successor. -/
lemma chainStates_succ' (trΔp : T_P) (s₀ : CanonicalSpongeState U) (j : ℕ) :
    ChainStates (U := U) trΔp s₀ (j + 1)
      = (chainStep (U := U) trΔp s₀).bind (fun t => ChainStates (U := U) trΔp t j) := by
  induction j generalizing s₀ with
  | zero =>
      simpa only [chainStates_zero, Option.bind_fun_some] using chainStates_one trΔp s₀
  | succ j ih => rw [chainStates_succ, ih, Option.bind_assoc]; rfl

/-! ### `ChainStates` versus `forwardChain` -/

omit [SpongeUnit U] in
/-- The chain's `j`-th edge ends at chain position `j+1`. -/
lemma chainStates_of_forwardChain_getElem (trΔp : T_P) :
    ∀ (fuel : ℕ) (s₀ : CanonicalSpongeState U) (j : ℕ)
      (hj : j < (forwardChain (U := U) trΔp fuel s₀).length),
      ChainStates (U := U) trΔp s₀ (j + 1)
        = some ((forwardChain (U := U) trΔp fuel s₀)[j]).2 := by
  intro fuel
  induction fuel with
  | zero => intro s₀ j hj; simp at hj
  | succ fuel ih =>
      intro s₀ j hj
      match hs : successorCandidates (T_P := T_P) (U := U) trΔp s₀ with
      | [] => rw [forwardChain_succ_of_nil hs] at hj; simp at hj
      | [next] =>
          by_cases hloop : s₀.capacitySegment = next.capacitySegment
          · rw [forwardChain_succ_of_single hs, ite_eq_left hloop] at hj; simp at hj
          · have hchain : forwardChain (U := U) trΔp (fuel + 1) s₀
                = (s₀, next) :: forwardChain (U := U) trΔp fuel next := by
              rw [forwardChain_succ_of_single hs, ite_eq_right hloop]
            match j with
            | 0 =>
                rw [chainStates_one, chainStep_of_single hs hloop]
                simp [hchain]
            | j + 1 =>
                have hj' : j < (forwardChain (U := U) trΔp fuel next).length := by
                  rw [hchain] at hj; simpa using hj
                rw [chainStates_succ' trΔp s₀ (j + 1), chainStep_of_single hs hloop,
                  Option.bind_some, ih next j hj']
                simp [hchain]
      | _ :: _ :: _ => rw [forwardChain_succ_of_multi hs] at hj; simp at hj

omit [SpongeUnit U] in
/-- **A realized chain position forces chain length.**  If the walk reaches position `k` and the
fuel allows `k` steps, the chain the scan finds has at least `k` edges. -/
lemma forwardChain_length_ge_of_chainStates (trΔp : T_P) :
    ∀ (k fuel : ℕ) (s₀ : CanonicalSpongeState U), k ≤ fuel →
      (ChainStates (U := U) trΔp s₀ k).isSome →
      k ≤ (forwardChain (U := U) trΔp fuel s₀).length := by
  intro k
  induction k with
  | zero => intro fuel s₀ _ _; exact Nat.zero_le _
  | succ k ih =>
      intro fuel s₀ hfuel hsome
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [chainStates_succ' trΔp s₀ k] at hsome
      rcases hstep : chainStep (U := U) trΔp s₀ with _ | next
      · rw [hstep] at hsome; simp at hsome
      · rw [hstep, Option.bind_some] at hsome
        have hs := chainStep_eq_some hstep
        rw [forwardChain_succ_of_single hs.1, ite_eq_right hs.2, List.length_cons]
        exact Nat.succ_le_succ (ih f next (by omega) hsome)

omit [SpongeUnit U] in
/-- **A stopped walk bounds chain length.**  If the walk cannot reach position `k+1`, no amount
of fuel gives the scan more than `k` edges. -/
lemma forwardChain_length_le_of_chainStates_none (trΔp : T_P) :
    ∀ (k fuel : ℕ) (s₀ : CanonicalSpongeState U),
      ChainStates (U := U) trΔp s₀ (k + 1) = none →
      (forwardChain (U := U) trΔp fuel s₀).length ≤ k := by
  intro k fuel s₀ hnone
  by_contra hbound
  have hrealized := chainStates_of_forwardChain_getElem trΔp fuel s₀ k (by omega)
  rw [hnone] at hrealized
  simp at hrealized

end ChainStates

/-! ### `PoolChainConsistent` and the list equality -/

section PoolChain

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U] [VCVCompatible U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : ℕ}
  {T_P : Type} [LawfulTraceTable T_P (CanonicalSpongeState U) (CanonicalSpongeState U)]

local instance instSampleableUPC : SampleableType U := (SampleableType.ofFintype _)

/-- **Chain-indexed pool consistency.**  Block `j` of each key `κ` is the rate segment of
position `j+1` of the maximal forward chain out of its anchor `keyState κ`, and no key holds more
than `L_V(i)` blocks. -/
structure PoolChainConsistent
    (pool : BlockPool StmtIn pSpec U δ)
    (keyState : GKey StmtIn pSpec U δ →
      Option (CanonicalSpongeState U))
    (trΔp : T_P) : Prop where
  /-- Block `j` of `κ` is the rate segment of chain position `j+1` out of `κ`'s anchor. -/
  drawnIsChain : ∀ (κ : GKey StmtIn pSpec U δ)
    (s₀ : CanonicalSpongeState U), keyState κ = some s₀ →
    ∀ (j : ℕ) (b : Vector U (SpongeSize.R U)), BlockPool.drawn pool κ j = some b →
      ∃ t : CanonicalSpongeState U,
        ChainStates (U := U) trΔp s₀ (j + 1) = some t ∧ t.rateSegment = b
  /-- A key never holds more than its `L_V(i)` blocks. -/
  lengthLe : ∀ κ : GKey StmtIn pSpec U δ,
    (pool κ).length ≤ blockCount (U := U) (δ := δ) κ

/-- **The pop discipline at `κ`.**  Either the chain out of `κ`'s anchor ends one past the drawn
prefix, or all `L_V(i)` blocks of `κ` have been drawn. -/
def NoUndeliveredSuccessor
    (pool : BlockPool StmtIn pSpec U δ)
    (keyState : GKey StmtIn pSpec U δ →
      Option (CanonicalSpongeState U))
    (trΔp : T_P) (κ : GKey StmtIn pSpec U δ) : Prop :=
  ∀ s₀ : CanonicalSpongeState U, keyState κ = some s₀ →
    ChainStates (U := U) trΔp s₀ ((pool κ).length + 1) = none ∨
      (pool κ).length = blockCount (U := U) (δ := δ) κ

omit [VCVCompatible U] in
/-- **The forward chain's rate blocks are exactly the pool's drawn prefix**, under
`PoolChainConsistent` and the pop discipline. -/
theorem forwardChain_rates_eq_pool
    {pool : BlockPool StmtIn pSpec U δ}
    {keyState : GKey StmtIn pSpec U δ →
      Option (CanonicalSpongeState U)}
    {trΔp : T_P} {κ : GKey StmtIn pSpec U δ}
    {s₀ : CanonicalSpongeState U}
    (hpc : PoolChainConsistent (T_P := T_P) pool keyState trΔp)
    (hnus : NoUndeliveredSuccessor (T_P := T_P) pool keyState trΔp κ)
    (hks : keyState κ = some s₀) :
    chainRates (U := U) trΔp (blockCount (U := U) (δ := δ) κ) s₀ = pool κ := by
  classical
  have hlenLe : (pool κ).length ≤ blockCount (U := U) (δ := δ) κ := hpc.lengthLe κ
  -- Each drawn index is a realized chain position.
  have hchainAt : ∀ (j : ℕ) (b : Vector U (SpongeSize.R U)), (pool κ)[j]? = some b →
      ∃ t : CanonicalSpongeState U,
        ChainStates (U := U) trΔp s₀ (j + 1) = some t ∧ t.rateSegment = b :=
    fun j b hb => hpc.drawnIsChain κ s₀ hks j b hb
  have hge : (pool κ).length
      ≤ (forwardChain (U := U) trΔp (blockCount (U := U) (δ := δ) κ) s₀).length := by
    rcases Nat.eq_zero_or_pos (pool κ).length with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have hk : (pool κ).length - 1 < (pool κ).length := by omega
      obtain ⟨t, ht, -⟩ := hchainAt ((pool κ).length - 1) _ (List.getElem?_eq_getElem hk)
      rw [show (pool κ).length - 1 + 1 = (pool κ).length from by omega] at ht
      exact forwardChain_length_ge_of_chainStates trΔp _ _ s₀ hlenLe (by rw [ht]; simp)
  have hle : (forwardChain (U := U) trΔp (blockCount (U := U) (δ := δ) κ) s₀).length
      ≤ (pool κ).length := by
    rcases hnus s₀ hks with hnone | heq
    · exact forwardChain_length_le_of_chainStates_none trΔp _ _ s₀ hnone
    · rw [heq]; exact forwardChain_length_le trΔp _ s₀
  have hlen : (forwardChain (U := U) trΔp (blockCount (U := U) (δ := δ) κ) s₀).length
      = (pool κ).length := le_antisymm hle hge
  refine List.ext_getElem (by simpa [chainRates] using hlen) ?_
  intro j hj hj'
  have hjc : j < (forwardChain (U := U) trΔp (blockCount (U := U) (δ := δ) κ) s₀).length := by
    simpa [chainRates] using hj
  obtain ⟨t, ht, hrate⟩ := hchainAt j _ (List.getElem?_eq_getElem hj')
  have hchain := chainStates_of_forwardChain_getElem trΔp _ s₀ j hjc
  rw [ht] at hchain
  have htEq : ((forwardChain (U := U) trΔp (blockCount (U := U) (δ := δ) κ) s₀)[j]'hjc).2 = t :=
    (Option.some.inj hchain).symm
  simp only [chainRates, List.getElem_map]
  rw [htEq, hrate]

/-- **`LookAhead` from a key's anchor has the law of `BlockPool.materialize`** on the current
pool, given no forks and the pop discipline. -/
theorem evalDist_simulateQ_lookAhead_eq_materialize_of_poolChain
    [DecidableEq (GKey StmtIn pSpec U δ)]
    {pool : BlockPool StmtIn pSpec U δ}
    {keyState : GKey StmtIn pSpec U δ →
      Option (CanonicalSpongeState U)}
    {trΔp : T_P} {κ : GKey StmtIn pSpec U δ}
    {s₀ : CanonicalSpongeState U}
    (hpc : PoolChainConsistent (T_P := T_P) pool keyState trΔp)
    (hnus : NoUndeliveredSuccessor (T_P := T_P) pool keyState trΔp κ)
    (hks : keyState κ = some s₀)
    (hSuccUnique : ∀ s : CanonicalSpongeState U,
      (successorCandidates (T_P := T_P) (U := U) trΔp s).length ≤ 1)
    (hne : pool κ ≠ []) :
    (letI : MeasurableSpace (ExperimentOutput (Vector U (verifierMessageSize κ.1))) := ⊤
    𝒟[simulateQ (d2sUnitSampleImpl (U := U))
        (lookAhead (pSpec := pSpec) (U := U) trΔp s₀ κ.1)]
      = 𝒟[(BlockPool.materialize (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) κ).run'
            pool >>= fun v => (pure (ExperimentOutput.some v) : ProbComp _)]) := by
  have hrates := forwardChain_rates_eq_pool hpc hnus hks
  refine evalDist_simulateQ_lookAhead_eq_materialize κ pool hSuccUnique ?_ hrates.symm
  intro hnil
  exact hne (by rw [← hrates, chainRates, hnil, List.map_nil])

end PoolChain

/-! ## 4. The `poolChain` clause for `GhostRelLive`

`GhostPoolChain` places each key's drawn blocks and pending tail on the forward chain out of the
key's anchor. -/

section GhostPoolChain

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [DecidableEq StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

open DuplexSpongeFS.Backtrack DuplexSpongeFS.TraceTransform

/-! ### The `StdTrace`-time firings of a trace

The §5.5.1 trace map emits one `gᵢ`-key per firing: a forward occurrence whose `StdTrace`-time
`BackTrack` returns a codec-image tuple. -/

/-- **The `StdTrace`-time `BackTrack` at a trace**: `backTrackFwd` against
`TraceTransform.stdTraceDelta` of the trace, with depth bound `|trace| + 1`. -/
def backTrackFwdStd (tr : QueryLog (duplexSpongeOracle StmtIn U))
    (σ : CanonicalSpongeState U) :
    ExperimentOutput (BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :=
  backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) tr
    (stdTraceDelta (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (U := U) tr)
    (TraceNabla.ofQueryLogForwardOnly_isSubset tr) σ (tr.length + 1)

/-- **A firing of `tr`.**  A recorded permutation occurrence at `sIn` whose
`StdTrace`-time `BackTrack` returns the codec-image tuple `out`. -/
def IsFiring (tr : QueryLog (duplexSpongeOracle StmtIn U))
    (sIn : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) : Prop :=
  (∃ y : CanonicalSpongeState U,
      (⟨dsPermQuery sIn, y⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ tr) ∧
    backTrackFwdStd (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) tr sIn = .some out ∧
    stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true

/-- **The `poolChain` clause of `GhostRelLive`.**  `keyState κ = some s₀` is the anchor at which
`κ`'s block `0` was synthesized (`none` for an untouched key); the fields place drawn blocks,
pending tails and firings on the forward chains out of the anchors. -/
structure GhostPoolChain
    (keyState : GKey StmtIn pSpec U δ →
      Option (CanonicalSpongeState U))
    (pool : BlockPool StmtIn pSpec U δ)
    (st : GhostDS StmtIn pSpec U δ T_H T_P) : Prop where
  /-- The drawn prefixes are the realized chains. -/
  consistent : PoolChainConsistent (T_P := T_P) pool keyState st.trΔ.p
  /-- Only anchored keys have been drawn from. -/
  anchored : ∀ κ : GKey StmtIn pSpec U δ,
    pool κ ≠ [] → (keyState κ).isSome
  /-- A pending tail's input state is chain position `nextIdx` of its key's anchor. -/
  pending : ∀ e ∈ st.pendingP, ∃ s₀ : CanonicalSpongeState U,
    keyState e.tail.key = some s₀ ∧
      ChainStates (U := U) st.trΔ.p s₀ e.tail.nextIdx = some e.stateIn
  /-- An anchor's capacity is a base-trace answer capacity that no inverse query produced
  (`CapAnchored`). -/
  anchorCap : ∀ (κ : GKey StmtIn pSpec U δ)
    (s₀ : CanonicalSpongeState U), keyState κ = some s₀ →
      CapAnchored (StmtIn := StmtIn) st.trace s₀.capacitySegment
  /-- An anchored key with no pending tail has been drawn to saturation. -/
  saturated : ∀ κ : GKey StmtIn pSpec U δ,
    (keyState κ).isSome → (∀ e ∈ st.pendingP, e.tail.key ≠ κ) →
      (pool κ).length = blockCount (U := U) (δ := δ) κ
  /-- A pending tail's budget is exact: block `nextIdx` and the `remaining` blocks after it are
  all of its key's `L_V(i)` blocks that are left. -/
  pendingExact : ∀ e ∈ st.pendingP,
    e.tail.nextIdx + e.tail.remaining + 1 = blockCount (U := U) (δ := δ) e.tail.key
  /-- **Every firing of the trace is its key's synthesis site**: the key has drawn blocks and
  its anchor is the firing's input. -/
  firingAnchored : ∀ (sIn : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)),
    IsFiring (T_H := T_H) (T_P := T_P) st.trace sIn out →
      pool (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out)
          ≠ [] ∧
        keyState (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out)
          = some sIn

omit [VCVCompatible U] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- A pending tail stays inside its budget, by the exact count of undelivered blocks. -/
theorem GhostPoolChain.pendingBound
    {keyState : GKey StmtIn pSpec U δ →
      Option (CanonicalSpongeState U)}
    {pool : BlockPool StmtIn pSpec U δ}
    {st : GhostDS StmtIn pSpec U δ T_H T_P}
    (h : GhostPoolChain keyState pool st) :
    ∀ e ∈ st.pendingP,
      e.tail.nextIdx + e.tail.remaining < blockCount (U := U) (δ := δ) e.tail.key := by
  intro e he
  have := h.pendingExact e he
  omega

omit [DecidableEq StmtIn] [DecidableEq U] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, Fintype (pSpec.Message i)] [SpongeSize U] [VCVCompatible U] in
/-- `GhostTail.advance?` stops exactly when the budget is exhausted. -/
lemma advance?_eq_none_iff {t : GhostTail StmtIn pSpec U δ} :
    t.advance? = none ↔ t.remaining = 0 := by
  rcases t with ⟨key, nextIdx, remaining⟩
  rcases remaining with _ | m <;> simp [GhostTail.advance?]

omit [DecidableEq StmtIn] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, Fintype (pSpec.Message i)] [VCVCompatible U] in
/-- After a pop, every pending entry with a different tail survives into the residual list. -/
lemma mem_rest_of_popGhostTailByInput :
    ∀ (cache : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
      (stateIn : CanonicalSpongeState U)
      (tail : GhostTail StmtIn pSpec U δ)
      (rest : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))),
      popGhostTailByInput cache stateIn = some (tail, rest) →
      ∀ e ∈ cache, e.tail ≠ tail → e ∈ rest := by
  intro cache stateIn tail rest hpop e he hne
  obtain ⟨pre, suf, rfl, rfl⟩ := popGhostTailByInput_decomposition cache stateIn tail rest hpop
  have hentry : e ≠ ⟨stateIn, tail⟩ := fun heq => hne (congrArg GhostCacheEntry.tail heq)
  simpa only [List.mem_append, List.mem_cons, hentry, false_or] using he

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] [VCVCompatible U] in
/-- `GhostPoolChain` holds initially: nothing drawn, nothing anchored, nothing pending. -/
theorem ghostPoolChain_init :
    GhostPoolChain (T_H := T_H) (T_P := T_P) (fun _ => none)
      (BlockPool.empty (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))
      (default : GhostDS StmtIn pSpec U δ T_H T_P) where
  consistent :=
    { drawnIsChain := by intro κ s₀ hks; exact absurd hks (by simp)
      lengthLe := by intro κ; simp }
  anchored := by intro κ hκ; exact absurd rfl hκ
  pending := by intro e he; exact absurd he (by simp)
  anchorCap := by intro κ s₀ hks; exact absurd hks (by simp)
  saturated := by intro κ hκ; exact absurd hκ (by simp)
  pendingExact := by intro e he; exact absurd he (by simp)
  firingAnchored := by
    intro sIn out hfire
    obtain ⟨y, hy⟩ := hfire.1
    exact absurd hy (by simp)

end GhostPoolChain

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
