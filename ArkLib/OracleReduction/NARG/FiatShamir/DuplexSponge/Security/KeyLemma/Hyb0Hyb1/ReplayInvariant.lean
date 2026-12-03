/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.TraceLawErr
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.PoolChain
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.FiniteJoint
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.SimulateQ

/-!
# Terminal replay through the common source

Memoized `LookAhead` replay and block-pool materialization of `ReplaySource.program` have the same
joint law, including repeated keys.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open OracleComp.ProgramLogic.Relational
namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1
open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Hyb0Hyb1 DuplexSpongeFS.BadEventDS
open DuplexSpongeFS.Backtrack DuplexSpongeFS.Lookahead DuplexSpongeFS.KeyLemma
noncomputable section
variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
local instance replayInvariantSampleableU : SampleableType U := (SampleableType.ofFintype _)
local notation "StdStateₗ" => StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "Poolₗ" => BlockPool StmtIn pSpec U δ
local notation "Memoₗ" => List (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
local notation "RealLogₗ" => TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)
local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P
local notation "RealStateₗ" => RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
local notation "GhostDSₗ" => GhostDS StmtIn pSpec U δ T_H T_P
/-- **A `gᵢ`-key the `StdTrace` replay has already memoized**: some `BackTrack` output naming the
key has an answer in the memo `tr_std^LA`. -/
def MemoKey (memo : List (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    (κ : GKey StmtIn pSpec U δ) : Prop :=
  ∃ (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      (rhoHat : Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx)),
    lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U) memo out = some rhoHat ∧
      backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = κ

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- **An older memo entry survives an insertion.**  `lookupStdTraceMemo` is a `findSome?` and
`insertStdTraceMemo` appends, so an answer found in the old memo is still the answer found in the
new one. -/
theorem lookupStdTraceMemo_of_insert
    {memo : List (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))}
    {q q₂ : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    {r : Vector U (verifierMessageSize (pSpec := pSpec) q.roundIdx)}
    {ρ₂ : Vector U (verifierMessageSize (pSpec := pSpec) q₂.roundIdx)}
    (h : lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U) memo q₂ = some ρ₂) :
    lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      (insertStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U) memo q r) q₂
      = some ρ₂ := by
  classical
  rw [insertStdTraceMemo]
  simp only [lookupStdTraceMemo, List.findSome?_append] at h ⊢
  rw [h, Option.some_or]

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- **The inserted query is memoized.**  Either the old memo already answered it, or the new
entry does. -/
theorem lookupStdTraceMemo_insert_self
    (memo : List (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    (q : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (r : Vector U (verifierMessageSize (pSpec := pSpec) q.roundIdx)) :
    ∃ ρ, lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      (insertStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U) memo q r) q = some ρ := by
  classical
  rcases hq : lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U) memo q with _ | ρ
  · refine ⟨r, ?_⟩
    rw [insertStdTraceMemo]
    simp only [lookupStdTraceMemo, List.findSome?_append] at hq ⊢
    rw [hq, Option.none_or]
    simp
  · exact ⟨ρ, lookupStdTraceMemo_of_insert hq⟩

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Memoized keys stay memoized. -/
theorem MemoKey.insert
    {memo : List (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))}
    {κ : GKey StmtIn pSpec U δ}
    (h : MemoKey (δ := δ) memo κ)
    (q : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (r : Vector U (verifierMessageSize (pSpec := pSpec) q.roundIdx)) :
    MemoKey (δ := δ) (insertStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      memo q r) κ := by
  obtain ⟨out, ρ, hlk, hkey⟩ := h
  exact ⟨out, ρ, lookupStdTraceMemo_of_insert hlk, hkey⟩

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- The key just inserted is memoized. -/
theorem MemoKey.insert_self
    (memo : List (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    (q : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (r : Vector U (verifierMessageSize (pSpec := pSpec) q.roundIdx)) :
    MemoKey (δ := δ) (insertStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U) memo q r)
      (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q) :=
  let ⟨ρ, hρ⟩ := lookupStdTraceMemo_insert_self memo q r
  ⟨q, ρ, hρ, rfl⟩

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- **A memo miss is a miss at the key too**, by injectivity of `backtrackOutputGKey`. -/
theorem not_memoKey_of_lookup_eq_none
    {memo : List (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (h : lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U) memo out = none) :
    ¬ MemoKey (δ := δ) memo
      (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out) := by
  rintro ⟨out₂, ρ₂, hlk, hkey⟩
  have hout : out₂ = out := backtrackOutputGKey_injective hkey
  subst hout
  rw [h] at hlk
  exact absurd hlk (by simp)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- The two ways of failing to be memoized after an insertion. -/
theorem not_memoKey_insert
    {memo : List (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))}
    {κ : GKey StmtIn pSpec U δ}
    {q : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    {r : Vector U (verifierMessageSize (pSpec := pSpec) q.roundIdx)}
    (h : ¬ MemoKey (δ := δ) (insertStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      memo q r) κ) :
    ¬ MemoKey (δ := δ) memo κ ∧
      backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q ≠ κ := by
  refine ⟨fun hk => h (hk.insert q r), fun hq => h ?_⟩
  rw [← hq]
  exact MemoKey.insert_self memo q r

variable [DecidableEq (GKey StmtIn pSpec U δ)]

namespace BlockPool
omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, VCVCompatible (pSpec.Message i)] in
/-- **Keys are independent under `materialize`**: materializing `κ` leaves every other key's drawn
prefix alone. -/
theorem materialize_run_apply_of_ne
    {κ κ' : GKey StmtIn pSpec U δ} {pool : Poolₗ}
    {p : Vector U (verifierMessageSize (pSpec := pSpec) κ.1) × Poolₗ}
    (hp : p ∈ support ((BlockPool.materialize (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      (δ := δ) κ).run pool)) (hne : κ' ≠ κ) : p.2 κ' = pool κ' := by
  classical
  rw [BlockPool.materialize_eq, StateT.run_bind] at hp
  obtain ⟨q, hq, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  exact BlockPool.extend_run_apply_of_ne hq hne

end BlockPool

/-- **The memo-versus-pool invariant.**  Every `BackTrack` output already memoized in
`tr_std^LA` has a saturated key in the pool, and the memoized `ρ̂ᵢ` is that key's read-out. -/
def StdMemoPool (st : StdStateₗ) (pool : Poolₗ) : Prop :=
  ∀ (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      (rhoHat : Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx)),
    lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U) st.trStdLA out = some rhoHat →
      blockCount (U := U) (δ := δ) (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U) out)
        ≤ (pool (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          out)).length
      ∧ rhoHat = BlockPool.blocksToVerifierMessage (U := U) out.roundIdx
          (pool (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out))

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- **The invariant holds at the start.**  `StdTrace` starts with an empty `tr_std^LA`. -/
theorem stdMemoPool_init (pool : Poolₗ) :
    StdMemoPool (⟨[], []⟩ : StdStateₗ) pool := by
  classical
  intro out rhoHat h
  exact absurd h (by simp [lookupStdTraceMemo])

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- **The invariant survives an entry that is not memoized.**  `StdTraceState.appendEntry`
touches `tr_std` only. -/
theorem stdMemoPool_appendEntry {st : StdStateₗ} {pool : Poolₗ} (h : StdMemoPool st pool)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (rhoHat : Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx)) :
    StdMemoPool (st.appendEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out rhoHat) pool :=
  h

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- **The memo lookup after one insertion.**  `lookupStdTraceMemo` is a `findSome?`, so an
insertion at the end is only consulted when the older memo has nothing to say. -/
theorem lookupStdTraceMemo_insert
    (memo : List (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    (q : StdTraceQuery (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (r : Vector U (verifierMessageSize (pSpec := pSpec) q.roundIdx))
    (q₂ : StdTraceQuery (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    {rhoHat₂ : Vector U (verifierMessageSize (pSpec := pSpec) q₂.roundIdx)}
    (hlk : lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      (insertStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U) memo q r) q₂
      = some rhoHat₂) :
    lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U) memo q₂ = some rhoHat₂
      ∨ ∃ h : q = q₂, rhoHat₂ = h ▸ r := by
  classical
  rw [insertStdTraceMemo] at hlk
  simp only [lookupStdTraceMemo, List.findSome?_append, List.findSome?_cons,
    List.findSome?_nil] at hlk ⊢
  rcases hm : List.findSome? (fun entry =>
      if hEq : entry.query = q₂ then some (hEq ▸ entry.response) else none) memo with _ | w
  · rw [hm, Option.none_or] at hlk
    by_cases hq : q = q₂
    · rw [dite_eq_left hq] at hlk
      exact Or.inr ⟨hq, (Option.some.inj hlk).symm⟩
    · rw [dite_eq_right hq] at hlk
      exact absurd hlk (by simp)
  · rw [hm, Option.some_or] at hlk
    exact Or.inl (by rw [hm, hlk])

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, VCVCompatible (pSpec.Message i)] in
/-- **The fold's invariant is restored at a memo miss**, which memoizes the value
`BlockPool.materialize` hands out and saturates its key. -/
theorem stdMemoPool_appendMemoAndEntry {st : StdStateₗ} {pool : Poolₗ}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    {p : Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx) × Poolₗ}
    (h : StdMemoPool (pSpec := pSpec) st pool)
    (hp : p ∈ support ((BlockPool.materialize (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      (δ := δ) (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec)
        (U := U) out)).run pool)) :
    StdMemoPool (pSpec := pSpec)
      (st.appendMemoAndEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out p.1) p.2 := by
  intro out₂ rhoHat₂ hlk
  rcases lookupStdTraceMemo_insert st.trStdLA out p.1 out₂ hlk with hold | ⟨hEq, hrho⟩
  · obtain ⟨hsat, hread⟩ := h out₂ rhoHat₂ hold
    have hprefix := BlockPool.materialize_run_isPrefix hp (backtrackOutputGKey out₂)
    refine ⟨hsat.trans hprefix.length_le, ?_⟩
    exact hread.trans (BlockPool.blocksToVerifierMessage_of_prefix
      (backtrackOutputGKey out₂) hprefix hsat).symm
  · subst hEq
    refine ⟨?_, ?_⟩
    · rw [BlockPool.materialize_run_length hp]
      exact le_max_left _ _
    · exact hrho.trans (BlockPool.materialize_run_fst_eq hp)

variable (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
  (dsTrΔ : TraceNabla T_H T_P StmtIn U) (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
  (depthBound : ℕ)
/-- **The pool's chain data at the keys the replay has not memoized.**  For some anchor
assignment: no key holds more than `blockCount` blocks; an un-memoized anchored key's drawn
prefix is the rate segments of its anchor's forward chain; and an un-memoized in-image firing at a
logged forward query has a drawn key anchored at that query's input. -/
def MissChainReady (log : RealLogₗ) (memo : Memoₗ) (pool : Poolₗ) : Prop :=
  ∃ keyState : GKey StmtIn pSpec U δ →
      Option (CanonicalSpongeState U),
    (∀ κ : GKey StmtIn pSpec U δ,
        (pool κ).length ≤ blockCount (U := U) (δ := δ) κ) ∧
    (∀ (κ : GKey StmtIn pSpec U δ),
        ¬ MemoKey (δ := δ) memo κ →
        ∀ s₀ : CanonicalSpongeState U, keyState κ = some s₀ →
          (∀ (j : ℕ) (b : Vector U (SpongeSize.R U)), BlockPool.drawn pool κ j = some b →
              ∃ t : CanonicalSpongeState U,
                ChainStates (U := U) dsTrΔ.p s₀ (j + 1) = some t ∧ t.rateSegment = b) ∧
            (ChainStates (U := U) dsTrΔ.p s₀ ((pool κ).length + 1) = none ∨
              (pool κ).length = blockCount (U := U) (δ := δ) κ)) ∧
    (∀ (tag : SourceTag) (sIn : CanonicalSpongeState U)
        (rr : duplexSpongeOracle StmtIn U (.inr (.inl sIn)))
        (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)),
      (tag, ⟨.inr (.inr (.inl sIn)), rr⟩) ∈ log →
      backTrackFwd (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
        dsTrace dsTrΔ h_trΔ sIn depthBound = .some out →
      stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true →
      ¬ MemoKey (δ := δ) memo (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec)
        (U := U) out) →
      pool (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec)
        (U := U) out) ≠ [] ∧
        keyState (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec)
          (U := U) out) = some sIn)

/-- **The duplex-sponge trace the `StdTrace` replay of a real log runs at**: the log's
duplex-sponge part, from which `tr_∇` and the depth bound are also computed. -/
abbrev logDSTrace (log : RealLogₗ) : QueryLog (duplexSpongeOracle StmtIn U) :=
  dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) (TaggedQueryLog.untagged log)

/-- `tr_∇` at `logDSTrace log`: `TraceTransform.stdTraceDelta`, the forward-only re-index. -/
abbrev logTrDelta (log : RealLogₗ) : TraceNabla T_H T_P StmtIn U :=
  stdTraceDelta (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (U := U)
    (logDSTrace (oSpec := oSpec) (U := U) log)

/-- **The ghost's pool is chain-ready at the `StdTrace`-time `tr_∇`**: at every related non-bad
pair `(s, s')`, `MissChainReady` holds for `s'.log`, the empty memo and `s.pool`. -/
def GhostMissChainReady : Prop :=
  ∀ (s : GhostStateₗ) (s' : RealStateₗ), GhostRel s s' → ¬ ghostBad s →
    MissChainReady (oSpec := oSpec) (δ := δ) (pSpec := pSpec) (StmtIn := StmtIn) (U := U)
      (logDSTrace (oSpec := oSpec) (U := U) s'.log)
      (logTrDelta (T_H := T_H) (T_P := T_P) (oSpec := oSpec) s'.log)
      (TraceNabla.ofQueryLogForwardOnly_isSubset _)
      ((logDSTrace (oSpec := oSpec) (U := U) s'.log).length + 1) s'.log [] s.pool

/-- **The anchoring converse.**  At a related non-bad pair and for any anchor assignment
satisfying `GhostPoolChain`, a forward entry of the real log at which the `StdTrace` replay's
`backTrackFwd` fires an in-image output has that output's key drawn from and anchored at the
entry's input state. -/
def GhostFiringAnchored : Prop :=
  ∀ (s : GhostStateₗ) (s' : RealStateₗ), GhostRel s s' → ¬ ghostBad s →
    ∀ st : GhostDSₗ, s.ds = some st →
      ∀ keyState : GKey StmtIn pSpec U δ →
          Option (CanonicalSpongeState U),
        GhostPoolChain (T_H := T_H) (T_P := T_P) keyState s.pool st →
        ∀ (tag : SourceTag) (sIn : CanonicalSpongeState U)
            (rr : duplexSpongeOracle StmtIn U (.inr (.inl sIn)))
            (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)),
          (tag, ⟨.inr (.inr (.inl sIn)), rr⟩) ∈ s'.log →
          backTrackFwd (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
            (logDSTrace (oSpec := oSpec) (U := U) s'.log)
            (logTrDelta (T_H := T_H) (T_P := T_P) (oSpec := oSpec) s'.log)
            (TraceNabla.ofQueryLogForwardOnly_isSubset _) sIn
            ((logDSTrace (oSpec := oSpec) (U := U) s'.log).length + 1) = .some out →
          stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true →
          s.pool (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec)
              (U := U) out) ≠ [] ∧
            keyState (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec)
              (U := U) out) = some sIn

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- **The coin law under a continuation.**  If `LookAhead` has the law of `materialize`, it keeps
that law under any `OptionT` continuation. -/
theorem evalDist_memoMiss_run_of_law {α : Type} {trΔp : T_P} {sIn : CanonicalSpongeState U}
    {κ : GKey StmtIn pSpec U δ} {pool : Poolₗ}
    (k : ExperimentOutput (Vector U (verifierMessageSize (pSpec := pSpec) κ.1)) → UnitSampleM U α)
    (hlaw : (letI : MeasurableSpace
                 (ExperimentOutput (Vector U (verifierMessageSize (pSpec := pSpec) κ.1))) := ⊤
      𝒟[simulateQ (d2sUnitSampleImpl (U := U))
        (lookAhead (pSpec := pSpec) (U := U) trΔp sIn κ.1)]
      = 𝒟[(BlockPool.materialize (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)
            κ).run' pool >>= fun v => (pure (ExperimentOutput.some v) : ProbComp _)])) :
    (letI : MeasurableSpace (Option α) := ⊤
    𝒟[simulateQ (d2sUnitSampleImpl (U := U))
        ((do
          let r ← (liftM (lookAhead (pSpec := pSpec) (U := U) trΔp sIn κ.1) :
            UnitSampleM U (ExperimentOutput (Vector U (verifierMessageSize (pSpec := pSpec) κ.1))))
          k r).run)]
      = 𝒟[(BlockPool.materialize (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)
            κ).run' pool >>= fun v =>
          simulateQ (d2sUnitSampleImpl (U := U)) (k (ExperimentOutput.some v)).run]) := by
  let _ : MeasurableSpace (Option α) := ⊤
  erw [OptionT.run_bind_lift]
  rw [simulateQ_bind]
  refine (((evalDistEq_iff_evalDist_eq.mpr hlaw).bind_left _).evalDist_eq).trans ?_
  simp only [bind_assoc, pure_bind]

open ReplaySource
omit [∀ i, VCVCompatible (pSpec.Challenge i)]
local notation "Out" => BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "Std" => StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "Log" => TaggedQueryLog (oSpec + gSpec (U := U) StmtIn pSpec δ)
local notation "NativeLog" => TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)
local notation "Key" => GKey StmtIn pSpec U δ
local notation "Pool" => BlockPool StmtIn pSpec U δ
local notation "keyOf" => backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

/-! ## Replay preserves untouched source cells -/

/-- Memoized cells agree with their answers; every other cell is the base pool's cell. -/
def FrozenAt (base : Pool) (st : Std) (pool : Pool) : Prop :=
  StdMemoPool (pSpec := pSpec) st pool ∧
    ∀ κ, ¬ MemoKey (δ := δ) st.trStdLA κ → pool κ = base κ

omit [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- An empty memo leaves every source cell untouched. -/
theorem frozen_init (base : Pool) : FrozenAt base (⟨[], []⟩ : Std) base :=
  ⟨stdMemoPool_init _, fun _ _ => rfl⟩

omit [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- A memo hit changes only the emitted standard trace. -/
theorem FrozenAt.hit {base pool : Pool} {st : Std} (h : FrozenAt base st pool)
    (out : Out) (rho : Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx)) :
    FrozenAt base (st.appendEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out rho) pool :=
  ⟨stdMemoPool_appendEntry h.1 out rho, h.2⟩

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- A materialization changes only the key that becomes memoized. -/
theorem FrozenAt.miss {base pool : Pool} {st : Std} (h : FrozenAt base st pool)
    (out : Out) (p : Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx) × Pool)
    (hp : p ∈ support ((BlockPool.materialize (keyOf out)).run pool)) :
    FrozenAt base (st.appendMemoAndEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out p.1)
      p.2 := by
  refine ⟨stdMemoPool_appendMemoAndEntry h.1 hp, ?_⟩
  intro κ hκ
  obtain ⟨hold, hne⟩ := not_memoKey_insert hκ
  exact (BlockPool.materialize_run_apply_of_ne hp (Ne.symm hne)).trans (h.2 κ hold)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- A materialization response depends only on its selected pool cell. -/
theorem materialize_response_eq_of_cell_eq (κ : Key) (pool base : Pool)
    (h : pool κ = base κ) :
    (BlockPool.materialize κ).run' pool = (BlockPool.materialize κ).run' base := by
  simp only [BlockPool.materialize_run', h]

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- An un-memoized key has its base-pool materialization response. -/
theorem FrozenAt.response_at_miss {base pool : Pool} {st : Std} (h : FrozenAt base st pool)
    (out : Out) (hm : lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      st.trStdLA out = none) :
    (BlockPool.materialize (keyOf out)).run' pool =
      (BlockPool.materialize (keyOf out)).run' base :=
  materialize_response_eq_of_cell_eq _ _ _ (h.2 _ (not_memoKey_of_lookup_eq_none hm))

variable (trace : QueryLog (duplexSpongeOracle StmtIn U))
  (table : TraceNabla T_H T_P StmtIn U) (cover : table.IsSubsetOfQueryLog trace) (depth : ℕ)

/-! ## Exact pool interpretation and source coverage -/

/-- Materialization interpreter of the replay actions; abort actions abort. -/
def poolImpl : QueryImpl (ActionSpec (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))
    (StateT Pool (OptionT ProbComp)) := ⟨fun
  | .inl _ => failure
  | .inr (_, out) => StateT.mk fun pool =>
    OptionT.lift ((BlockPool.materialize (keyOf out)).run pool)⟩

/-- Under the pool interpretation, one replay event is the `poolRebuild` of that entry's key
emission, provided its `BackTrack` does not err. -/
theorem pool_event_exact (te : SourceTag × Sigma (oSpec + duplexSpongeOracle StmtIn U))
    (noerr : NoBackTrackErr (pSpec := pSpec) (δ := δ) (oSpec := oSpec)
      trace table cover depth [te]) (pool : Pool) :
    (((simulateQ (poolImpl (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))
      (eventProgram trace table cover depth te)).run pool).run) =
      some <$> ((poolRebuild (stdTraceKeyLogEntry (pSpec := pSpec) (oSpec := oSpec) (δ := δ)
        trace table cover depth te).toList).run pool) := by
  rcases te with ⟨tag, q, r⟩
  rcases q with qa | stmt | input | output
  · simp [eventProgram, stdTraceKeyLogEntry, poolRebuild_cons_ambient]
  · simp [eventProgram, stdTraceKeyLogEntry]
  · cases hb : backTrackFwd (δ := δ) (pSpec := pSpec) trace table cover input depth with
    | err => exact (noerr tag input r (by simp) hb).elim
    | noResult => simp [eventProgram, hb, stdTraceKeyLogEntry]
    | some out =>
      cases hi : stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out with
      | false => simp [eventProgram, hb, hi, stdTraceKeyLogEntry]
      | true =>
        simp only [eventProgram, hb, hi, ite_true, simulateQ_bind, simulateQ_HasQuery_query,
          simulateQ_pure, StateT.run_bind, poolImpl, StateT.run_mk, OptionT.run_bind,
          OptionT.lift, OptionT.run_mk, Option.elimM, stdTraceKeyLogEntry, Option.toList_some,
          poolRebuild_cons_key, poolRebuild_nil, StateT.run_pure]
        simp only [OptionT.run_pure]
        change ((do
          let r ← (BlockPool.materialize (keyOf out)).run pool
          pure (some r)) >>= fun o => o.elim (pure none) (fun r =>
            pure (some (([(tag, ⟨.inr (keyOf out), r.1⟩)] : Log), r.2)))) = _
        rw [LawfulMonad.bind_assoc]
        simp only [pure_bind, Option.elim_some, map_eq_bind_pure_comp, bind_assoc,
          Function.comp_apply]
  · simp [eventProgram, stdTraceKeyLogEntry]

/-- Under the pool interpretation and without `BackTrack` errors, the whole replay source is the
`poolRebuild` of the log's key emission, final pool and repeated keys included. -/
theorem pool_program_exact (log : NativeLog)
    (noerr : NoBackTrackErr (pSpec := pSpec) (δ := δ) (oSpec := oSpec)
      trace table cover depth log) (pool : Pool) :
    (((simulateQ (poolImpl (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))
      (program trace table cover depth log)).run pool).run) =
      some <$> ((poolRebuild (stdTraceKeyLog (pSpec := pSpec) (oSpec := oSpec) (δ := δ)
        trace table cover depth log)).run pool) := by
  induction log generalizing pool with
  | nil => simp [program]
  | cons te rest ih =>
    have headNoErr : NoBackTrackErr (pSpec := pSpec) (δ := δ) (oSpec := oSpec)
        trace table cover depth [te] :=
      fun tag input r hm => noerr tag input r (List.mem_cons.mpr (Or.inl (by simpa using hm)))
    have tailNoErr : NoBackTrackErr (pSpec := pSpec) (δ := δ) (oSpec := oSpec)
        trace table cover depth rest :=
      fun tag input r hm => noerr tag input r (List.mem_cons_of_mem _ hm)
    have hs : stdTraceKeyLog (pSpec := pSpec) (oSpec := oSpec) (δ := δ)
        trace table cover depth (te :: rest) =
        (stdTraceKeyLogEntry (pSpec := pSpec) (oSpec := oSpec) (δ := δ)
          trace table cover depth te).toList ++
          stdTraceKeyLog (pSpec := pSpec) (oSpec := oSpec) (δ := δ)
            trace table cover depth rest := by
      change stdTraceKeyLog (pSpec := pSpec) (oSpec := oSpec) (δ := δ)
        trace table cover depth ([te] ++ rest) = _
      rw [stdTraceKeyLog_append (pSpec := pSpec) (δ := δ),
        stdTraceKeyLog_singleton (pSpec := pSpec) (δ := δ)]
    simp only [program, simulateQ_bind, StateT.run_bind, OptionT.run_bind, Option.elimM,
      pool_event_exact trace table cover depth te headNoErr, map_eq_bind_pure_comp,
      bind_assoc, Function.comp_apply]
    rw [hs, poolRebuild_append]
    simp only [StateT.run_bind, StateT.run_pure, bind_assoc]
    refine bind_congr fun head => ?_
    simp only [pure_bind, Option.elim_some, ih tailNoErr]
    simp only [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun tail => ?_
    simp

open Classical in
omit [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- Every action of an actual safe event carries its source occurrence. -/
theorem event_good (log : NativeLog)
    (noerr : NoBackTrackErr (pSpec := pSpec) (δ := δ) (oSpec := oSpec)
      trace table cover depth log)
    (te : SourceTag × Sigma (oSpec + duplexSpongeOracle StmtIn U)) (hmem : te ∈ log) :
    IsQueryBoundP (eventProgram trace table cover depth te)
      (fun q => ¬ GoodRequest (pSpec := pSpec) (δ := δ) trace table cover depth log q) 0 := by
  classical
  rcases te with ⟨tag, q, r⟩
  rcases q with qa | stmt | input | output
  · simp [eventProgram]
  · simp [eventProgram]
  · cases hb : backTrackFwd (δ := δ) (pSpec := pSpec) trace table cover input depth with
    | err => exact (noerr tag input r hmem hb).elim
    | noResult => simp [eventProgram, hb]
    | some out =>
      cases hi : stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out with
      | false => simp [eventProgram, hb, hi]
      | true =>
        have hg : GoodRequest (pSpec := pSpec) (δ := δ)
            trace table cover depth log (.inr (input, out)) :=
          ⟨tag, r, hmem, hb, hi⟩
        simpa [eventProgram, hb, hi] using hg
  · simp [eventProgram]

open Classical in
omit [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- The full safe replay queries only actions certified by the actual native log. -/
theorem program_good (log : NativeLog)
    (noerr : NoBackTrackErr (pSpec := pSpec) (δ := δ) (oSpec := oSpec)
      trace table cover depth log) :
    IsQueryBoundP (program trace table cover depth log)
      (fun q => ¬ GoodRequest (pSpec := pSpec) (δ := δ) trace table cover depth log q) 0 := by
  classical
  suffices h : ∀ seg : NativeLog, (∀ te ∈ seg, te ∈ log) →
      IsQueryBoundP (program trace table cover depth seg)
        (fun q => ¬ GoodRequest (pSpec := pSpec) (δ := δ) trace table cover depth log q) 0 from
    h log (fun _ h => h)
  intro seg hsub
  induction seg with
  | nil => simp [program]
  | cons te rest ih =>
    simp only [program]
    refine isQueryBoundP_bind (n := 0) (m := 0)
      (event_good trace table cover depth log noerr te (hsub te (by simp))) fun _ _ => ?_
    refine isQueryBoundP_bind (n := 0) (m := 0)
      (ih (fun e he => hsub e (List.mem_cons_of_mem _ he))) fun _ _ => ?_
    simp

/-! ## One actual materialization joint, composed through the common source -/

/-- At every certified replay action, `LookAhead` has the law of materializing its key at the
fixed base pool. -/
def SourceLaw (log : NativeLog) (base : Pool) : Prop :=
  ∀ input (out : Out),
    GoodRequest (pSpec := pSpec) (δ := δ) trace table cover depth log (.inr (input, out)) →
    (letI : MeasurableSpace
        (ExperimentOutput (Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx))) := ⊤
    letI : MeasurableSpace
        (ExperimentOutput (Vector U (verifierMessageSize (pSpec := pSpec) (keyOf out).1))) := ⊤
    𝒟[simulateQ (d2sUnitSampleImpl (U := U))
      (lookAhead (pSpec := pSpec) (U := U) table.p input out.roundIdx)] =
    𝒟[(BlockPool.materialize (keyOf out)).run' base >>= fun rho =>
      (pure (ExperimentOutput.some rho) : ProbComp _)])

/-- One replay action couples the exact native memo interpreter with a full pool materialization. -/
theorem action_coupled (log : NativeLog) (base : Pool)
    (hlaw : SourceLaw trace table cover depth log base)
    (q : (ActionSpec (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)).Domain)
    (hg : GoodRequest (pSpec := pSpec) (δ := δ) trace table cover depth log q)
    (st : Std) (pool : Pool) (hs : FrozenAt base st pool) :
    RelTriple
      ((((nativeMemoImpl (StmtIn := StmtIn) (δ := δ) table q).run st).run))
      ((((poolImpl (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) q).run pool).run))
      (SuccessfulResultRelation (FrozenAt base)) := by
  rcases q with abort | ⟨input, out⟩
  · exact False.elim hg
  · cases hm : lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      st.trStdLA out with
    | some rho =>
      obtain ⟨hsat, hread⟩ := hs.1 out rho hm
      have hpool := BlockPool.materialize_run_of_blockCount_le (keyOf out) pool hsat
      change _ = pure (BlockPool.blocksToVerifierMessage (U := U) out.roundIdx
        (pool (keyOf out)), pool) at hpool
      rw [← hread] at hpool
      simp only [nativeMemoImpl, memoImpl, StateT.run_mk, hm, OptionT.run_pure,
        simulateQ_pure, OptionT.run_mk, poolImpl, hpool]
      exact relTriple_pure_pure ⟨rho, _, pool, rfl, rfl, hs.hit out rho⟩
    | none =>
      let : MeasurableSpace
          (Option ((ActionSpec (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)).Range
            (.inr (input, out)) × Std)) := ⊤
      have hcurrent := hlaw input out hg
      rw [← hs.response_at_miss out hm] at hcurrent
      let cont : ExperimentOutput (Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx)) →
          UnitSampleM U (Vector U (verifierMessageSize out.roundIdx) × Std)
        | .err => failure
        | .noResult => failure
        | .some rho => pure (rho, st.appendMemoAndEntry
            (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out rho)
      have hstep : (memoImpl (StmtIn := StmtIn) (δ := δ) table (.inr (input, out))).run st =
          (do
            let r ← (liftM (lookAhead (pSpec := pSpec) (U := U) table.p input out.roundIdx) :
              UnitSampleM U (ExperimentOutput (Vector U (verifierMessageSize out.roundIdx))))
            cont r) := by
        simp only [memoImpl, StateT.run_mk, hm]
        refine bind_congr fun result => ?_
        cases result <;> rfl
      have hcoin := evalDist_memoMiss_run_of_law (trΔp := table.p) (sIn := input)
        (κ := keyOf out) (pool := pool) cont hcurrent
      refine MeasureRelational.relTriple_of_joint_of_finite (spec₃ := unifSpec)
        ((BlockPool.materialize (keyOf out)).run pool >>= fun p =>
          pure (some (p.1, st.appendMemoAndEntry
              (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out p.1), some p))
        (evalDistEq_iff_evalDist_eq.mpr ?_) (evalDistEq_iff_evalDist_eq.mpr ?_) ?_
      · change _ = 𝒟[simulateQ (d2sUnitSampleImpl (U := U))
          (((memoImpl (StmtIn := StmtIn) (δ := δ) table (.inr (input, out))).run st).run)]
        rw [hstep]
        refine Eq.trans ?_ hcoin.symm
        simp only [StateT.run', map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        simp only [cont, OptionT.run_pure, simulateQ_pure]
        rfl
      · simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
          poolImpl, StateT.run_mk, OptionT.lift, OptionT.run_mk]
        rfl
      · intro z hz
        obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        rw [mem_support_pure_iff] at hz
        subst hz
        exact ⟨p.1, _, p.2, rfl, rfl, hs.miss out p hp⟩

/-- The source law from a chain-readiness certificate at the empty memo, given at most one
successor candidate at every state. -/
theorem sourceLaw_of_initial_ready (log : NativeLog) (base : Pool)
    (hready : MissChainReady (oSpec := oSpec) (δ := δ) (pSpec := pSpec)
      trace table cover depth log [] base)
    (hsub : ∀ s : CanonicalSpongeState U,
      (successorCandidates (T_P := T_P) (U := U) table.p s).length ≤ 1) :
    SourceLaw trace table cover depth log base := by
  intro input out ⟨tag, rr, hmem, hbt, himg⟩
  classical
  obtain ⟨keyState, hlen, hchain, hfire⟩ := hready
  have hnm : ∀ κ, ¬ MemoKey (δ := δ) ([] : List
      (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))) κ := by
    rintro κ ⟨q, rho, hm, _⟩
    simp [lookupStdTraceMemo] at hm
  obtain ⟨hne, hks⟩ := hfire tag input rr out hmem hbt himg (hnm _)
  refine evalDist_simulateQ_lookAhead_eq_materialize_of_poolChain
    (κ := backtrackOutputGKey out) (s₀ := input) (pool := base)
    (keyState := Function.update (fun _ => none) (backtrackOutputGKey out)
      (keyState (backtrackOutputGKey out))) ⟨?_, hlen⟩ ?_ ?_ hsub hne
  · intro κ s₀ hks₀ j b hb
    by_cases heq : κ = backtrackOutputGKey out
    · subst heq
      rw [Function.update_self] at hks₀
      exact (hchain _ (hnm _) s₀ hks₀).1 j b hb
    · rw [Function.update_of_ne heq] at hks₀
      simp at hks₀
  · intro s₀ hks₀
    rw [Function.update_self] at hks₀
    exact (hchain _ (hnm _) s₀ hks₀).2
  · rw [Function.update_self]
    exact hks

/-- A whole replay source preserves the complete final memo/pool relation and common log. -/
theorem program_coupled (log : NativeLog) (base : Pool)
    (noerr : NoBackTrackErr (pSpec := pSpec) (δ := δ) (oSpec := oSpec)
      trace table cover depth log)
    (hlaw : SourceLaw trace table cover depth log base) (st : Std) (pool : Pool)
    (hs : FrozenAt base st pool) :
    RelTriple
      (((simulateQ (nativeMemoImpl (StmtIn := StmtIn) (δ := δ) table)
        (program trace table cover depth log)).run st).run)
      (((simulateQ (poolImpl (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))
        (program trace table cover depth log)).run pool).run)
      (SuccessfulResultRelation (FrozenAt base)) := by
  classical
  exact relTriple_simulateQ_stateT_optionT_of_success _ _ _
    (GoodRequest (pSpec := pSpec) (δ := δ) trace table cover depth log)
    (action_coupled trace table cover depth log base hlaw)
    _ (program_good trace table cover depth log noerr) st pool hs

/-! ## The trace law -/

/-- **The trace law** (`TraceLawCore`), from chain-readiness of the ghost's pool and key-log
agreement, through the common replay source. -/
theorem traceLawCore_of_ghostChain {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
    (hghost : GhostMissChainReady (oSpec := oSpec) (δ := δ) (pSpec := pSpec)
      (StmtIn := StmtIn) (U := U) (T_H := T_H) (T_P := T_P))
    (hkeys : RealKeyLogEqGhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
      (U := U) (δ := δ) (T_H := T_H) (T_P := T_P)) :
    TraceLawCore (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
      (U := U) (δ := δ) (T_H := T_H) (T_P := T_P) := by
  intro s t s' hR hbad hpool hlog
  let trace := logDSTrace (oSpec := oSpec) (U := U) s'.log
  let table := logTrDelta (T_H := T_H) (T_P := T_P) (oSpec := oSpec) s'.log
  let cover : table.IsSubsetOfQueryLog trace := TraceNabla.ofQueryLogForwardOnly_isSubset _
  let depth := trace.length + 1
  have hsource := sourceLaw_of_initial_ready trace table cover depth s'.log s.pool
    (hghost s s' hR hbad)
    -- Successor uniqueness follows from ¬E and table inclusion.
    (successorCandidates_subsingleton_of_not_E _ _ (not_E_dsTraceOfLog_of_ghostRel hR hbad)
      (TraceNabla.ofQueryLogForwardOnly_isSubset _))
  have noerr := noBackTrackErr_holds s s' hR hbad
  have hc := program_coupled trace table cover depth s'.log s.pool noerr hsource
    (⟨[], []⟩ : Std) s.pool (frozen_init s.pool)
  let f :
    Option (Log × Std) → TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec) :=
    fun o => (o.map fun r => hyb1TraceTranslationList (Salt := Salt) r.1).getD []
  let g :
    Option (Log × Pool) → TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec) :=
    fun o => (o.map fun r => hyb1TraceTranslationList (Salt := Salt) r.1).getD []
  have hc' := relTriple_map (R := EqRel _) (f := f) (g := g)
    (relTriple_post_mono hc (by
      rintro a b ⟨v, st, pool, rfl, rfl, _⟩
      rfl))
  rw [pool_program_exact trace table cover depth s'.log noerr] at hc'
  have he := evalDistEq_iff_evalDist_eq.mp (evalDistEq_of_relTriple_eqRel hc')
  rw [realTraceRun, native_canonical, Functor.map_map]
  rw [ghostCompleteLog_eq, hpool, hlog, ← hkeys s s' hR hbad,
    realKeyLog, realKeyLogOn, StateT.run', ← Functor.map_map]
  simp only [Functor.map_map, f, g, Option.map_some, Option.getD_some] at he
  convert he.symm using 1
  simp only [Functor.map_map]
  rfl

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
