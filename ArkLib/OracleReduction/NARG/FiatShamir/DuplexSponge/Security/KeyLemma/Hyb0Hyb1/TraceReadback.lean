/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ReplaySource

/-!
# `StdTrace` replay and block-pool readback

The ghost's completed log is the readback `poolRebuild` of its logged keys from the completed
pool. The file states the trace law `TraceLawCore` and proves its key-log half: the `StdTrace`
scan of the real log emits exactly the ghost's keys.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Hyb0Hyb1

noncomputable section

/-! ## Sequential materialization and final-pool readback -/

section PoolReadback

/-! ### Read-back stability, and what `materialize` leaves behind -/

section ReadBack

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : ℕ}

namespace BlockPool

omit [VCVCompatible U] in
/-- **Read-back stability, prefix form.**  A key that already holds its `L_V(i)` rate blocks
reads back the same `gᵢ`-answer however much the pool grows afterwards: `blocksToVerifierMessage`
keeps only the first `ℓ_V(i) ≤ L_V(i)·r` units. -/
theorem blocksToVerifierMessage_of_prefix
    (κ : GKey StmtIn pSpec U δ)
    {bs bs' : List (Vector U (SpongeSize.R U))} (hpre : bs <+: bs')
    (h : blockCount (U := U) (δ := δ) κ ≤ bs.length) :
    blocksToVerifierMessage (U := U) κ.1 bs' = blocksToVerifierMessage (U := U) κ.1 bs := by
  obtain ⟨cs, rfl⟩ := hpre
  exact blocksToVerifierMessage_append κ.1 bs cs
    (le_trans (verifierMessageSize_le_blockCount_mul_R κ) (Nat.mul_le_mul_right _ h))

variable [DecidableEq (GKey StmtIn pSpec U δ)]

/-- **`materialize` returns exactly what the pool it leaves behind reads back.** -/
theorem materialize_run_fst_eq
    {κ : GKey StmtIn pSpec U δ}
    {pool : BlockPool StmtIn pSpec U δ}
    {q : Vector U (verifierMessageSize (pSpec := pSpec) κ.1) ×
      BlockPool StmtIn pSpec U δ}
    (hq : q ∈ support ((materialize κ).run pool)) :
    q.1 = blocksToVerifierMessage (U := U) κ.1 (q.2 κ) := by
  rw [materialize_run] at hq
  obtain ⟨bs, -, hq⟩ := (mem_support_bind_iff _ _ _).mp hq
  simp only [support_pure, Set.mem_singleton_iff] at hq
  subst hq
  simp

end BlockPool

end ReadBack

/-! ### `poolRebuild`, and the read-back identity -/

section Rebuild

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [DecidableEq StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

/-- The `gᵢ`-keys of a ghost log, in emission order — `GhostState.loggedKeys` as a function of
the log alone. -/
def ghostLogKeys
    (log : GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) :
    List (GKey StmtIn pSpec U δ) :=
  log.filterMap fun e => match e.2 with | .inl _ => none | .inr κ => some κ

omit [DecidableEq StmtIn] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
@[simp] theorem ghostLogKeys_nil :
    ghostLogKeys (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) []
      = [] := rfl

omit [DecidableEq StmtIn] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
theorem ghostLogKeys_cons_ambient (tag : SourceTag) (a : Sigma oSpec)
    (rest : GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) :
    ghostLogKeys ((tag, .inl a) :: rest) = ghostLogKeys rest := rfl

omit [DecidableEq StmtIn] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
theorem ghostLogKeys_cons_key (tag : SourceTag)
    (κ : GKey StmtIn pSpec U δ)
    (rest : GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) :
    ghostLogKeys ((tag, .inr κ) :: rest) = κ :: ghostLogKeys rest := rfl

omit [VCVCompatible U] [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- `GhostState.loggedKeys` is `ghostLogKeys` of the state's log. -/
theorem loggedKeys_eq_ghostLogKeys
    (s : GhostState oSpec StmtIn pSpec U δ T_H T_P) :
    s.loggedKeys = ghostLogKeys s.log := rfl

/-- **The ghost's read-back, resolved in place.** Walk the ghost log; forward an ambient entry
verbatim, and at a `gᵢ`-key run `BlockPool.materialize` *there* and record the answer it returns.
Both sides of the trace law reduce to this normal form. -/
def poolRebuild :
    GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) →
      StateT (BlockPool StmtIn pSpec U δ) ProbComp
        (TaggedQueryLog (oSpec + gSpec (U := U) StmtIn pSpec δ))
  | [] => pure []
  | (tag, .inl a) :: rest => do
      let l ← poolRebuild rest
      pure ((tag, (⟨.inl a.1, a.2⟩ :
        Sigma (oSpec + gSpec (U := U) StmtIn pSpec δ))) :: l)
  | (tag, .inr κ) :: rest => do
      let v ← BlockPool.materialize κ
      let l ← poolRebuild rest
      pure ((tag, (⟨.inr κ, v⟩ :
        Sigma (oSpec + gSpec (U := U) StmtIn pSpec δ))) :: l)

omit [DecidableEq StmtIn] [DecidableEq U] [∀ i, Fintype (pSpec.Message i)]
  [∀ i, DecidableEq (pSpec.Message i)] in
@[simp] theorem poolRebuild_nil :
    poolRebuild (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) []
      = pure [] := rfl

omit [DecidableEq StmtIn] [DecidableEq U] [∀ i, Fintype (pSpec.Message i)]
  [∀ i, DecidableEq (pSpec.Message i)] in
theorem poolRebuild_cons_ambient (tag : SourceTag) (a : Sigma oSpec)
    (rest : GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) :
    poolRebuild ((tag, .inl a) :: rest)
      = (do
          let l ← poolRebuild rest
          pure ((tag, (⟨.inl a.1, a.2⟩ :
            Sigma (oSpec + gSpec (U := U) StmtIn pSpec δ))) :: l)) := rfl

omit [DecidableEq StmtIn] [DecidableEq U] [∀ i, Fintype (pSpec.Message i)]
  [∀ i, DecidableEq (pSpec.Message i)] in
theorem poolRebuild_cons_key (tag : SourceTag)
    (κ : GKey StmtIn pSpec U δ)
    (rest : GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) :
    poolRebuild ((tag, .inr κ) :: rest)
      = (do
          let v ← BlockPool.materialize κ
          let l ← poolRebuild rest
          pure ((tag, (⟨.inr κ, v⟩ :
            Sigma (oSpec + gSpec (U := U) StmtIn pSpec δ))) :: l)) := rfl

omit [DecidableEq StmtIn] [DecidableEq U] [∀ i, DecidableEq (pSpec.Message i)]
  [∀ i, Fintype (pSpec.Message i)] in
/-- **The ghost's two-phase read-back is `poolRebuild`.**  Saturating every logged key with
`BlockPool.completeAll` and then reading every logged key off the final pool is the in-place
`poolRebuild`, as computations, final pool included. -/
theorem ghostCompleteLog_eq_poolRebuild
    (log : GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))
    (pool : BlockPool StmtIn pSpec U δ) :
    (do
        let p ← (BlockPool.completeAll (ghostLogKeys log)).run pool
        pure (ghostLogRebuild p.2 log, p.2))
      = (poolRebuild log).run pool := by
  induction log generalizing pool with
  | nil => simp [ghostLogRebuild, poolRebuild]
  | cons e rest ih =>
      obtain ⟨tag, a | κ⟩ := e
      · rw [ghostLogKeys_cons_ambient, poolRebuild_cons_ambient]
        simp only [StateT.run_bind, ← ih pool, bind_assoc]
        refine bind_congr fun p => ?_
        simp only [StateT.run_pure, pure_bind, ghostLogRebuild, List.map_cons]
      · rw [ghostLogKeys_cons_key, poolRebuild_cons_key, BlockPool.completeAll_cons]
        simp only [StateT.run_bind, bind_assoc]
        refine bind_congr_of_forall_mem_support _ fun q hq => ?_
        simp only [← ih q.2, bind_assoc]
        refine bind_congr_of_forall_mem_support _ fun p hp => ?_
        have hlen := BlockPool.materialize_run_length hq
        have hread : BlockPool.blocksToVerifierMessage (U := U) κ.1 (p.2 κ) = q.1 := by
          rw [BlockPool.materialize_run_fst_eq hq]
          exact BlockPool.blocksToVerifierMessage_of_prefix κ
            (BlockPool.completeAll_run_isPrefix _ _ hp κ) (by omega)
        simp only [StateT.run_pure, pure_bind, ghostLogRebuild, List.map_cons, hread]

omit [∀ i, DecidableEq (pSpec.Message i)] [∀ i, Fintype (pSpec.Message i)] in
/-- **`ghostCompleteLog` in `poolRebuild` normal form.** -/
theorem ghostCompleteLog_eq
    (s : GhostState oSpec StmtIn pSpec U δ T_H T_P) :
    ghostCompleteLog s = (poolRebuild s.log).run' s.pool := by
  have h := ghostCompleteLog_eq_poolRebuild (oSpec := oSpec) s.log s.pool
  change _ = Prod.fst <$> (poolRebuild s.log).run s.pool
  rw [← h, ghostCompleteLog, loggedKeys_eq_ghostLogKeys]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]

end Rebuild

end PoolReadback

/-! ## Deterministic key emission -/

section KeyEmission

open DuplexSpongeFS.Backtrack DuplexSpongeFS.Lookahead

section KeyLog

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type} [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [codec : Codec pSpec U] [∀ i, Fintype (pSpec.Message i)] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-! ### The `++`-homomorphism the phase split needs -/

variable [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible U]
  [DecidableEq (GKey StmtIn pSpec U δ)]

omit [DecidableEq StmtIn] [DecidableEq U] [∀ i, Fintype (pSpec.Message i)]
  [∀ i, DecidableEq (pSpec.Message i)] in
/-- **`poolRebuild` splits along the log**, threading the pool: the second segment starts from
the pool the first leaves behind, and the emitted `gSpec` logs concatenate. -/
theorem poolRebuild_append
    (l₁ l₂ : GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      (δ := δ)) :
    poolRebuild (l₁ ++ l₂)
      = (do
          let a ← poolRebuild l₁
          let b ← poolRebuild l₂
          pure (a ++ b)) := by
  induction l₁ with
  | nil => simp
  | cons e rest ih =>
      obtain ⟨tag, a | κ⟩ := e
      · rw [List.cons_append, poolRebuild_cons_ambient, poolRebuild_cons_ambient, ih]
        simp only [bind_assoc, pure_bind, List.cons_append]
      · rw [List.cons_append, poolRebuild_cons_key, poolRebuild_cons_key, ih]
        simp only [bind_assoc, pure_bind, List.cons_append]

end KeyLog

/-! ### `materialize` on a saturated key -/

section Saturated

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : ℕ}
  [DecidableEq (GKey StmtIn pSpec U δ)]

namespace BlockPool

/-- **Materializing a saturated key is deterministic.**  Nothing is drawn and the pool is
unchanged; the answer is the pool's read-out, as at a `tr_std^LA` memo hit. -/
theorem materialize_run_of_blockCount_le
    (κ : GKey StmtIn pSpec U δ)
    (pool : BlockPool StmtIn pSpec U δ)
    (h : blockCount (U := U) (δ := δ) κ ≤ (pool κ).length) :
    (materialize κ).run pool = pure (blocksToVerifierMessage (U := U) κ.1 (pool κ), pool) := by
  rw [materialize_run, Nat.sub_eq_zero_of_le h, freshList_zero]
  simp

end BlockPool

end Saturated

end KeyEmission

/-! ## Trace-law interfaces and assembly -/

section TraceLaw

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [DecidableEq (GKey StmtIn pSpec U δ)]

local notation "GhostStateₗ" => GhostState oSpec StmtIn pSpec U δ T_H T_P

local notation "RealStateₗ" => RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)

local notation "GhostLogₗ" => GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
  (U := U) (δ := δ)

local notation "RealLogₗ" => TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)

local notation "FSLogₗ" => TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)

/-! ### The statement -/

/-- **The trace law.**  At a `GhostRel`-related pair `(s, s')` with `s` not bad, the salted-FS
trace `Hyb₁`'s line-4 map produces from any ghost state with `s`'s pool and log has the same law
as the trace `Hyb₀`'s line-4 map produces from the real handler's log. -/
def TraceLawCore : Prop :=
  ∀ (s t : GhostStateₗ) (s' : RealStateₗ),
    GhostRel s s' → ¬ ghostBad s → t.pool = s.pool → t.log = s.log →
    (letI : MeasurableSpace FSLogₗ := ⊤
    𝒟[hyb1TraceTranslationList (Salt := Salt) <$> ghostCompleteLog t]
      = 𝒟[realTraceRun (Salt := Salt) (T_H := T_H) (T_P := T_P) (δ := δ) s'])

/-- The `StdTrace` scan's emission list on a *segment* of the real log, against the `StdTrace`
globals of the **whole** real log. -/
def realKeyLogOn (s' : RealStateₗ) (seg : RealLogₗ) : GhostLogₗ :=
  stdTraceKeyLog (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
    (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
    (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) s'.log.untagged)
    (stdTraceDelta (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (U := U)
      (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) s'.log.untagged))
    (TraceNabla.ofQueryLogForwardOnly_isSubset _)
    ((dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) s'.log.untagged).length + 1)
    seg

/-- The `StdTrace` scan's emission list on the whole real log. -/
def realKeyLog (s' : RealStateₗ) : GhostLogₗ :=
  realKeyLogOn (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) s' s'.log

/-- **The key-log half of the trace law: the scan fires exactly where the ghost logged.**  At a
related non-bad pair, the `StdTrace` scan's emission on the real log, as a list of keys and
ambient entries, is the ghost's own log. -/
def RealKeyLogEqGhostLog : Prop :=
  ∀ (s : GhostStateₗ) (s' : RealStateₗ), GhostRel s s' → ¬ ghostBad s →
    realKeyLog (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) s' = s.log

omit [∀ i, VCVCompatible (pSpec.Challenge i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- **`realKeyLog` is `Hyb0Hyb1.scanKeyLog` on the real log.**  Both fix the `StdTrace` globals
from the log's own duplex-sponge part and the depth bound from its length; the only difference is
the `BackTrack` sub-index proof, which is a `Prop`. -/
theorem realKeyLog_eq_scanKeyLog (s' : RealStateₗ) :
    realKeyLog (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) s'
      = scanKeyLog (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) s'.log := rfl

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **The key-log half of the trace law, proved**: it is the key-log clause
`GhostRelLive.keyLog` of the coupling invariant. -/
theorem realKeyLogEqGhostLog_holds :
    RealKeyLogEqGhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
      (U := U) (δ := δ) (T_H := T_H) (T_P := T_P) := by
  intro s s' hR _
  obtain ⟨st, -, hlive⟩ := hR
  rw [realKeyLog_eq_scanKeyLog]
  exact hlive.keyLog

end TraceLaw

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
