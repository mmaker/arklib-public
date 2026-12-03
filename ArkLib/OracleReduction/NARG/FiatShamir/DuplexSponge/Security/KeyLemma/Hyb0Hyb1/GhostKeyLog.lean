/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostRestoreShape

/-!
# The `StdTrace` emission agrees with the ghost log

One step preserves the invariant clause stating that the `StdTrace` scan's key emission on the
real log is the ghost's log, unless the ghost becomes bad.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS DuplexSpongeFS.TraceTransform

noncomputable section

section KeyLogStep

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

-- `show` restates the goal as a definitionally equal face of the ghost handler before a branch
-- scrutinee is rewritten.

local notation "ghostImplₗ" => ghostImpl (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

/-! ## 1. The two codec-image gates agree, as `Bool`s -/

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] [VCVCompatible StmtIn]
  [SpongeUnit U] [SpongeSize U] in
/-- `StdTrace`'s Item 4(a)iii gate and the oracle wrapper's are the same `Bool`
(`Hyb0Hyb1.stdTraceInCodecImage_iff_d2sInCodecImagePredicate`, read as an equality). -/
theorem stdTraceInCodecImage_eq_d2sInCodecImagePredicate
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out
      = d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out := by
  have h := DuplexSpongeFS.Hyb0Hyb1.stdTraceInCodecImage_iff_d2sInCodecImagePredicate
    (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out
  rcases hs : stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out <;>
    rcases hd : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out <;>
    simp_all

/-! ## 2. The new entry, at the ghost's own globals -/

variable {st : GhostDS StmtIn pSpec U δ T_H T_P}
  {s : GhostState oSpec StmtIn pSpec U δ T_H T_P}
  {s' : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)}

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **Prefix stability in the shape one coupling step needs.**  Under `¬E`, `StdTrace`'s replay of
`BackTrack` at a newly logged `p(σ)`, against the whole real log, agrees with the oracle wrapper's
`BackTrack` against its own `tr`/`tr_∇`. -/
theorem backTrackFwd_ghost_eq_stdTrace (hlive : GhostRelLive st s s') (tag : SourceTag)
    {σ y : CanonicalSpongeState U}
    (hE : ¬ E (st.trace ++ [(⟨dsPermQuery σ, y⟩ :
      Sigma (duplexSpongeOracle StmtIn U))])) :
    backTrackFwd (δ := δ) (pSpec := pSpec)
        (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
          (TaggedQueryLog.untagged (s'.log ++ [(tag, (⟨.inr (dsPermQuery σ), y⟩ :
            Sigma (oSpec + duplexSpongeOracle StmtIn U)))])))
        (stdTraceDelta (T_H := T_H) (T_P := T_P) _)
        (TraceNabla.ofQueryLogForwardOnly_isSubset _) σ
        ((dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
          (TaggedQueryLog.untagged (s'.log ++ [(tag, (⟨.inr (dsPermQuery σ), y⟩ :
            Sigma (oSpec + duplexSpongeOracle StmtIn U)))]))).length + 1)
      = backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv σ
        (st.trace.length + 1) := by
  have htr : dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
      (TaggedQueryLog.untagged (s'.log ++ [(tag, (⟨.inr (dsPermQuery σ), y⟩ :
        Sigma (oSpec + duplexSpongeOracle StmtIn U)))]))
      = st.trace ++ [(⟨dsPermQuery σ, y⟩ :
        Sigma (duplexSpongeOracle StmtIn U))] := by
    rw [dsTraceOfLog_untagged_append', dsTraceOfLog_untagged_dsSingleton, hlive.traceEq]
  rw [htr]
  exact DuplexSpongeFS.Hyb0Hyb1.backTrackFwd_stdTrace_eq_of_mirrorsQueryLog (post := [])
    (hE) hlive.mirror (Nat.lt_succ_self _) (Nat.lt_succ_self _)

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **The new entry's emission, evaluated at the ghost's own globals.**  The scan's emission for
the entry a step logs is `stdTraceKeyLogEntry` at the oracle wrapper's pre-step trace and index. -/
theorem scanKeyLogOn_step_eq_ghostEntry (hlive : GhostRelLive st s s') (tag : SourceTag)
    {q : (duplexSpongeOracle StmtIn U).Domain}
    {r : (duplexSpongeOracle StmtIn U).Range q}
    (hE : ¬ E (st.trace ++ [(⟨q, r⟩ : Sigma (duplexSpongeOracle StmtIn U))])) :
    scanKeyLogOn (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec)
        (s'.log ++ [(tag, (⟨.inr q, r⟩ :
          Sigma (oSpec + duplexSpongeOracle StmtIn U)))])
        [(tag, (⟨.inr q, r⟩ : Sigma (oSpec + duplexSpongeOracle StmtIn U)))]
      = (stdTraceKeyLogEntry (oSpec := oSpec) (δ := δ) (pSpec := pSpec)
          st.trace st.trΔ st.h_inv (st.trace.length + 1)
          (tag, (⟨.inr q, r⟩ :
            Sigma (oSpec + duplexSpongeOracle StmtIn U)))).toList := by
  rw [scanKeyLogOn, scanKeyLogRaw]
  erw [stdTraceKeyLog_singleton]
  refine congrArg Option.toList ?_
  rcases q with x | σ | sOut
  · rfl
  · exact stdTraceKeyLogEntry_perm_congr (oSpec := oSpec) (δ := δ) tag σ r
      (backTrackFwd_ghost_eq_stdTrace hlive tag hE)
  · rfl

/-! ## 3. The twelve-face log delta -/

variable (oSpecImpl : QueryImpl oSpec ProbComp)

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **What one duplex-sponge face adds to the ghost's log**: at every live outcome, exactly the
scan's emission `stdTraceKeyLogEntry` for the answered occurrence, at the pre-step trace and
index. -/
theorem ghostImpl_run_keyLog (hnd : DuplexSpongeFS.NondegenerateRounds pSpec)
    (hE : ¬ E st.trace) (hpc : GhostPendingChains (δ := δ) (pSpec := pSpec) st)
    (q : (duplexSpongeOracle StmtIn U).Domain) (hds : s.ds = some st) :
    ∀ z ∈ support ((ghostImplₗ oSpecImpl (.inr q)).run s), ∀ st', z.2.ds = some st' →
      z.2.log = s.log ++ (stdTraceKeyLogEntry (oSpec := oSpec) (δ := δ) (pSpec := pSpec)
        st.trace st.trΔ st.h_inv (st.trace.length + 1)
        (s.phase, (⟨.inr q, z.1⟩ :
          Sigma (oSpec + duplexSpongeOracle StmtIn U)))).toList := by
  classical
  rw [ghostImpl_dsSlot oSpecImpl st s q hds]
  rcases q with x | sIn | sOut
  all_goals
    simp only [ghostDSStep, ghostHash, ghostPermInv, ghostForward, ghostNoResult,
      ghostBacktrackSome, ghostPop, ghostSynthesis]
    repeat' first
      | solve | simp [GhostState.setDS, GhostState.abort]
      | split
    all_goals
      try have hnr := ghost_backTrackFwd_noResult_of_pendingCacheKey hnd hE hpc (by assumption)
      simp_all [GhostState.setDS, GhostState.logKey,
        stdTraceKeyLogEntry, stdTraceInCodecImage_eq_d2sInCodecImagePredicate]
  all_goals aesop

/-! ## 4. Key-log agreement after one step -/

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- **Key-log agreement survives one step.**  From a `GhostRel`-related non-bad pair, a live ghost
post-state's log is the scan's emission on the real log extended by the same occurrence, unless
the ghost has gone bad. -/
theorem ghostKeyLog_of_step (hnd : DuplexSpongeFS.NondegenerateRounds pSpec)
    {q : (oSpec + duplexSpongeOracle StmtIn U).Domain}
    (hbad : ¬ ghostBad s) (hR : GhostRel s s')
    {zL : (oSpec + duplexSpongeOracle StmtIn U).Range q ×
      GhostState oSpec StmtIn pSpec U δ T_H T_P}
    (hzL : zL ∈ support ((ghostImplₗ oSpecImpl q).run s))
    {st' : GhostDS StmtIn pSpec U δ T_H T_P} (hdsL : zL.2.ds = some st') :
    ghostBad zL.2 ∨
      scanKeyLog (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec)
          (s'.log ++ [(s'.phase, (⟨q, zL.1⟩ :
            Sigma (oSpec + duplexSpongeOracle StmtIn U)))])
        = zL.2.log := by
  classical
  obtain ⟨st, hds, hlive⟩ := id hR
  by_cases hEpost : E st'.trace
  · exact Or.inl ((ghostBad_some_iff _ _ hdsL).2 hEpost)
  refine Or.inr ?_
  have hEpre : ¬ E st.trace := fun h => hbad ((ghostBad_some_iff _ _ hds).2 h)
  rcases q with qa | qd
  · -- **Ambient.**
    have hgs := ghostImpl_run_ambient_support oSpecImpl qa st s hds zL hzL
    have hamb := scanKeyLog_append_ambient (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec)
      s'.log s'.phase [(⟨qa, zL.1⟩ : Sigma oSpec)]
    simp only [List.map_cons, List.map_nil] at hamb
    rw [hamb, hlive.keyLog, hgs, ← hlive.phaseEq]
    rfl
  · -- **Duplex sponge.**
    obtain ⟨hgt, -, -, -, -⟩ :=
      ghostImpl_run_shape oSpecImpl qd st s hds zL hzL st' hdsL
    have htr : dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (TaggedQueryLog.untagged (s'.log ++ [(s'.phase, (⟨.inr qd, zL.1⟩ :
          Sigma (oSpec + duplexSpongeOracle StmtIn U)))]))
        = st'.trace := by
      rw [dsTraceOfLog_untagged_append', dsTraceOfLog_untagged_dsSingleton,
        ← hlive.traceEq, hgt]
    have hEbig : ¬ E (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (TaggedQueryLog.untagged (s'.log ++ [(s'.phase, (⟨.inr qd, zL.1⟩ :
          Sigma (oSpec + duplexSpongeOracle StmtIn U)))]))) := by
      rw [htr]; exact hEpost
    have hEstep : ¬ E (st.trace ++ [(⟨qd, zL.1⟩ :
        Sigma (duplexSpongeOracle StmtIn U))]) := by
      rw [← hgt]; exact hEpost
    rw [scanKeyLog, scanKeyLogOn_append,
      scanKeyLogOn_prefix_stable (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec)
        s'.log _ hEbig,
      hlive.keyLog,
      scanKeyLogOn_step_eq_ghostEntry hlive s'.phase hEstep, ← hlive.phaseEq]
    exact (ghostImpl_run_keyLog oSpecImpl hnd hEpre (hlive.pendingChains hnd hEpre) qd hds zL
      hzL st' hdsL).symm

end KeyLogStep

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
