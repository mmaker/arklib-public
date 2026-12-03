/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.LookAheadSpec
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.StdTraceUnfold

/-!
# Definition and analysis of aborts ([CO25, §5.7])

Under `¬ E(tr)` none of the Section-5 algorithms aborts.  This file states and proves that,
following [CO25, §5.7], on top of the Claim 5.21 scan theory
(`KeyLemma/Hyb0Hyb1/Scan{Basics,Unique,Monotone}.lean`,
`KeyLemma/Hyb0Hyb1/LookAheadSpec.lean`).

## Declaration order (bottom-up by dependency)

1. **Claim 5.19** (`backTrack_no_abort_of_not_E`) — `BackTrack(tr, tr_∇, s) ≠ err` under `¬E(tr)`.
   Re-export of `Hyb0Hyb1.backTrackFwd_ne_err_of_not_E`, using completed-chain correspondence
   and the local collision/rank checks for unanchored paths.
2. **Claim 5.20** (`lookAhead_no_abort_of_not_E`) — `LookAhead(tr_∇.p, s, i) ≠ err` under
   `¬E(tr)`.  The single `.forkErr` producer of `Lookahead.linearScanForwards` is a
   two-successor lookup, excluded by `Hyb0Hyb1.successorCandidates_subsingleton_of_not_E`.
3. **The Lean-only third abort site** (`noResult_not_mem_support_lookAhead`) — `LookAhead ≠ ⊥` at a
   state the raw trace already answered forward.  `StdTrace` aborts there, so Lemma 5.17 needs
   it even though the paper's account does not mention it.
4. **Lemma 5.17** (`d2sTrace_no_abort_of_not_E`) — `D2STrace(tr)` does not abort under `¬E(tr)`.
   Proved by induction along the `StdTrace` fold `Hyb0Hyb1.stdTraceScan`, using the forward-`p`
   normal form `Hyb0Hyb1.stdTraceHandlePQuery_eq_applyDelta`.  All three reachable abort sites
   are 1–3 above; the codec-image gate *skips* an entry rather than aborting.
5. **Lemma 5.18** (`d2sQuery_no_abort_of_not_E`) — one `D2SQuery` step does not abort.  Its two
   abort sites are `BackTrack = err` (item 1, at the *current* state's trace, which is where
   `¬E` is available) and the `rateBlocks = []` branch of §5.4 Item 4(e)iii, unreachable because
   `L_V(i) ≥ 1` on a nondegenerate protocol.
6. **Lemmas 5.17 / 5.18, contrapositive forms** (`d2sTrace_abort_implies_bad_event`,
   `d2sQuery_abort_implies_bad_event`) — the abort-implies-`E` statements used in §5.8.

## Why Lemma 5.18 is a *step* statement

`E` is monotone under extension of the trace (`BadEventDS.E_mono_append`), so `¬E` of a long
trace gives `¬E` of every prefix but never propagates forwards. At the moment `D2SQuery`
would abort, the step theorem contradicts `¬E` of the trace at that moment.
The halting result alone does not expose this trace. The state-retaining observer does:
`Hyb0Hyb1.statefulRawRun_abort_implies_E` lifts the step implication to arbitrary computations,
proving `E` of the stopped trace whenever the observed run aborts. The probability argument
then charges that event; no successful completion or good-prefix assumption is added.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.AbortAnalysis

open ProverTransform Backtrack Lookahead TraceTransform DSTraceStorage BadEventDS
open DuplexSpongeFS.Hyb0Hyb1

/-! ## An `OptionT`-abort predicate and its monad laws -/
section NoAbort

variable {ι : Type} {spec : OracleSpec ι} {α β : Type}

/-- **[CO25, §5.7]** `NoAbort c` — the `OptionT` layer of `c` never yields `none`, i.e. `c` does not
abort.

Every Section-5 algorithm lives in `AbortComp σ = OptionT (OracleComp σ)`, in which the paper's
`abort` is `Alternative.failure = pure none`; `NoAbort` is the negation of "aborts". -/
def NoAbort (c : OptionT (OracleComp spec) α) : Prop := none ∉ support c.run

@[simp] lemma noAbort_pure (a : α) : NoAbort (pure a : OptionT (OracleComp spec) α) := by
  simp [NoAbort, OptionT.run_pure]

lemma noAbort_lift (c : OracleComp spec α) : NoAbort (OptionT.lift c) := by
  simp [NoAbort, OptionT.run_lift]

lemma mem_support_lift_run {c : OracleComp spec α} {a : α}
    (h : some a ∈ support (OptionT.lift c).run) : a ∈ support c :=
  OptionT.mem_support_of_mem_support_lift h

/-- Sequencing preserves no-abort: the head must not abort, and the tail must not abort on any
value the head can produce. -/
lemma noAbort_bind {c : OptionT (OracleComp spec) α} {f : α → OptionT (OracleComp spec) β}
    (hc : NoAbort c) (hf : ∀ a, some a ∈ support c.run → NoAbort (f a)) :
    NoAbort (c >>= f) := by
  simp only [NoAbort, OptionT.run_bind, Option.elimM, mem_support_bind_iff, not_exists,
    not_and] at *
  intro o ho
  match o with
  | none => exact absurd ho hc
  | some a => exact hf a ho

end NoAbort

/-! ## Paper-level abort predicates -/
section Definitions

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U]
  [codec : Codec pSpec U]
  {δ : ℕ}

/-- **[CO25, Lemma 5.17]** Predicate: `D2STrace` on the tagged DSFS log does not abort. -/
def D2STraceNoAbort [DecidableEq StmtIn] [DecidableEq U]
    [∀ i, Fintype (pSpec.Message i)]
    {T_H T_P : Type} {Salt : Type} [SaltCodec U δ Salt]
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)) : Prop :=
  NoAbort (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) log)

/-- **[CO25, Lemma 5.17]** Predicate: `D2STrace` on the tagged DSFS log aborts. -/
def D2STraceAbort [DecidableEq StmtIn] [DecidableEq U]
    [∀ i, Fintype (pSpec.Message i)]
    {T_H T_P : Type} {Salt : Type} [SaltCodec U δ Salt]
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)) : Prop :=
  ¬ D2STraceNoAbort (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) log

/-- **[CO25, Claim 5.19]** Predicate: `BackTrack` does not hit the `err` branch on
`(trace, tr_∇, state)`.

`backTrackFwd` is the forward-first scan the §5.4 oracle wrapper and `StdTrace` both call; the
provenance hypothesis `h_trΔ : tr_∇ ⊆ trace` is the one `backTrack` itself consumes. -/
def BackTrackNoAbort [DecidableEq StmtIn] [DecidableEq U]
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (depthBound : ℕ)
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (trΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : trΔ.IsSubsetOfQueryLog trace)
    (state : CanonicalSpongeState U) : Prop :=
  backTrackFwd (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
    trace trΔ h_trΔ state depthBound ≠
    (ExperimentOutput.err :
      ExperimentOutput (BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))

/-- **[CO25, Claim 5.20]** Predicate: `LookAhead(tr_∇.p, state, i)` does not hit the `err`
branch. -/
def LookAheadNoAbort [DecidableEq StmtIn] [DecidableEq U]
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (trΔ : TraceNabla T_H T_P StmtIn U)
    (state : CanonicalSpongeState U) (i : pSpec.ChallengeIdx) : Prop :=
  ExperimentOutput.err ∉ support
    (lookAhead (pSpec := pSpec) (U := U) (trΔp := trΔ.p) state i)

end Definitions

/-! ## Claim 5.19 and Claim 5.20 — subroutine no-abort -/
section Subroutines

variable {StmtIn : Type} [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [codec : Codec pSpec U]
  {δ : ℕ} {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- **[CO25, Claim 5.19]** If `¬E(tr)` then `BackTrack(tr, tr_∇, s) ≠ err`, at *every* depth
bound.

Differs from the paper: `BackTrack` is the forward-first `backTrackFwd`, and the single hypothesis
`¬E(tr)` replaces `¬E_inv ∧ ¬E_prp ∧ ¬E_fork`.

The completed-chain correspondence in `Hyb0Hyb1.backTrackFwd_result_of_not_E` recovers
eligible hash-anchored paths and uses Lemma 5.14 to identify the reconstructed chain.
Salt extraction and round parsing cannot produce `err`. This is a proof about the existing
scan, not a second search procedure.

For paths with no completed eligible chain within the fuel bound, local predecessor/hash
uniqueness, self-loop exclusion, and capacity-rank decrease still exclude the scan's four
error branches. These additional checks are necessary: the paper's complete-chain fork
condition alone says nothing about unanchored predecessor conflicts.

Fuel exhaustion produces `.noResult`, not `err`, which is why the depth bound is irrelevant. -/
theorem backTrack_no_abort_of_not_E
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (trΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : trΔ.IsSubsetOfQueryLog trace)
    (state : CanonicalSpongeState U) (depthBound : ℕ)
    (hE : ¬ BadEventDS.E trace) :
    BackTrackNoAbort (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
      (depthBound := depthBound) (trace := trace) (trΔ := trΔ) (h_trΔ := h_trΔ)
      (state := state) :=
  Hyb0Hyb1.backTrackFwd_ne_err_of_not_E (δ := δ) (pSpec := pSpec) hE h_trΔ state depthBound

/-- **[CO25, Claim 5.19]** At the depth bound the callers actually pass, under the operational
trace-index invariant `TraceNabla.IsNormalizedSubindex`. -/
theorem backTrack_no_abort_of_normalized_subindex_of_not_E
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (trΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : trΔ.IsNormalizedSubindex trace)
    (state : CanonicalSpongeState U)
    (hE : ¬ BadEventDS.E trace) :
    BackTrackNoAbort (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
      (depthBound := trace.length + 1) (trace := trace) (trΔ := trΔ)
      (h_trΔ := h_trΔ.isSubset) (state := state) :=
  Hyb0Hyb1.backTrackFwd_ne_err_of_not_E_of_isNormalizedSubindex
    (δ := δ) (pSpec := pSpec) hE h_trΔ state

/-- **[CO25, Claim 5.20]** If `¬E(tr)` then `LookAhead(tr_∇.p, s, i) ≠ err` for every `(s, i)`.

`Lookahead.linearScanForwards` reports `.forkErr` only when a state has two recorded successors
in `tr_∇.p`; `Hyb0Hyb1.successorCandidates_subsingleton_of_not_E` (the bidirectionally
strengthened `E_func`) forbids that. -/
theorem lookAhead_no_abort_of_not_E
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (trΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : trΔ.IsSubsetOfQueryLog trace)
    (state : CanonicalSpongeState U) (i : pSpec.ChallengeIdx)
    (hE : ¬ BadEventDS.E trace) :
    LookAheadNoAbort (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) trΔ state i :=
  Hyb0Hyb1.lookAhead_ne_err_of_not_E trace trΔ hE h_trΔ state i

/-- Supporting lemma for **[CO25, Lemma 5.17]**. **The third abort site (Lean-only).** `StdTrace`
aborts not only on `LookAhead = err` but also on `LookAhead = ⊥`, and the paper's §5.7 does not
discuss that branch. It is unreachable under `¬E`: `Lookahead.linearScanForwards` answers
`.done none` only at zero fuel, at an empty successor list, or at a first-step capacity self-loop,
and

* the fuel is `L_V(i) ≥ 1` on a nondegenerate protocol
  (`Hyb0Hyb1.Lvi_pos_of_verifierMessageSize_pos`);
* the state being processed is the input of a forward `p`-occurrence of `tr`, which
  `TraceNabla.ofQueryLogForwardOnly` records (`Hyb0Hyb1.mem_entries_p_ofQueryLogForwardOnly`);
* self-loops are forbidden by `¬E` (`Hyb0Hyb1.no_self_loop_of_not_E`). -/
theorem noResult_not_mem_support_lookAhead
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (trΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : trΔ.IsSubsetOfQueryLog trace)
    {state next : CanonicalSpongeState U} {i : pSpec.ChallengeIdx}
    (hE : ¬ BadEventDS.E trace)
    (hmem : (state, next) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p)
    (hRounds : NondegenerateRounds pSpec) :
    ExperimentOutput.noResult ∉ support
      (lookAhead (pSpec := pSpec) (U := U) (trΔp := trΔ.p) state i) :=
  Hyb0Hyb1.lookAhead_ne_noResult_of_mem_entries trace trΔ hE h_trΔ hmem
    (Hyb0Hyb1.Lvi_pos_of_verifierMessageSize_pos (pSpec := pSpec) (U := U)
      (hRounds.verifierMessagePos i))

end Subroutines

/-! ## Lemma 5.17 — `D2STrace` never aborts under `¬E` -/
section D2STraceAbortImpliesBadEvent

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type} [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [codec : Codec pSpec U] [∀ i, Fintype (pSpec.Message i)]
  {δ : ℕ} {T_H T_P Salt : Type} [SaltCodec U δ Salt]
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- One forward-`p` step of `StdTrace` does not abort.  This is the whole content of Lemma 5.17:
the three abort sites of `Hyb0Hyb1.stdTracePQueryDelta` are Claim 5.19, Claim 5.20 and the
`LookAhead = ⊥` branch, and the codec-image gate returns `none` (skip) rather than failing. -/
theorem stdTracePQueryDelta_noAbort
    (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (dsTrΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
    (depthBound : ℕ) (stateIn : CanonicalSpongeState U)
    (st : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hE : ¬ BadEventDS.E dsTrace) (hRounds : NondegenerateRounds pSpec)
    (hmem : ∃ y, (stateIn, y) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) dsTrΔ.p) :
    NoAbort (Hyb0Hyb1.stdTracePQueryDelta (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec)
      (U := U) dsTrace dsTrΔ h_trΔ depthBound stateIn st) := by
  obtain ⟨y, hy⟩ := hmem
  unfold Hyb0Hyb1.stdTracePQueryDelta
  match hbt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
      dsTrace dsTrΔ h_trΔ stateIn depthBound with
  | .err =>
      exact absurd hbt
        (Hyb0Hyb1.backTrackFwd_ne_err_of_not_E hE h_trΔ stateIn depthBound)
  | .noResult => exact noAbort_pure _
  | .some out =>
      dsimp only
      by_cases hImg : stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out
      · rw [ite_eq_left hImg]
        match hMemo : lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
            st.trStdLA out with
        | some rhoHat => exact noAbort_pure _
        | none =>
            refine noAbort_bind (noAbort_lift _) ?_
            intro rho hrho
            match rho with
            | .err =>
                exact absurd (mem_support_lift_run hrho)
                  (lookAhead_no_abort_of_not_E dsTrace dsTrΔ h_trΔ stateIn out.roundIdx hE)
            | .noResult =>
                exact absurd (mem_support_lift_run hrho)
                  (noResult_not_mem_support_lookAhead dsTrace dsTrΔ h_trΔ hE hy hRounds)
            | .some rhoHat => exact noAbort_pure _
      · rw [ite_eq_right hImg]
        exact noAbort_pure _

/-- Supporting lemma for **[CO25, Lemma 5.17]**. **The `StdTrace` fold never aborts.**
`Hyb0Hyb1.stdTraceScan` is the fold `d2sTraceSalted` runs; its only failing step is a forward-`p`
entry, handled by `stdTracePQueryDelta_noAbort`.

`hcov` says every forward-`p` entry of the scanned list is already recorded in `tr_∇.p`; at the
top level it holds because `tr_∇` is built from the very same log
(`Hyb0Hyb1.mem_entries_p_ofQueryLogForwardOnly`). -/
theorem stdTraceScan_noAbort
    (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (dsTrΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
    (depthBound : ℕ)
    (hE : ¬ BadEventDS.E dsTrace) (hRounds : NondegenerateRounds pSpec) :
    ∀ (l : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)),
      (∀ (tag : SourceTag) (s y : CanonicalSpongeState U),
          ((tag, ⟨.inr (.inr (.inl s)), y⟩) :
            SourceTag × Sigma (oSpec + duplexSpongeOracle StmtIn U)) ∈ l →
          ∃ z, (s, z) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) dsTrΔ.p) →
      ∀ (st : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)),
        NoAbort (Hyb0Hyb1.stdTraceScan (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
          (Salt := Salt) dsTrace dsTrΔ h_trΔ depthBound l st) := by
  intro l
  induction l with
  | nil => intro _ st; exact noAbort_pure _
  | cons te rest ih =>
      intro hcov st
      rw [Hyb0Hyb1.stdTraceScan]
      refine noAbort_bind ?_ (fun r _ =>
        noAbort_bind
          (ih (fun tag s y hmem => hcov tag s y (List.mem_cons_of_mem _ hmem)) r.1)
          (fun _ _ => noAbort_pure _))
      obtain ⟨tag, q, resp⟩ := te
      rcases q with q | (stmt | sIn | sOut)
      · rw [Hyb0Hyb1.stdTraceStep_oSpec]; exact noAbort_pure _
      · rw [Hyb0Hyb1.stdTraceStep_hash]; exact noAbort_pure _
      · rw [Hyb0Hyb1.stdTraceStep_forwardPerm_delta]
        exact noAbort_bind
          (stdTracePQueryDelta_noAbort dsTrace dsTrΔ h_trΔ depthBound sIn st hE hRounds
            (hcov tag sIn resp (List.mem_cons_self ..)))
          (fun _ _ => noAbort_pure _)
      · rw [Hyb0Hyb1.stdTraceStep_permInv]; exact noAbort_pure _

omit [DecidableEq StmtIn] [∀ i, Fintype (pSpec.Message i)] [DecidableEq U]
  [SaltCodec U δ Salt] [LawfulTraceNablaImpl T_H T_P StmtIn U] codec  [SpongeUnit U] in
/-- DS-side entries of a mixed `oSpec + duplexSpongeOracle` log survive into
`TraceTransform.dsTraceOfLog`. -/
lemma mem_dsTraceOfLog_of_mem
    (l : QueryLog (oSpec + duplexSpongeOracle StmtIn U))
    {q : StmtIn ⊕ CanonicalSpongeState U ⊕ CanonicalSpongeState U}
    {r : duplexSpongeOracle StmtIn U q}
    (h : (⟨.inr q, r⟩ : Sigma (oSpec + duplexSpongeOracle StmtIn U)) ∈ l) :
    (⟨q, r⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) l :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- **[CO25, Lemma 5.17]** For every `(h, p, p⁻¹)`-trace `tr`, if `¬E(tr)` then `D2STrace(tr)`
does not abort.

`StdTrace` has three abort sites (`Hyb0Hyb1.stdTracePQueryDelta`): `BackTrack = err`, and
`LookAhead ∈ {err, ⊥}` after a successful `BackTrack` — the third, `LookAhead = ⊥`, has no
counterpart in the paper's argument and is discharged by `noResult_not_mem_support_lookAhead`.  The
codec-image gate of Item 4(a)iii *skips* the entry instead of aborting. -/
theorem d2sTrace_no_abort_of_not_E
    (log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U))
    (hRounds : NondegenerateRounds pSpec)
    (hE : ¬ BadEventDS.E (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
      (TaggedQueryLog.untagged log))) :
    D2STraceNoAbort (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) log := by
  rw [D2STraceNoAbort, Hyb0Hyb1.d2sTraceSalted_eq_scan]
  refine noAbort_bind (stdTraceScan_noAbort (Salt := Salt) _ _ _ _ hE hRounds log ?_ _)
    (fun _ _ => noAbort_pure _)
  intro tag s y hmem
  exact ⟨y, Hyb0Hyb1.mem_entries_p_ofQueryLogForwardOnly (T_H := T_H) (T_P := T_P) _
    (mem_dsTraceOfLog_of_mem (oSpec := oSpec) _
      (List.mem_map.mpr ⟨_, hmem, rfl⟩))⟩

/-- **[CO25, Lemma 5.17]** Contrapositive, in the form §5.8 uses: if `D2STrace(tr)` aborts then
`E(tr)` holds. -/
theorem d2sTrace_abort_implies_bad_event
    (log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U))
    (hRounds : NondegenerateRounds pSpec)
    (hAbort : D2STraceAbort (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) log) :
    BadEventDS.E (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
      (TaggedQueryLog.untagged log)) := by
  by_contra hE
  exact hAbort (d2sTrace_no_abort_of_not_E (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) log hRounds hE)

end D2STraceAbortImpliesBadEvent

/-! ## Lemma 5.18 — one `D2SQuery` step never aborts under `¬E` -/
section D2SQueryAbortImpliesBadEvent

variable {StmtIn : Type} [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [codec : Codec pSpec U] [∀ i, Fintype (pSpec.Message i)]
  {δ : ℕ} {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- **[CO25, Lemma 5.18]** Predicate: the `D2SQuery` step on `q` from state `st` does not abort. -/
def D2SQueryNoAbort
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P) : Prop :=
  NoAbort ((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
    (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q).run st)

/-- **[CO25, Lemma 5.18]** Predicate: the `D2SQuery` step on `q` from state `st` aborts. -/
def D2SQueryAbort
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P) : Prop :=
  ¬ D2SQueryNoAbort (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U) q st

/-- **[CO25, Lemma 5.18]** If `¬E(tr_𝒜)` at the state the step starts from, `𝒜^{D2SQuery}` does
not abort at that step — for **every** `gᵢ` implementation and every auxiliary implementation,
because the statement is about the raw step tree `((d2sQueryStep q).run st).run`, which
`ProverTransform.d2sQueryImpl` interprets.

`d2sQueryStep` has exactly two abort sites:

* Item 4(b), `BackTrack = err` (`ProverTransform.d2sQueryStep_perm_err_rateOnly`), excluded by
  Claim 5.19 — note `st.h_inv` is precisely the `IsSubsetOfQueryLog` provenance the claim needs;
* Item 4(e)iii, `rateBlocks.toList = []` (`ProverTransform.d2sQueryStep_perm_some_miss_rateOnly`),
  unreachable because `d2sRateBlocksFromVerifierMessage` returns `L_V(i)` blocks and `L_V(i) ≥ 1` on
  a nondegenerate protocol.

Every other face is a `pure`, or one auxiliary/`gᵢ` sample followed by a `pure`. -/
theorem d2sQuery_no_abort_of_not_E
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P)
    (hRounds : NondegenerateRounds pSpec)
    (hE : ¬ BadEventDS.E st.trace) :
    D2SQueryNoAbort (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U) q st := by
  rw [D2SQueryNoAbort]
  rcases q with x | (sIn | sOut)
  · match hh : TraceTableOps.inlu st.trΔ.h x with
    | some cap => rw [d2sQueryStep_hash_hit_rateOnly x cap st hh]; exact noAbort_pure _
    | none =>
        rw [d2sQueryStep_hash_miss_rateOnly x st hh]
        exact noAbort_bind (noAbort_lift _) (fun _ _ => noAbort_pure _)
  · match hcache : popRateOnlyTailByInput (U := U) st.rateCacheP sIn with
    | some p =>
        rw [d2sQueryStep_rateOnlyCache sIn p.1 p.2 st (by simpa using hcache)]
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
          bind_assoc, pure_bind]
        exact noAbort_bind (noAbort_lift _) (fun _ _ => noAbort_pure _)
    | none =>
        match hbt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
            st.trace st.trΔ st.h_inv sIn (st.trace.length + 1) with
        | .err =>
            exact absurd hbt
              (Hyb0Hyb1.backTrackFwd_ne_err_of_not_E hE st.h_inv sIn (st.trace.length + 1))
        | .noResult =>
            match hinlu : TraceTableOps.inlu st.trΔ.p sIn with
            | some sOut =>
                rw [d2sQueryStep_perm_noResult_hit_rateOnly sIn sOut st hbt hcache hinlu]
                exact noAbort_pure _
            | none =>
                rw [d2sQueryStep_perm_noResult_fresh_rateOnly sIn st hbt hcache hinlu]
                exact noAbort_bind (noAbort_lift _) (fun _ _ => noAbort_pure _)
        | .some out =>
            by_cases himg : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec)
                (U := U) out = true
            · match hinlu : TraceTableOps.inlu st.trΔ.p sIn with
              | some sOut =>
                  rw [d2sQueryStep_perm_some_codec_hit_rateOnly sIn sOut out st hbt hcache
                    himg hinlu]
                  exact noAbort_bind (noAbort_lift _) (fun _ _ => noAbort_pure _)
              | none =>
                  rw [d2sQueryStep_perm_some_miss_rateOnly sIn out st hbt hcache himg hinlu]
                  refine noAbort_bind (noAbort_lift _) (fun _ _ => ?_)
                  refine noAbort_bind (noAbort_lift _) (fun rateBlocks _ => ?_)
                  match hl : rateBlocks.toList with
                  | [] =>
                      exfalso
                      have hlen := congrArg List.length hl
                      simp only [Vector.length_toList, List.length_nil] at hlen
                      have hpos := Hyb0Hyb1.Lvi_pos_of_verifierMessageSize_pos (pSpec := pSpec)
                        (U := U)
                        (hRounds.verifierMessagePos out.roundIdx)
                      omega
                  | firstRate :: remainingRates =>
                      exact noAbort_bind (noAbort_lift _) (fun _ _ => noAbort_pure _)
            · rw [Bool.not_eq_true] at himg
              match hinlu : TraceTableOps.inlu st.trΔ.p sIn with
              | some sOut =>
                  rw [d2sQueryStep_perm_some_notImage_hit_rateOnly sIn sOut out st hbt hcache
                    himg hinlu]
                  exact noAbort_pure _
              | none =>
                  rw [d2sQueryStep_perm_some_notImage_fresh_rateOnly sIn out st hbt hcache
                    himg hinlu]
                  exact noAbort_bind (noAbort_lift _) (fun _ _ => noAbort_pure _)
  · match hout : TraceTableOps.outlu st.trΔ.p sOut with
    | some sIn => rw [d2sQueryStep_permInv_hit_rateOnly sOut sIn st hout]; exact noAbort_pure _
    | none =>
        rw [d2sQueryStep_permInv_miss_rateOnly sOut st hout]
        exact noAbort_bind (noAbort_lift _) (fun _ _ => noAbort_pure _)

/-- **[CO25, Lemma 5.18]** Contrapositive, in the form §5.8 uses: if `𝒜^{D2SQuery}` aborts at a
step, then `E` already holds of the trace at that step.

`E` is monotone (`BadEventDS.E_mono_append`), so the witness propagates to any extension of
that trace that a non-aborting continuation would have produced. -/
theorem d2sQuery_abort_implies_bad_event
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P)
    (hRounds : NondegenerateRounds pSpec)
    (hAbort : D2SQueryAbort (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U) q st) :
    BadEventDS.E st.trace := by
  by_contra hE
  exact hAbort (d2sQuery_no_abort_of_not_E (δ := δ) (T_H := T_H) (T_P := T_P)
    (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U) q st hRounds hE)

end D2SQueryAbortImpliesBadEvent

end DuplexSpongeFS.AbortAnalysis
