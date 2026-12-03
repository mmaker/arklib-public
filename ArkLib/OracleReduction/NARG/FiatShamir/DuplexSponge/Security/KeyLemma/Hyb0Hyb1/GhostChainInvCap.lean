/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ForwardFirstWalk
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostChainInvDef
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.PoolChain

/-!
# Anchored chains in the forward-only replay table

Under `¬E`, every recorded edge out of a capacity-anchored state is forward-first. Hence the
anchored chains of the ghost's table are chains of the forward-only table used by the replay.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.Backtrack DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Hyb0Hyb1
open DuplexSpongeFS.BadEventDS

noncomputable section

/-! ## 1. The dichotomy at a capacity-anchored state -/

section CapAnchor

variable {StmtIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U]

/-- **No inverse base entry answers at a capacity-anchored state.** Answer-capacity injectivity
identifies two base entries with the same answer capacity, and the anchoring entry is not an
inverse query. -/
theorem not_mem_getBaseTrace_permInv_of_capAnchored
    {tr : QueryLog (duplexSpongeOracle StmtIn U)} (hE : ¬ E tr)
    {a : CanonicalSpongeState U}
    (hcap : CapAnchored (StmtIn := StmtIn) tr a.capacitySegment)
    (b : CanonicalSpongeState U) :
    (⟨dsPermInvQuery b, a⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∉ getBaseTrace tr := by
  intro hinv
  obtain ⟨e, hmem, hac, hne⟩ := hcap.exists_base
  exact hne b a (eq_of_answerCap_eq_of_not_E tr hE hmem hinv (by rw [hac]; rfl))

/-- **Every recorded edge out of a capacity-anchored state is forward-first** under `¬E`. -/
theorem permutationForwardFirst_of_capAnchored
    {tr : QueryLog (duplexSpongeOracle StmtIn U)} (hE : ¬ E tr)
    {a b : CanonicalSpongeState U}
    (hcap : CapAnchored (StmtIn := StmtIn) tr a.capacitySegment)
    (hedge : HasPermEdge (StmtIn := StmtIn) tr a b) :
    PermutationForwardFirst (StmtIn := StmtIn) tr a b := by
  rcases permutationForwardFirst_or_inverseFirst hedge with hf | hi
  · exact hf
  · exact absurd (mem_getBaseTrace_of_permutationInverseFirst hi)
      (not_mem_getBaseTrace_permInv_of_capAnchored hE hcap b)

/-- **The forward orientation of a recorded edge out of a capacity-anchored state.** -/
theorem mem_getBaseTrace_permFwd_of_capAnchored
    {tr : QueryLog (duplexSpongeOracle StmtIn U)} (hE : ¬ E tr)
    {a b : CanonicalSpongeState U}
    (hcap : CapAnchored (StmtIn := StmtIn) tr a.capacitySegment)
    (hedge : HasPermEdge (StmtIn := StmtIn) tr a b) :
    (⟨dsPermQuery a, b⟩ : Sigma (duplexSpongeOracle StmtIn U))
      ∈ getBaseTrace tr :=
  mem_getBaseTrace_of_permutationForwardFirst
    (permutationForwardFirst_of_capAnchored hE hcap hedge)

/-- **Capacity anchoring propagates along a recorded edge.**  The successor's capacity is the
answer capacity of the forward base entry just exhibited. -/
theorem capAnchored_of_hasPermEdge
    {tr : QueryLog (duplexSpongeOracle StmtIn U)} (hE : ¬ E tr)
    {a b : CanonicalSpongeState U}
    (hcap : CapAnchored (StmtIn := StmtIn) tr a.capacitySegment)
    (hedge : HasPermEdge (StmtIn := StmtIn) tr a b) :
    CapAnchored (StmtIn := StmtIn) tr b.capacitySegment :=
  capAnchored_of_permutationForwardFirst
    (permutationForwardFirst_of_capAnchored hE hcap hedge)

end CapAnchor

/-! ## 2. The transport to `TraceNabla.ofQueryLogForwardOnly` -/

section Transport

open DuplexSpongeFS.Lookahead

variable {StmtIn : Type} [DecidableEq StmtIn] {U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq U] {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- Notation-free abbreviation for the `StdTrace`-time forward-only table of `tr`. -/
local notation "fwdOnlyₗ" =>
  TraceNabla.ofQueryLogForwardOnly (T_H := T_H) (T_P := T_P)

/-- **A recorded pair whose input is capacity-anchored is a pair of the forward-only table.** -/
theorem mem_entries_ofQueryLogForwardOnly_of_capAnchored
    {tr : QueryLog (duplexSpongeOracle StmtIn U)}
    {trΔ : TraceNabla T_H T_P StmtIn U} (hE : ¬ E tr)
    (hsub : trΔ.IsSubsetOfQueryLog tr) {a b : CanonicalSpongeState U}
    (hcap : CapAnchored (StmtIn := StmtIn) tr a.capacitySegment)
    (hmem : (a, b) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p) :
    (a, b) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) (fwdOnlyₗ tr).p :=
  mem_entries_p_ofQueryLogForwardOnly (T_H := T_H) (T_P := T_P) tr
    (mem_of_permutationForwardFirst
      (permutationForwardFirst_of_capAnchored hE hcap
        (hasPermEdge_of_mem_entries_p tr trΔ hsub hmem)))

/-- **The chain step transports, at a capacity-anchored state.** Under `¬E`, a chain step from `a`
in a table contained in `tr` is also the chain step from `a` in the forward-only table of `tr`. -/
theorem chainStep_ofQueryLogForwardOnly_of_capAnchored
    {tr : QueryLog (duplexSpongeOracle StmtIn U)}
    {trΔ : TraceNabla T_H T_P StmtIn U} (hE : ¬ E tr)
    (hsub : trΔ.IsSubsetOfQueryLog tr) {a b : CanonicalSpongeState U}
    (hcap : CapAnchored (StmtIn := StmtIn) tr a.capacitySegment)
    (h : chainStep (U := U) trΔ.p a = some b) :
    chainStep (U := U) (fwdOnlyₗ tr).p a = some b := by
  obtain ⟨hsc, hloop⟩ := chainStep_eq_some h
  have hmem : (a, b) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p :=
    (mem_successorCandidates_iff trΔ a b).mp (by rw [hsc]; simp)
  have hstd := mem_entries_ofQueryLogForwardOnly_of_capAnchored hE hsub hcap hmem
  exact chainStep_of_single
    ((successorCandidates_eq_singleton_iff_inlu _ a b).mpr
      (inlu_p_eq_some_of_not_E tr _ hE (TraceNabla.ofQueryLogForwardOnly_isSubset tr) hstd))
    hloop

/-- **The forward-only chain never stops early out of a capacity-anchored start.** Under `¬E`,
every state the chain from `s₀` reaches in a table contained in `tr` is reached at the same
position in the forward-only table, and is capacity-anchored. -/
theorem chainStates_ofQueryLogForwardOnly_of_capAnchored
    {tr : QueryLog (duplexSpongeOracle StmtIn U)}
    {trΔ : TraceNabla T_H T_P StmtIn U} (hE : ¬ E tr)
    (hsub : trΔ.IsSubsetOfQueryLog tr) {s₀ : CanonicalSpongeState U}
    (hcap : CapAnchored (StmtIn := StmtIn) tr s₀.capacitySegment) :
    ∀ (j : ℕ) {t : CanonicalSpongeState U},
      ChainStates (U := U) trΔ.p s₀ j = some t →
        ChainStates (U := U) (fwdOnlyₗ tr).p s₀ j = some t ∧
          CapAnchored (StmtIn := StmtIn) tr t.capacitySegment := by
  intro j
  induction j with
  | zero =>
      intro t ht
      rw [show t = s₀ from by simpa using ht.symm]
      exact ⟨rfl, hcap⟩
  | succ j ih =>
      intro t ht
      rw [chainStates_succ] at ht
      rcases hprev : ChainStates (U := U) trΔ.p s₀ j with _ | u
      · rw [hprev] at ht; exact absurd ht (by simp)
      · rw [hprev, Option.bind_some] at ht
        obtain ⟨hstd, hcapu⟩ := ih hprev
        have hstep := chainStep_ofQueryLogForwardOnly_of_capAnchored hE hsub hcapu ht
        refine ⟨by rw [chainStates_succ, hstd, Option.bind_some, hstep], ?_⟩
        obtain ⟨hsc, -⟩ := chainStep_eq_some ht
        exact capAnchored_of_hasPermEdge hE hcapu
          (hasPermEdge_of_mem_entries_p tr trΔ hsub
            ((mem_successorCandidates_iff trΔ u t).mp (by rw [hsc]; simp)))

/-- **The forward-only chain stops at a capacity-anchored state nobody queried forwards.** Under
`¬E`, if no forward base entry starts at `a`, the forward-only chain step at `a` is `none`. -/
theorem chainStep_ofQueryLogForwardOnly_eq_none_of_forwardUnseen
    {tr : QueryLog (duplexSpongeOracle StmtIn U)} (hE : ¬ E tr)
    {a : CanonicalSpongeState U}
    (hcap : CapAnchored (StmtIn := StmtIn) tr a.capacitySegment)
    (hunseen : ∀ b : CanonicalSpongeState U,
      (⟨dsPermQuery a, b⟩ : Sigma (duplexSpongeOracle StmtIn U))
        ∉ getBaseTrace tr) :
    chainStep (U := U) (fwdOnlyₗ tr).p a = none := by
  rcases hstep : chainStep (U := U) (fwdOnlyₗ tr).p a with _ | b
  · rfl
  · obtain ⟨hsc, -⟩ := chainStep_eq_some hstep
    have hmem : (a, b) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) (fwdOnlyₗ tr).p :=
      (mem_successorCandidates_iff _ a b).mp (by rw [hsc]; simp)
    exact absurd (mem_getBaseTrace_permFwd_of_capAnchored hE hcap
      (hasPermEdge_of_mem_entries_p tr _ (TraceNabla.ofQueryLogForwardOnly_isSubset tr) hmem))
      (hunseen b)

end Transport

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
