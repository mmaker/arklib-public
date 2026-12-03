/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ScanUnique
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.KeyDeterminacy

/-!
# Capacity anchors

`CapAnchored tr c` says that `c` is the answer capacity of a base-trace entry that is not an
inverse query. It is monotone under appending, and a successful `backTrackFwd` scan anchors the
capacity of its final state.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.Backtrack DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Hyb0Hyb1
open DuplexSpongeFS.BadEventDS

noncomputable section

/-! ## The predicate -/

section CapAnchor

variable {StmtIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U]

/-- **A capacity-anchored capacity segment.**  `c` is the answer of a hash entry `h(𝕩) = c`, or the
output capacity of a forward-first permutation pair `p(u) = v`. Stated on the raw trace, so that it
is monotone under appending. -/
def CapAnchored (tr : QueryLog (duplexSpongeOracle StmtIn U))
    (c : Vector U (SpongeSize.C U)) : Prop :=
  (∃ stmt : StmtIn, (⟨dsHashQuery stmt, c⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ tr) ∨
    (∃ u v : CanonicalSpongeState U, v.capacitySegment = c ∧
      PermutationForwardFirst (StmtIn := StmtIn) tr u v)

/-- A recorded hash answer anchors its capacity. -/
theorem capAnchored_of_hash {tr : QueryLog (duplexSpongeOracle StmtIn U)}
    {c : Vector U (SpongeSize.C U)} {stmt : StmtIn}
    (h : (⟨dsHashQuery stmt, c⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ tr) :
    CapAnchored (StmtIn := StmtIn) tr c := Or.inl ⟨stmt, h⟩

/-- A forward-first permutation pair anchors its *output* capacity. -/
theorem capAnchored_of_permutationForwardFirst
    {tr : QueryLog (duplexSpongeOracle StmtIn U)} {u v : CanonicalSpongeState U}
    (h : PermutationForwardFirst (StmtIn := StmtIn) tr u v) :
    CapAnchored (StmtIn := StmtIn) tr v.capacitySegment := Or.inr ⟨u, v, rfl, h⟩

/-- **Anchors survive more queries.**  Both arms are stable under appending: a log membership
trivially, a forward-first witness by `DSTraceStorage.PermutationForwardFirst.append`. -/
theorem CapAnchored.append {tr : QueryLog (duplexSpongeOracle StmtIn U)}
    {c : Vector U (SpongeSize.C U)} (h : CapAnchored (StmtIn := StmtIn) tr c)
    (tail : QueryLog (duplexSpongeOracle StmtIn U)) :
    CapAnchored (StmtIn := StmtIn) (tr ++ tail) c := by
  rcases h with ⟨stmt, hmem⟩ | ⟨u, v, hcap, hff⟩
  · exact Or.inl ⟨stmt, List.mem_append_left _ hmem⟩
  · exact Or.inr ⟨u, v, hcap, hff.append tail⟩

/-- The base-trace witness behind an anchor. -/
theorem CapAnchored.exists_base {tr : QueryLog (duplexSpongeOracle StmtIn U)}
    {c : Vector U (SpongeSize.C U)} (h : CapAnchored (StmtIn := StmtIn) tr c) :
    ∃ e ∈ getBaseTrace tr, answerCap e = c ∧
      ∀ b a : CanonicalSpongeState U,
        e ≠ (⟨dsPermInvQuery b, a⟩ : Sigma (duplexSpongeOracle StmtIn U)) := by
  rcases h with ⟨stmt, hmem⟩ | ⟨u, v, hcap, hff⟩
  · exact ⟨_, hash_mem_getBaseTrace_of_mem hmem, rfl, by
      intro b a hEq; simp [dsPermInvQuery, dsHashQuery] at hEq⟩
  · exact ⟨_, mem_getBaseTrace_of_permutationForwardFirst hff, hcap, by
      intro b a hEq; simp [dsPermInvQuery, dsPermQuery] at hEq⟩

end CapAnchor

/-! ## A successful `BackTrack` anchors the capacity it started from -/

section BackTrackAnchor

variable {StmtIn : Type} [DecidableEq StmtIn] {U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq U] {n : ℕ} {pSpec : ProtocolSpec n} [HasProverMessageSize pSpec]
  [HasVerifierMessageSize pSpec] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- **`backTrackFwd … state = .some out` implies `CapAnchored trace state.cap`**: the certified
chain at `state` either anchors at a hash entry or steps back through a forward-first pair. -/
theorem capAnchored_of_backTrackFwd_some
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {trΔ : TraceNabla T_H T_P StmtIn U} {h_trΔ : trΔ.IsSubsetOfQueryLog trace}
    {state : CanonicalSpongeState U} {d : ℕ}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (h : backTrackFwd (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
      trace trΔ h_trΔ state d = .some out) :
    CapAnchored (StmtIn := StmtIn) trace state.capacitySegment := by
  rw [backTrackFwd] at h
  obtain ⟨rem, pre, post, hscan, -⟩ := backTrack_some_certificate h
  cases hscan with
  | anchor hNoPred hHash =>
      have hmemStmt : out.stmt ∈ hashAnchorStmts
          (T_P := T_P) { trΔ with p := buildForwardPermutationIndex trace trΔ.p }
          state.capacitySegment := by
        rw [hHash]; exact List.mem_singleton_self _
      have hentry : (out.stmt, state.capacitySegment)
          ∈ TraceTableOps.entries (V := Vector U (SpongeSize.C U)) trΔ.h :=
        (mem_hashAnchorStmts_iff
          (trΔ := { trΔ with p := buildForwardPermutationIndex trace trΔ.p }) _ _).mp hmemStmt
      exact capAnchored_of_hash (h_trΔ.1 _ _ hentry)
  | @step cur u v rem' hPred hNoLoop hRest =>
      have hmemPred : (u, v) ∈ predecessorEntries (T_H := T_H)
          ({ trΔ with p := buildForwardPermutationIndex trace trΔ.p } :
            TraceNabla T_H T_P StmtIn U)
          state.capacitySegment := by
        rw [hPred]; exact List.mem_singleton_self _
      obtain ⟨hmemE, hout⟩ :=
        (mem_predecessorEntries_iff
          (trΔ := { trΔ with p := buildForwardPermutationIndex trace trΔ.p })
          state.capacitySegment (u, v)).mp hmemPred
      have hff : PermutationForwardFirst (StmtIn := StmtIn) trace u v :=
        permutationForwardFirst_of_mem_entries_forwardIndex trace trΔ hmemE
      have := capAnchored_of_permutationForwardFirst (StmtIn := StmtIn) hff
      rwa [show v.capacitySegment = state.capacitySegment from hout] at this

end BackTrackAnchor

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
