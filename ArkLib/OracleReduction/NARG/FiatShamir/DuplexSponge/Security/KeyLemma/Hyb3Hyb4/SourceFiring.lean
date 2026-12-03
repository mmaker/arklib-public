/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.PrefixStable
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostChainInvDef
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostChainInvCap

/-!
# Reconstructing an inherited answer's source key

The certificate records a successful source call and its actual forward occurrence. The
occurrence is essential: it discharges the capacity-rank premise of prefix stability. A
successful call on an arbitrary unrelated historical table would not suffice.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.Backtrack DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Hyb0Hyb1

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- A source key was obtained at an actual forward-query boundary in this trace, using
a table covering that prefix and the executable oracle wrapper's depth bound. -/
def RecordedSourceFiring
    (T_H T_P : Type) [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (start : CanonicalSpongeState U) : Prop :=
  ∃ pre answer post, trace = pre ++ (⟨dsPermQuery start, answer⟩ :: post) ∧
    ∃ old : TraceNabla T_H T_P StmtIn U, ∃ hOld : old.IsSubsetOfQueryLog pre,
      ForwardFirstCover pre old ∧
      backTrackFwd (δ := δ) (pSpec := pSpec) pre old hOld start (pre.length + 1) = .some out

/-- Recording the answered forward query certifies its successful source call. -/
theorem RecordedSourceFiring.of_query
    (pre : QueryLog (duplexSpongeOracle StmtIn U))
    (old : TraceNabla T_H T_P StmtIn U) (hOld : old.IsSubsetOfQueryLog pre)
    (hc : ForwardFirstCover pre old)
    (start answer : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hb : backTrackFwd (δ := δ) (pSpec := pSpec) pre old hOld start
      (pre.length + 1) = .some out) :
    RecordedSourceFiring T_H T_P out (pre ++ [⟨dsPermQuery start, answer⟩]) start :=
  ⟨pre, answer, [], rfl, old, hOld, hc, hb⟩

/-- Extending the execution retains the actual source occurrence and its original call. -/
theorem RecordedSourceFiring.append
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {start : CanonicalSpongeState U}
    (h : RecordedSourceFiring T_H T_P out trace start)
    (later : QueryLog (duplexSpongeOracle StmtIn U)) :
    RecordedSourceFiring T_H T_P out (trace ++ later) start := by
  obtain ⟨pre, answer, post, rfl, old, hOld, hc, hb⟩ := h
  exact ⟨pre, answer, post ++ later, by simp [List.append_assoc], old, hOld, hc, hb⟩

/-- A recorded successful source scan anchors its input capacity in the current trace.
This provenance fact holds without a good-trace assumption. -/
theorem RecordedSourceFiring.capAnchored
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {start : CanonicalSpongeState U}
    (h : RecordedSourceFiring T_H T_P out trace start) :
    Hyb0Hyb1.CapAnchored trace start.capacitySegment := by
  obtain ⟨pre, answer, post, rfl, old, hOld, hc, hb⟩ := h
  exact (Hyb0Hyb1.capAnchored_of_backTrackFwd_some hb).append _

/-- On a good current trace, the current executable scan recovers the entire original
source output: statement, round, salt, and encoded messages, not merely its chain length. -/
theorem RecordedSourceFiring.reconstruct
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {start : CanonicalSpongeState U}
    (h : RecordedSourceFiring T_H T_P out trace start)
    (current : TraceNabla T_H T_P StmtIn U)
    (hsub : current.IsSubsetOfQueryLog trace)
    (hcover : ForwardFirstCover trace current) (hgood : ¬ BadEventDS.E trace) :
    backTrackFwd (δ := δ) (pSpec := pSpec) trace current hsub start
      (trace.length + 1) = .some out := by
  obtain ⟨pre, answer, post, rfl, old, hOld, hc, hb⟩ := h
  exact (backTrackFwd_prefix_stable hgood hc hcover (by omega) (by omega)).trans hb

/-- A good-trace table hit at a successful source scan originates at a forward query where
the same source key was already recognized and the permutation input was fresh. The old table
may be any exact mirror of that prefix, in particular the actual dispatcher state. -/
theorem source_table_hit_origin
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (current : TraceNabla T_H T_P StmtIn U)
    (hsub : current.IsSubsetOfQueryLog trace)
    (hmirror : current.MirrorsQueryLog trace)
    (hgood : ¬ BadEventDS.E trace)
    (start answer : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (hbt : backTrackFwd (δ := δ) (pSpec := pSpec) trace current hsub start
      (trace.length + 1) = .some out)
    (hhit : TraceTableOps.inlu current.p start = some answer) :
    ∃ pre post, trace = pre ++ (⟨dsPermQuery start, answer⟩ :: post) ∧
      ∀ (old : TraceNabla T_H T_P StmtIn U) (hs : old.IsSubsetOfQueryLog pre),
        old.MirrorsQueryLog pre →
        backTrackFwd (δ := δ) (pSpec := pSpec) pre old hs start
          (pre.length + 1) = .some out ∧ TraceTableOps.inlu old.p start = none := by
  have hedge := (hmirror.2 start answer).mpr
    (TraceTableOps.mem_entries_of_inlu_eq_some hhit)
  have hfirst := Hyb0Hyb1.permutationForwardFirst_of_capAnchored hgood
    (Hyb0Hyb1.capAnchored_of_backTrackFwd_some hbt) hedge
  obtain ⟨pre, post, htrace, hfresh⟩ := hfirst
  refine ⟨pre, post, htrace, ?_⟩
  intro old hs hm
  have hb : backTrackFwd (δ := δ) (pSpec := pSpec) pre old hs start
      (pre.length + 1) = .some out := by
    subst trace
    exact (backTrackFwd_prefix_stable hgood
      (ForwardFirstCover.of_mirrorsQueryLog hm)
      (ForwardFirstCover.of_mirrorsQueryLog hmirror) (by omega)
      (by simp only [List.length_append, List.length_cons]; omega)).symm.trans hbt
  refine ⟨hb, ?_⟩
  cases hl : TraceTableOps.inlu old.p start with
  | none => rfl
  | some value =>
    have hp := (hm.2 start value).mpr (TraceTableOps.mem_entries_of_inlu_eq_some hl)
    have hpfull : HasPermEdge trace start value := by
      rw [htrace]
      rcases hp with hp | hp
      · exact Or.inl (List.mem_append_left _ hp)
      · exact Or.inr (List.mem_append_left _ hp)
    have he := hasPermEdge_output_unique_of_not_E trace hgood hpfull hedge
    subst value
    exfalso
    apply hfresh
    rcases hp with hp | hp
    · exact List.mem_filterMap.mpr ⟨⟨dsPermQuery start, answer⟩, hp, rfl⟩
    · exact List.mem_filterMap.mpr ⟨⟨dsPermInvQuery answer, start⟩, hp, rfl⟩

end DuplexSpongeFS.KeyLemma
