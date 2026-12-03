/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyCachePop
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyStackBase
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.VMsgReadback
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Layout

/-!
# Materialized source paths of rate-only answers

The path records actual full-state forward occurrences, not just the answer's rate suffix.
Its length is the consumed block offset. The squeeze source law records the complete
unread rate stream, both final cursors and the exact number of emitted queries together.
No capacity freshness is assumed: global goodness
is needed only when converting the recorded path into a unique BackTrack scan.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]

/-- Actual consecutive squeeze edges, with no message absorption between them. -/
inductive RateOnlySourcePath (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (start : CanonicalSpongeState U) :
    List (Vector U (SpongeSize.R U)) → CanonicalSpongeState U → Prop
  | nil : RateOnlySourcePath trace start [] start
  | snoc {rates : List (Vector U (SpongeSize.R U))} {state out : CanonicalSpongeState U}
      (path : RateOnlySourcePath trace start rates state)
      (entry : (⟨.inr (.inl state), out⟩ : Sigma
        (duplexSpongeOracle StmtIn U)) ∈ trace) :
      RateOnlySourcePath trace start (rates ++ [out.rateSegment]) out

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- Later occurrences do not invalidate the recorded source path. -/
theorem RateOnlySourcePath.mono
    {pre trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {start state : CanonicalSpongeState U} {rates : List (Vector U (SpongeSize.R U))}
    (h : RateOnlySourcePath pre start rates state) (hsub : pre ⊆ trace) :
    RateOnlySourcePath trace start rates state := by
  induction h with
  | nil => exact .nil
  | snoc _ he ih => exact ih.snoc (hsub he)

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- Append a realized cache edge, retaining its exact output rate and consumed position. -/
theorem RateOnlySourcePath.append_edge
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {start state : CanonicalSpongeState U} {rates : List (Vector U (SpongeSize.R U))}
    (h : RateOnlySourcePath trace start rates state) (out : CanonicalSpongeState U) :
    RateOnlySourcePath (trace ++ [⟨.inr (.inl state), out⟩]) start
      (rates ++ [out.rateSegment]) out :=
  (h.mono (List.subset_append_left _ _)).snoc (by simp)

section SqueezeExecution

omit [DecidableEq StmtIn] [DecidableEq U] in
/-- Reading one unit prefixes the unread rate stream, independently of how later blocks
are obtained. -/
private theorem squeeze_prepend_stream
    (state : CanonicalSpongeState U) (pos : Fin ((SpongeSize.R U) + 1))
    (hlt : (pos : ℕ) < (SpongeSize.R U)) (rest : List U) (len : ℕ)
    (out : Vector U len)
    (hout : out.toList = (state.rateSegment.toList.drop ((pos : ℕ) + 1) ++ rest).take len) :
    (out.insertIdx 0 (squeezeAt (U := U) state pos)).toList =
      (state.rateSegment.toList.drop (pos : ℕ) ++ rest).take (len + 1) := by
  have hread : squeezeAt (U := U) state pos =
      state.rateSegment.toList[(pos : ℕ)]'(by simpa only [Vector.length_toList] using hlt) := by
    rw [squeezeAt_eq_readAt]
    exact rateOnly_readAt_eq_rateSegment_getElem state (pos : ℕ) hlt
  rw [Vector.toList_insertIdx]
  simp only [List.insertIdx_zero, hread, hout]
  exact (rateOnly_take_succ_drop (l := state.rateSegment.toList) (T := rest)
    (p := (pos : ℕ)) (k := len) (by simpa only [Vector.length_toList] using hlt)).symm

omit [DecidableEq StmtIn] [DecidableEq U] in
/-- A successful source squeeze records every materialized full-state edge and returns
exactly the unread rate stream, with the prescribed number of permutation boundaries. -/
theorem SpongeExecution.squeeze_sourcePath
    {ι : Type} {oSpec : OracleSpec ι} (len : ℕ) (sponge : CanonicalDuplexSponge U)
    {trace finalTrace : QueryLog (duplexSpongeOracle StmtIn U)}
    (start : CanonicalSpongeState U) (rates : List (Vector U (SpongeSize.R U)))
    (hpath : RateOnlySourcePath trace start rates sponge.state)
    {answer : Vector U len × CanonicalDuplexSponge U}
    (run : SpongeExecution (permWide (oSpec := oSpec) (StmtIn := StmtIn)
      (DuplexSponge.squeeze sponge len)) trace answer finalTrace) :
    ∃ newRates, RateOnlySourcePath finalTrace start (rates ++ newRates) answer.2.state ∧
      newRates.length = duplexOpQueryCount (SpongeSize.R U) sponge.squeezePos len ∧
      answer.1.toList = (sponge.state.rateSegment.toList.drop (sponge.squeezePos : ℕ) ++
        (newRates.map Vector.toList).flatten).take len ∧
      (answer.2.squeezePos : ℕ) = duplexOpFinalPos (SpongeSize.R U) sponge.squeezePos len ∧
      (answer.2.absorbPos : ℕ) = (if len = 0 then (sponge.absorbPos : ℕ) else 0) ∧
      finalTrace.length = trace.length + duplexOpQueryCount (SpongeSize.R U) sponge.squeezePos
        len := by
  induction len generalizing sponge trace rates with
  | zero =>
    rw [duplexSqueeze_zero, permWide_pure] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨[], by simpa using hpath, by simp [duplexOpQueryCount], by simp,
      rfl, by simp, by simp [duplexOpQueryCount]⟩
  | succ len ih =>
    by_cases hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U)
    · rw [duplexSqueeze_succ_of_eq sponge len hpos, permWide_bind] at run
      change (∃ first : CanonicalSpongeState U, SpongeExecution
        (permWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.squeeze ⟨first, 0, (0 : Fin ((SpongeSize.R U) + 1)) + 1⟩ len >>=
            fun r => pure (r.1.insertIdx 0 (squeezeAt (U := U) first 0), r.2)))
        (trace ++ [⟨dsPermQuery sponge.state, first⟩]) answer finalTrace) at run
      obtain ⟨first, run⟩ := run
      simp only [permWide_bind, permWide_pure] at run
      rw [SpongeExecution.bind_pure_iff] at run
      obtain ⟨result, run, rfl⟩ := run
      obtain ⟨newRates, hfinal, hcount, hread, hcursor, habsorb, htrace⟩ :=
        ih ⟨first, 0, (0 : Fin ((SpongeSize.R U) + 1)) + 1⟩
          (rates ++ [first.rateSegment]) (hpath.append_edge first) run
      refine ⟨first.rateSegment :: newRates, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [List.append_assoc, List.singleton_append] using hfinal
      · rw [hpos, duplexOpQueryCount_succ, ite_eq_left rfl]
        have hone : 1 < (SpongeSize.R U) + 1 := by have := (SpongeSize.R_pos U); omega
        simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.zero_add,
          Nat.mod_eq_of_lt hone] at hcount
        simp only [List.length_cons, hcount, Nat.add_comm]
      · rw [hpos]
        have hdrop : sponge.state.rateSegment.toList.drop (SpongeSize.R U) = [] :=
          List.drop_eq_nil_of_le (by simp)
        simp only [hdrop, List.nil_append, List.map_cons, List.flatten_cons]
        have hone : 1 < (SpongeSize.R U) + 1 := by have := (SpongeSize.R_pos U); omega
        simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.zero_add,
          Nat.mod_eq_of_lt hone] at hread
        simpa only [Fin.val_zero, List.drop_zero] using
          squeeze_prepend_stream first 0 (SpongeSize.R_pos U)
            (newRates.map Vector.toList).flatten len result.1 hread
      · rw [hpos, duplexOpFinalPos, ite_eq_left rfl]
        have hone : 1 < (SpongeSize.R U) + 1 := by have := (SpongeSize.R_pos U); omega
        simpa only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.zero_add,
          Nat.mod_eq_of_lt hone] using hcursor
      · simpa using habsorb
      · rw [hpos, duplexOpQueryCount, ite_eq_left rfl]
        have hone : 1 < (SpongeSize.R U) + 1 := by have := (SpongeSize.R_pos U); omega
        simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.zero_add,
          Nat.mod_eq_of_lt hone] at htrace
        simpa only [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using htrace
    · rw [duplexSqueeze_succ_of_ne sponge len hpos] at run
      simp only [permWide_bind, permWide_pure] at run
      rw [SpongeExecution.bind_pure_iff] at run
      obtain ⟨result, run, rfl⟩ := run
      obtain ⟨newRates, hfinal, hcount, hread, hcursor, habsorb, htrace⟩ :=
        ih ⟨sponge.state, 0, sponge.squeezePos + 1⟩ rates hpath run
      have hlt : sponge.squeezePos < Fin.last (SpongeSize.R U) := by
        rw [Fin.lt_def, Fin.val_last]
        have := sponge.squeezePos.isLt
        omega
      refine ⟨newRates, hfinal, ?_, ?_, ?_, ?_, ?_⟩
      · rw [duplexOpQueryCount_succ, ite_eq_right hpos]
        simpa only [Fin.val_add_one_of_lt hlt] using hcount
      · apply squeeze_prepend_stream sponge.state sponge.squeezePos hlt
        simpa only [Fin.val_add_one_of_lt hlt] using hread
      · rw [duplexOpFinalPos, ite_eq_right hpos]
        simpa only [Fin.val_add_one_of_lt hlt] using hcursor
      · simpa using habsorb
      · rw [duplexOpQueryCount, ite_eq_right hpos]
        simpa only [Fin.val_add_one_of_lt hlt] using htrace

end SqueezeExecution

variable {n : ℕ} {pSpec : ProtocolSpec n} {Salt : Type} {δ : ℕ} [Codec pSpec U]

/-- An answer suffix tied to the actual materialized path from its source firing point.
The source firing's key certificate is a separate premise, not inferred from this relation. -/
def RateOnlyTailAtSource
    (source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec)
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (start state : CanonicalSpongeState U) (tail : RateOnlyTail (U := U)) : Prop :=
  ∃ blocks : Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) source.roundIdx),
    blocks ∈ support (rateOnlyD2SVerifierMessageRateBlocks (U := U)
      (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec) source.response) ∧
    ∃ rates, rates ≠ [] ∧ blocks.toList = rates ++ tail.blocks ∧
      RateOnlySourcePath trace start rates state

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- Unrelated later occurrences preserve existing source certificates. -/
theorem RateOnlyTailAtSource.mono
    {source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec}
    {pre trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {start state : CanonicalSpongeState U} {tail : RateOnlyTail (U := U)}
    (h : RateOnlyTailAtSource source pre start state tail) (hsub : pre ⊆ trace) :
    RateOnlyTailAtSource source trace start state tail := by
  obtain ⟨blocks, hb, rates, hn, he, hp⟩ := h
  exact ⟨blocks, hb, rates, hn, he, hp.mono hsub⟩

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- The first materialized answer block establishes the path at offset one. -/
theorem RateOnlyTailAtSource.create
    (source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec)
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (start out : CanonicalSpongeState U) (tail : RateOnlyTail (U := U))
    (blocks : Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) source.roundIdx))
    (hb : blocks ∈ support (rateOnlyD2SVerifierMessageRateBlocks (U := U)
      (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec) source.response))
    (he : blocks.toList = out.rateSegment :: tail.blocks) :
    RateOnlyTailAtSource source (trace ++ [⟨.inr (.inl start), out⟩]) start out tail := by
  refine ⟨blocks, hb, [out.rateSegment], by simp, he, ?_⟩
  exact (RateOnlySourcePath.nil (trace := trace) (start := start)).append_edge out

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- A live cache pop advances both the answer suffix and the actual source path.
This includes arbitrary pre-existing trace and unrelated residual cache records. -/
theorem RateOnlyTailAtSource.materialize
    {source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {start state : CanonicalSpongeState U} {tail next : RateOnlyTail (U := U)}
    (h : RateOnlyTailAtSource source trace start state tail)
    (hnext : tail.advance? = some next)
    (rest : List (RateOnlyCacheEntry (U := U))) (capacity : Vector U (SpongeSize.C U)) :
    let out := (materializePoppedRateOnlyTail state tail rest capacity).1
    RateOnlyTailAtSource source (trace ++ [⟨.inr (.inl state), out⟩]) start out next := by
  obtain ⟨blocks, hb, rates, hn, he, hp⟩ := h
  dsimp only
  refine ⟨blocks, hb, rates ++ [tail.nextRate], by simp, ?_, ?_⟩
  · rw [he, List.append_assoc, RateOnlyTail.blocks_advance? tail next hnext]
    rfl
  · simpa only [materializePoppedRateOnlyTail_fst_rateSegment] using
      hp.append_edge (materializePoppedRateOnlyTail state tail rest capacity).1

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- The terminal pop finishes the same padded answer path; deleting the cache record
does not lose the proof of which answer was realized. -/
theorem RateOnlyTailAtSource.complete
    {source : D2SAlgoMemoEntry StmtIn U δ Salt pSpec}
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {start state : CanonicalSpongeState U} {tail : RateOnlyTail (U := U)}
    (h : RateOnlyTailAtSource source trace start state tail)
    (hfinal : tail.advance? = none)
    (rest : List (RateOnlyCacheEntry (U := U))) (capacity : Vector U (SpongeSize.C U)) :
    let out := (materializePoppedRateOnlyTail state tail rest capacity).1
    ∃ blocks : Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) source.roundIdx),
      blocks ∈ support (rateOnlyD2SVerifierMessageRateBlocks (U := U)
        (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec) source.response) ∧
      RateOnlySourcePath (trace ++ [⟨.inr (.inl state), out⟩]) start blocks.toList out := by
  obtain ⟨blocks, hb, rates, _, he, hp⟩ := h
  refine ⟨blocks, hb, ?_⟩
  have ht := RateOnlyTail.advance?_none_iff tail |>.mp hfinal
  simpa only [he, RateOnlyTail.blocks, ht,
    materializePoppedRateOnlyTail_fst_rateSegment] using
    hp.append_edge (materializePoppedRateOnlyTail state tail rest capacity).1

end DuplexSpongeFS.KeyLemma
