/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Schedule

/-!
# `BackTrack` determinacy and absorb boundaries

The backwards scan depends only on the capacity segment of the queried state, and under
`NondegenerateRounds` every verifier message has an absorb boundary.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.Backtrack

open DSTraceStorage

variable {StmtIn : Type} [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec]
  {δ : Nat}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-! ## The backwards scan is a function of the capacity segment -/

/-- **`BackTrack`'s backwards scan is deterministic in the capacity segment.** Two states with
equal capacity segments admit the same honest chain and the same anchoring statement. -/
theorem HonestScanPrefix.eq_of_capacitySegment_eq
    {trΔ : TraceNabla T_H T_P StmtIn U} {stmt stmt' : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {cur : CanonicalSpongeState U}
    (h : HonestScanPrefix trΔ stmt rem cur) :
    ∀ {rem' : List (CanonicalSpongeState U × CanonicalSpongeState U)}
      {cur' : CanonicalSpongeState U},
      HonestScanPrefix trΔ stmt' rem' cur' →
      cur.capacitySegment = cur'.capacitySegment →
      rem = rem' ∧ stmt = stmt' := by
  induction h with
  | @anchor cur hNoPred hHash =>
      intro rem' cur' h' hcap
      cases h' with
      | anchor hNoPred' hHash' =>
          rw [hcap, hHash'] at hHash
          simp only [List.cons.injEq, and_true] at hHash
          exact ⟨rfl, hHash.symm⟩
      | step hPred' _ _ =>
          rw [hcap, hPred'] at hNoPred
          exact absurd hNoPred (by simp)
  | @step cur s_in s_out rem hPred hNoLoop hRest ih =>
      intro rem' cur' h' hcap
      cases h' with
      | anchor hNoPred' _ =>
          rw [hcap, hNoPred'] at hPred
          exact absurd hPred (by simp)
      | @step _ s_in' s_out' rem' hPred' hNoLoop' hRest' =>
          rw [hcap, hPred'] at hPred
          simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hPred
          obtain ⟨hin, hout⟩ := hPred
          subst hin
          subst hout
          obtain ⟨hrem, hstmt⟩ := ih hRest' rfl
          exact ⟨by rw [hrem], hstmt⟩

/-- The honest chain and anchoring statement a state admits are unique. -/
theorem HonestScanPrefix.unique
    {trΔ : TraceNabla T_H T_P StmtIn U} {stmt stmt' : StmtIn}
    {rem rem' : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {cur : CanonicalSpongeState U}
    (h : HonestScanPrefix trΔ stmt rem cur) (h' : HonestScanPrefix trΔ stmt' rem' cur) :
    rem = rem' ∧ stmt = stmt' :=
  h.eq_of_capacitySegment_eq h' rfl

/-! ## Absorb boundaries in an alternating schedule -/

omit [SpongeSize U] in
/-- A noninitial verifier message has a preceding prover message. -/
theorem lastProverMessageBefore?_isSome (h : NondegenerateRounds pSpec) (i : pSpec.ChallengeIdx)
    (hipos : 0 < (i.1 : ℕ)) :
    (lastProverMessageBefore? (pSpec := pSpec) i).isSome := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
  have hkn : k < n := by have := i.1.isLt; omega
  let j0 : pSpec.MessageIdx := ⟨⟨k, hkn⟩, h.dir_pred_eq_P_to_V i.2 hk hkn⟩
  have hmem : j0 ∈ proverMessageIdxListBefore (pSpec := pSpec) i :=
    mem_proverMessageIdxListBefore_of_lt j0 (by dsimp [j0]; omega)
  have hne : proverMessageIdxListBefore (pSpec := pSpec) i ≠ [] := List.ne_nil_of_mem hmem
  rw [lastProverMessageBefore?, List.getLast?_eq_some_getLast hne]
  rfl

omit [SpongeSize U] in
/-- The prover message preceding a noninitial verifier message has positive encoded length. -/
theorem roundProverMessageChars_pos (h : NondegenerateRounds pSpec) (i : pSpec.ChallengeIdx)
    (hipos : 0 < (i.1 : ℕ)) :
    0 < roundProverMessageChars (pSpec := pSpec) i := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (lastProverMessageBefore?_isSome h i hipos)
  rw [roundProverMessageChars, hj]
  exact h.proverMessagePos j

omit [SpongeSize U] in
/-- Every verifier message in an alternating positive-length schedule has an absorb boundary:
the initial salt, or the preceding prover message. -/
theorem roundHasAbsorbBoundary_of_nondegenerate (h : NondegenerateRounds pSpec)
    (i : pSpec.ChallengeIdx) : roundHasAbsorbBoundary (pSpec := pSpec) i := by
  rcases Nat.eq_zero_or_pos (i.1 : ℕ) with hi | hi
  · exact Or.inl hi
  · exact Or.inr (roundProverMessageChars_pos h i hi)

end DuplexSpongeFS.Backtrack
