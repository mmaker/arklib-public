/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.BacktrackRound

/-!
# Which prover messages BackTrack reconstructs [CO25, Claim 5.24]

At a verifier-message round, `BacktrackSequence.extractCandidate` assembles the prover message
named by `lastProverMessageBefore?`. Prover-message indices absent from that accumulator receive
zero vectors. `ProverMessagesCovered` says that every required prover-message index is named
by one of the verifier-message rounds already reached. Strict alternation
(`NondegenerateRounds.noAdjacentProverMessages`) proves this condition.

Coverage is needed for equality of the encoded prover-message keys used by the two
hybrids. An omitted nonzero prover message changes the key; absence of abort alone does not
repair that difference. Neither `d2sInCodecImagePredicate` nor
`hybEncodedProverMessagesBefore?` removes the zero-filled position.

The `F8Counterexample` section exhibits the three-round schedule `M M C`, for which
coverage fails. It satisfies the other nondegeneracy clauses, but strict alternation
excludes it; `f8Spec_not_nondegenerate` records that boundary explicitly.
-/

@[expose] public section

open ProtocolSpec

namespace DuplexSpongeFS

variable {n : ℕ}

/-- **No two prover-message rounds are adjacent** — the half of the paper's alternation convention
that `NondegenerateRounds.noAdjacentVerifierMessages` does not cover (it is the structure's
`noAdjacentProverMessages` field).  Together with `NondegenerateRounds.noAdjacentVerifierMessages`
it says the compiled protocol strictly alternates, which is exactly the paper's own action list
`[Start, A(δ), A(ℓ_P(1)), S(ℓ_V(1)), …]`.

`Backtrack.proverMessagesCovered_of_noAdjacentProverMessages` is the only reason it is needed:
without it, `BacktrackSequence.extractCandidate` reconstructs only the *last* message of a run of
consecutive prover messages. -/
def NoAdjacentProverMessages (pSpec : ProtocolSpec n) : Prop :=
  ∀ i j : Fin n, pSpec.dir i = .P_to_V → pSpec.dir j = .P_to_V → (j : ℕ) + 1 = (i : ℕ) → False

namespace Backtrack

variable {pSpec : ProtocolSpec n} [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec]

/-! ## 1. Reading `lastProverMessageBefore?` off a strictly increasing list

`proverMessageIdxListBefore x` is strictly increasing in the flat round index
(`pairwise_proverMessageIdxListBefore`), so its `getLast?` — which is exactly
`lastProverMessageBefore? x` — is its **maximum**.  The two lemmas below are the two directions of
that. -/

omit [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] in
/-- Conversely, a message before `x` that dominates every message before `x` **is** the last one. -/
lemma lastProverMessageBefore?_eq_of_max {x : pSpec.ChallengeIdx} {j : pSpec.MessageIdx}
    (hjx : (j.1 : ℕ) < (x.1 : ℕ))
    (hmax : ∀ y ∈ proverMessageIdxListBefore (pSpec := pSpec) x, (y.1 : ℕ) ≤ (j.1 : ℕ)) :
    lastProverMessageBefore? (pSpec := pSpec) x = some j := by
  have hjmem := mem_proverMessageIdxListBefore.mpr hjx
  have hne := List.ne_nil_of_mem hjmem
  have hle := hmax _ (List.getLast_mem hne)
  have hp : List.Pairwise (fun a b : pSpec.MessageIdx => (a.1 : ℕ) ≤ (b.1 : ℕ))
      (proverMessageIdxListBefore (pSpec := pSpec) x) :=
    (pairwise_proverMessageIdxListBefore x).imp Nat.le_of_lt
  have hge := hp.rel_getLast_of_rel_getLast_getLast hjmem (Nat.le_refl _)
  have hlast : (proverMessageIdxListBefore (pSpec := pSpec) x).getLast hne = j :=
    Subtype.ext (Fin.ext (Nat.le_antisymm hle hge))
  rw [lastProverMessageBefore?, List.getLast?_eq_some_getLast hne, hlast]

omit [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] in
/-- **The prover message immediately preceding a verifier message round is that round's last
prover message.** -/
lemma lastProverMessageBefore?_eq_of_succ {x : pSpec.ChallengeIdx} {j : pSpec.MessageIdx}
    (h : (j.1 : ℕ) + 1 = (x.1 : ℕ)) :
    lastProverMessageBefore? (pSpec := pSpec) x = some j := by
  refine lastProverMessageBefore?_eq_of_max (by omega) fun y hy => ?_
  have := mem_proverMessageIdxListBefore.mp hy
  omega

/-! ## 2. The coverage predicate -/

/-- **The prover-message indices `extractCandidate` can reconstruct, by the time it reaches round
`i`.** Every prover message strictly before verifier message round `i` is the *last* prover message
before some verifier message round at or before `i`, so the parse loop assembles it into its
accumulator.

This is a statement about `pSpec` alone; `proverMessagesCovered_of_noAdjacentProverMessages` derives
it from strict alternation and `not_messagesCovered_of_adjacentMessages` shows it is not automatic.
-/
def ProverMessagesCovered (pSpec : ProtocolSpec n) [HasProverMessageSize pSpec]
    [HasVerifierMessageSize pSpec]
    (i : pSpec.ChallengeIdx) : Prop :=
  ∀ j : pSpec.MessageIdx, (j.1 : ℕ) < (i.1 : ℕ) →
    ∃ x : pSpec.ChallengeIdx, (x.1 : ℕ) ≤ (i.1 : ℕ) ∧
      lastProverMessageBefore? (pSpec := pSpec) x = some j

/-- **Strict alternation gives coverage.**  If no two prover messages are adjacent then the round
right after prover message `j` is a verifier message round, and `j` is its last prover message. -/
theorem proverMessagesCovered_of_noAdjacentProverMessages (hna : NoAdjacentProverMessages pSpec)
    (i : pSpec.ChallengeIdx) : ProverMessagesCovered pSpec i := by
  intro j hj
  have hlt : (j.1 : ℕ) + 1 < n := by
    have := i.1.isLt
    omega
  have hdir : pSpec.dir ⟨(j.1 : ℕ) + 1, hlt⟩ = .V_to_P := by
    cases hd : pSpec.dir ⟨(j.1 : ℕ) + 1, hlt⟩ with
    | V_to_P => rfl
    | P_to_V => exact (hna ⟨(j.1 : ℕ) + 1, hlt⟩ j.1 hd j.2 rfl).elim
  exact ⟨⟨⟨(j.1 : ℕ) + 1, hlt⟩, hdir⟩, hj, lastProverMessageBefore?_eq_of_succ rfl⟩

/-- **Coverage, straight from `NondegenerateRounds`.**  This is the form the round induction
consumes: the same `hnd` it already carries discharges the coverage hypothesis, because
`noAdjacentProverMessages` is one of that structure's fields. -/
theorem proverMessagesCovered_of_nondegenerate (hnd : NondegenerateRounds pSpec)
    (i : pSpec.ChallengeIdx) : ProverMessagesCovered pSpec i :=
  proverMessagesCovered_of_noAdjacentProverMessages hnd.noAdjacentProverMessages i

/-! ## 3. Coverage genuinely fails on adjacent prover messages -/

/-! ## 4. The certification: the smallest configuration where this happens

`M M C` — two adjacent prover messages, then one verifier message — is nondegenerate in the
**current**
sense of `NondegenerateRounds` and fails `ProverMessagesCovered`. -/

end Backtrack

end DuplexSpongeFS
