/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.TaggedExecution
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.QueryBounds

/-!
# Honest permutation-query budget for the first hybrid transition

The adversary's public-query budget does not include the honest argument prover's internal calls.
This module bounds the actual tagged prover by rounded rate blocks, retaining the conservative
unit-count alternative. Private coins and hash queries do not consume this permutation budget.
Both bounds hold on every answer-dependent path and do not presuppose freshness.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge.TaggedBounds

open TaggedExecution

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/-- Count normal and tagged permutation queries, but neither private coins nor hash queries. -/
def permutationQuery : (spec StmtIn U).Domain → Bool
  | .inl _ => false
  | .inr (.inl (.inl _)) => false
  | .inr (.inl (.inr _)) => true
  | .inr (.inr _) => true

omit [SpongeSize U] in
theorem simulateQ_zero {ι κ A : Type} {src : OracleSpec ι} {dst : OracleSpec κ}
    (impl : QueryImpl src (OracleComp dst)) (count : dst.Domain → Prop) [DecidablePred count]
    (hstep : ∀ q, IsQueryBoundP (impl q) count 0) (oa : OracleComp src A) :
    IsQueryBoundP (simulateQ impl oa) count 0 := by
  exact (isQueryBoundP_false oa 0).simulateQ_of_step (fun _ h => h.elim)
    (fun q _ => hstep q)

omit [SpongeSize U] in
private theorem simulateQ_bound {ι κ A : Type} {src : OracleSpec ι} {dst : OracleSpec κ}
    (impl : QueryImpl src (OracleComp dst)) (count : dst.Domain → Prop) [DecidablePred count]
    (hstep : ∀ q, IsQueryBoundP (impl q) count 1) (oa : OracleComp src A)
    (bound : ℕ) (h : IsTotalQueryBound oa bound) :
    IsQueryBoundP (simulateQ impl oa) count bound := by
  simpa using IsQueryBoundP.simulateQ_of_step_le_total h hstep

omit [SpongeSize U] in
/-- Transfer a predicate query budget through handlers costing at most one for each counted
source query and zero for every other query. No uniform interpretation of the target is needed. -/
theorem simulateQ_count_bound {ι κ A : Type} {src : OracleSpec ι} {dst : OracleSpec κ}
    (impl : QueryImpl src (OracleComp dst))
    (sourceCount : src.Domain → Prop) [DecidablePred sourceCount]
    (targetCount : dst.Domain → Prop) [DecidablePred targetCount]
    (hstep : ∀ q, IsQueryBoundP (impl q) targetCount (if sourceCount q then 1 else 0))
    (oa : OracleComp src A) {bound : ℕ} (h : IsQueryBoundP oa sourceCount bound) :
    IsQueryBoundP (simulateQ impl oa) targetCount bound := by
  exact h.simulateQ_of_step (fun q hq => by simpa [hq] using hstep q)
    (fun q hq => by simpa [hq] using hstep q)

omit [VCVCompatible U] in
/-- Arbitrarily many private-coin queries use no permutation budget. -/
theorem coins_bound {A : Type} (oa : ProbComp A) :
    IsQueryBoundP (coins (StmtIn := StmtIn) (U := U) oa)
      (fun q => permutationQuery q = true) 0 := by
  apply simulateQ_zero
  intro q
  exact ⟨Or.inl (by change ¬(false = true); decide), fun _ => trivial⟩

omit [VCVCompatible U] in
/-- Arbitrarily many hash queries use no permutation budget. -/
theorem hash_bound {A : Type} (oa : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) A) :
    IsQueryBoundP (hash (U := U) oa) (fun q => permutationQuery q = true) 0 := by
  apply simulateQ_zero
  intro q
  exact ⟨Or.inl (by change ¬(false = true); decide), fun _ => trivial⟩

omit [VCVCompatible U] in
/-- The normal tag preserves an ordinary forward-oracle query bound. -/
theorem normal_bound {A : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A)
    {bound : ℕ} (h : IsTotalQueryBound oa bound) :
    IsQueryBoundP (normal (StmtIn := StmtIn) oa)
      (fun q => permutationQuery q = true) bound := by
  unfold normal
  apply simulateQ_bound _ _ ?_ oa bound h
  intro q
  exact ⟨Or.inr (by decide), fun _ => trivial⟩

omit [VCVCompatible U] in
/-- The squeezing tag preserves an ordinary forward-oracle query bound. -/
theorem special_bound {A : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) A)
    {bound : ℕ} (h : IsTotalQueryBound oa bound) :
    IsQueryBoundP (special (StmtIn := StmtIn) oa)
      (fun q => permutationQuery q = true) bound := by
  unfold special
  apply simulateQ_bound _ _ ?_ oa bound h
  intro q
  exact ⟨Or.inr (by decide), fun _ => trivial⟩

/-- Conservative cost of one protocol round, using the codec's exact unit length. -/
def roundCost (i : Fin n) : ℕ :=
  match h : pSpec.dir i with
  | .P_to_V => proverMessageSize (pSpec := pSpec) ⟨i, h⟩
  | .V_to_P => verifierMessageSize (pSpec := pSpec) ⟨i, h⟩

/-- Rate blocks needed for a unit length, including a possible initial boundary crossing. -/
def blockCost (len : ℕ) : ℕ := (len + (SpongeSize.R U) - 1) / (SpongeSize.R U)

/-- Rounded rate-block cost of one round, without counting units as separate queries. -/
def blockRoundCost (i : Fin n) : ℕ :=
  blockCost (U := U) (roundCost (pSpec := pSpec) (U := U) i)

/-- Sum of rounded rate-block costs before a stopping index. -/
def blockPrefixCost (i : Fin (n + 1)) : ℕ :=
  Fin.induction 0
    (fun j previous => previous + blockRoundCost (pSpec := pSpec) (U := U) j) i

omit [VCVCompatible U] in
/-- Honest rounds obey their rate-block budget even from arbitrary valid sponge cursors. -/
theorem round_blocks_bound (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (i : Fin n) (state : RunState (U := U) P i.castSucc) :
    IsQueryBoundP (TaggedExecution.round P i state) (fun q => permutationQuery q = true)
      (blockRoundCost (pSpec := pSpec) (U := U) i) := by
  simp only [TaggedExecution.round, blockRoundCost, roundCost]
  split <;> rename_i hDir <;> split <;> rename_i hDir'
  · have h := isQueryBoundP_bind
      (m := blockCost (U := U) (proverMessageSize (pSpec := pSpec) ⟨i, hDir⟩))
      (coins_bound (StmtIn := StmtIn) (P.sendMessage ⟨i, hDir⟩ state.2.2)) (fun msg _ =>
      isQueryBoundP_bind (n := blockCost (U := U) (proverMessageSize (pSpec := pSpec) ⟨i, hDir⟩))
        (m := 0)
        (normal_bound (StmtIn := StmtIn) _
          (by simpa only [Vector.length_toList, blockCost] using
            (DuplexSponge.absorb_isTotalQueryBound_blocks state.2.1
              (Codec.encode ⟨i, hDir⟩ msg.1).toList)))
        (fun sponge _ => isQueryBoundP_pure _ (state.1.concat hDir msg.1, sponge, msg.2) 0))
    simpa only [hDir, Nat.zero_add, Nat.add_zero, Vector.length_toList, blockCost] using h
  · cases hDir.symm.trans hDir'
  · cases hDir.symm.trans hDir'
  · have h := isQueryBoundP_bind (coins_bound (StmtIn := StmtIn)
      (P.receiveChallenge ⟨i, hDir⟩ state.2.2)) (fun receive _ =>
      isQueryBoundP_bind
        (special_bound (StmtIn := StmtIn) _
          (DuplexSponge.squeeze_isTotalQueryBound_blocks state.2.1 (verifierMessageSize ⟨i, hDir⟩)))
        (fun output _ => isQueryBoundP_pure _
          (state.1.extend hDir, output.2, receive (Codec.decode ⟨i, hDir⟩ output.1)) 0))
    simpa only [hDir, Nat.zero_add, Nat.add_zero, blockCost] using h

omit [VCVCompatible U] in
/-- Salt initialization uses at most `⌈δ/R⌉` permutation queries. -/
theorem initializeSalt_blocks_bound {δ : ℕ} (stmt : StmtIn) (salt : Vector U δ) :
    IsQueryBoundP (initializeSalt stmt salt) (fun q => permutationQuery q = true)
      (blockCost (U := U) δ) := by
  unfold initializeSalt
  have h := isQueryBoundP_bind (m := blockCost (U := U) δ) (hash_bound (DuplexSponge.start stmt))
    (fun sponge _ => normal_bound (StmtIn := StmtIn) (sponge.absorb salt.toList)
      (by simpa only [Vector.length_toList, blockCost] using
        DuplexSponge.absorb_isTotalQueryBound_blocks sponge salt.toList))
  simpa only [Nat.zero_add] using h

omit [VCVCompatible U] in
/-- Every prefix of the tagged runner obeys the sum of its rounded rate-block costs. -/
theorem run_blocks_bound (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (initial : OracleComp (spec StmtIn U) (CanonicalDuplexSponge U))
    (state : P.PrvState 0) (i : Fin (n + 1)) {initialCost : ℕ}
    (hInitial : IsQueryBoundP initial (fun q => permutationQuery q = true) initialCost) :
    IsQueryBoundP (run P initial state i) (fun q => permutationQuery q = true)
      (initialCost + blockPrefixCost (pSpec := pSpec) (U := U) i) := by
  induction i using Fin.induction with
  | zero =>
    simp only [run, blockPrefixCost, Fin.induction_zero, Nat.add_zero]
    have h := isQueryBoundP_bind (m := 0) hInitial
      (fun sponge _ => isQueryBoundP_pure _ ((default : pSpec.MessagesUpTo 0), sponge, state) 0)
    simpa only [Nat.add_zero] using h
  | succ i ih =>
    simp only [run, blockPrefixCost, Fin.induction_succ]
    have h := isQueryBoundP_bind ih (fun previous _ => round_blocks_bound P i previous)
    simpa only [run, blockPrefixCost, Nat.add_assoc] using h

/-- The honest argument prover makes at most salt blocks plus prover-message/verifier-message
blocks many permutation calls. Private coins and the initialization hash are not charged
here. -/
theorem prover_blocks_bound (δ : ℕ) (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) :
    IsQueryBoundP (TaggedExecution.prover (U := U) δ P stmt wit)
      (fun q => permutationQuery q = true)
      (blockCost (U := U) δ + blockPrefixCost (pSpec := pSpec) (U := U) (Fin.last n)) := by
  unfold TaggedExecution.prover
  have h := isQueryBoundP_bind (coins_bound (StmtIn := StmtIn)
      (uniformSample (Vector U δ) (h := (SampleableType.ofFintype _))))
    (fun salt _ => isQueryBoundP_bind
      (run_blocks_bound P (initializeSalt stmt salt) (P.input (stmt, wit)) (Fin.last n)
        (initializeSalt_blocks_bound stmt salt))
      (fun result _ => isQueryBoundP_pure _ (salt, result.1) 0))
  convert h using 1 <;> try simp only [Nat.zero_add, Nat.add_zero]
  all_goals rfl

end DuplexSpongeFS.ZeroKnowledge.TaggedBounds
