/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.ScanBasics

/-!
# Inverse-first permutation pairs

An inverse-first pair survives into the base trace with the input state's capacity as answer
capacity, and every recorded pair is forward-first or inverse-first.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleReduction

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.Backtrack DuplexSpongeFS.TraceTransform DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Hyb0Hyb1 BadEventDS

/-! ## 1. Inverse-first pairs survive into the base trace as inverse entries -/

section InverseFirstBase

variable {StmtIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U]

/-- **The mirror of `DSTraceStorage.PermutationForwardFirst`.**  The first occurrence of the
normalized pair `(sIn, sOut)` in the raw trace is the inverse one `⟨p⁻¹, sOut, sIn⟩`. -/
def PermutationInverseFirst (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (sIn sOut : CanonicalSpongeState U) : Prop :=
  ∃ pre suffix,
    trace = pre ++
      (⟨dsPermInvQuery sOut, sIn⟩ : Sigma (duplexSpongeOracle StmtIn U)) :: suffix ∧
    (sIn, sOut) ∉ normalizedPermutationPairs (StmtIn := StmtIn) pre

/-- A pair whose first raw occurrence is the inverse query `p⁻¹(sOut) = sIn` is kept by
`getBaseTrace` in that orientation, since deduplication ([CO25, Definitions 5.5-5.6]) keeps first
occurrences. -/
lemma mem_getBaseTrace_of_permutationInverseFirst
    {tr : QueryLog (duplexSpongeOracle StmtIn U)} {a b : CanonicalSpongeState U}
    (h : PermutationInverseFirst (StmtIn := StmtIn) tr a b) :
    (⟨dsPermInvQuery b, a⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ getBaseTrace tr := by
  obtain ⟨pre, suffix, rfl, hFresh⟩ := h
  apply mem_getBaseTrace_of_getElem?_not_redundant _ (k := pre.length) (by simp)
  simpa only [List.take_left] using
    not_isRedundantEntryOfPrefix_of_normalizedPermutationPair_fresh rfl hFresh

end InverseFirstBase

/-! ## 2. A recorded pair is forward-first or inverse-first -/

section Dichotomy

variable {StmtIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U]

/-- **The dichotomy.**  A pair recorded in the raw trace, in either orientation, is forward-first
or inverse-first. -/
lemma permutationForwardFirst_or_inverseFirst
    {tr : QueryLog (duplexSpongeOracle StmtIn U)} {a b : CanonicalSpongeState U}
    (h : HasPermEdge (StmtIn := StmtIn) tr a b) :
    PermutationForwardFirst (StmtIn := StmtIn) tr a b ∨
      PermutationInverseFirst (StmtIn := StmtIn) tr a b := by
  induction tr with
  | nil => rcases h with h | h <;> simp at h
  | cons e rest ih =>
      by_cases he : normalizedPermutationPair? (StmtIn := StmtIn) e = some (a, b)
      · -- `e` itself is an occurrence of the pair, hence the first one
        rcases e with ⟨q, ans⟩
        rcases q with stmt | u | v
        · simp [normalizedPermutationPair?] at he
        · left
          have : (u, ans) = (a, b) := by simpa [normalizedPermutationPair?] using he
          obtain ⟨rfl, rfl⟩ : u = a ∧ ans = b := ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
          exact PermutationForwardFirst.cons_head rest
        · right
          have : (ans, v) = (a, b) := by simpa [normalizedPermutationPair?] using he
          obtain ⟨rfl, rfl⟩ : ans = a ∧ v = b := ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
          exact ⟨[], rest, rfl, by simp [normalizedPermutationPairs]⟩
      · -- `e` is transparent: recurse into `rest`
        have hrest : HasPermEdge (StmtIn := StmtIn) rest a b := by
          rcases h with h | h
          · rcases List.mem_cons.mp h with rfl | h'
            · exact absurd (by simp [normalizedPermutationPair?]) he
            · exact Or.inl h'
          · rcases List.mem_cons.mp h with rfl | h'
            · exact absurd (by simp [normalizedPermutationPair?]) he
            · exact Or.inr h'
        rcases ih hrest with hf | ⟨pre, suffix, hTrace, hFresh⟩
        · exact Or.inl ((PermutationForwardFirst.cons_of_ne he rest).mpr hf)
        · refine Or.inr ⟨e :: pre, suffix, by rw [hTrace]; rfl, ?_⟩
          rw [normalizedPermutationPairs_cons]
          intro hmem
          rcases List.mem_append.mp hmem with hhead | htail
          · refine he ?_
            cases hnp : normalizedPermutationPair? (StmtIn := StmtIn) e with
            | none => rw [hnp] at hhead; simp at hhead
            | some pr =>
                rw [hnp] at hhead
                simp only [Option.toList_some, List.mem_singleton] at hhead
                exact congrArg some hhead.symm
          · exact hFresh htail

end Dichotomy

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
