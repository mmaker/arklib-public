/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Games
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.SharedAssembly

/-!
# Indistinguishability of hybrids 0 and 1

[CO25, Claim 5.21]: `Δ(Hyb₀, Hyb₁)` is at most the probability of the bad event, which is at
most `Q²/|Σ|^c ≤ (7Q² − 3Q)/(2|Σ|^c)`. The proof is in `Hyb0Hyb1/`.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage

noncomputable section

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]

/-- Weaker first-hop estimate `Δ(Hyb₀, Hyb₁) ≤ (7Q² − 3Q)/(2|Σ|^c)` (`hyb0Hyb1Bound`), implied
by `hyb0_hyb1_indistinguishability_quadratic`. Here
`Q = t_h + t_p + t_{p⁻¹} + L + 1` and `L = L_δ + L_P + L_V` includes salt absorption.
The query bounds constrain the malicious prover; the honest verifier contributes `L + 1`.

`NondegenerateRounds` generalizes the paper's paired schedule: both parties occur,
messages alternate strictly and have positive encoded lengths, but either party may start
or finish. -/
theorem hyb0_hyb1_indistinguishability
    {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (oSpecImpl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) (tₕ tₚ tₚᵢ : ℕ)
    (hBound : IsProverQueryBound maliciousProver tₕ tₚ tₚᵢ)
    (hRounds : DuplexSpongeFS.NondegenerateRounds pSpec) : discreteTVDist
    (hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver (d2sTraceSalted
    (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
    (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
    (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
    ≤ hyb0Hyb1Bound U tₕ tₚ tₚᵢ
      (L_totalRateBlocks (U := U) δ pSpec) := by
  obtain rfl : (‹DecidableEq StmtIn›) = instDecidableEqOfVCVCompatible := Subsingleton.elim _ _
  obtain rfl : (‹DecidableEq U›) = instDecidableEqOfVCVCompatible := Subsingleton.elim _ _
  exact Hyb0Hyb1.hyb0_hyb1_indistinguishability_shared
    oSpecImpl V maliciousProver hRounds tₕ tₚ tₚᵢ hBound

/-- **[CO25, Claim 5.21]** `Δ(Hyb₀, Hyb₁) ≤ Q²/|Σ|^c` (`quadraticHybridBound`), where
`Q = t_h + t_p + t_{p⁻¹} + L + 1`; used in the Lemma 5.1 assembly. -/
theorem hyb0_hyb1_indistinguishability_quadratic
    {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (oSpecImpl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) (tₕ tₚ tₚᵢ : ℕ)
    (hBound : IsProverQueryBound maliciousProver tₕ tₚ tₚᵢ)
    (hRounds : DuplexSpongeFS.NondegenerateRounds pSpec) : discreteTVDist
    (hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver (d2sTraceSalted
    (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
    (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
    (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
    ≤ quadraticHybridBound U tₕ tₚ tₚᵢ
      (L_totalRateBlocks (U := U) δ pSpec) := by
  obtain rfl : (‹DecidableEq StmtIn›) = instDecidableEqOfVCVCompatible := Subsingleton.elim _ _
  obtain rfl : (‹DecidableEq U›) = instDecidableEqOfVCVCompatible := Subsingleton.elim _ _
  simpa only [quadraticHybridBound, Hyb0Hyb1.hybridQueryBudget, Nat.cast_add, Nat.cast_one,
    add_assoc, add_comm, add_left_comm] using
    Hyb0Hyb1.hyb0_hyb1_indistinguishability_shared_quadratic
      (T_H := T_H) (T_P := T_P) (Salt := Salt)
      oSpecImpl V maliciousProver hRounds tₕ tₚ tₚᵢ hBound

/-- Combined-query budget version: the prover contributes at most `t` counted calls. -/
theorem hyb0_hyb1_indistinguishability_quadratic_total
    {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (oSpecImpl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) (t : ℕ)
    (hBound : IsQueryBoundP maliciousProver
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t)
    (hRounds : DuplexSpongeFS.NondegenerateRounds pSpec) : discreteTVDist
    (hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver (d2sTraceSalted
    (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
    (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
    (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
    ≤ quadraticHybridBound U 0 t 0
      (L_totalRateBlocks (U := U) δ pSpec) := by
  obtain rfl : (‹DecidableEq StmtIn›) = instDecidableEqOfVCVCompatible := Subsingleton.elim _ _
  obtain rfl : (‹DecidableEq U›) = instDecidableEqOfVCVCompatible := Subsingleton.elim _ _
  simpa only [quadraticHybridBound, Hyb0Hyb1.hybridQueryBudget, Nat.cast_add, Nat.cast_one,
    add_assoc, add_comm, add_left_comm] using
    Hyb0Hyb1.hyb0_hyb1_indistinguishability_shared_quadratic_total
      (T_H := T_H) (T_P := T_P) (Salt := Salt)
      oSpecImpl V maliciousProver hRounds t hBound

end

end DuplexSpongeFS.KeyLemma
