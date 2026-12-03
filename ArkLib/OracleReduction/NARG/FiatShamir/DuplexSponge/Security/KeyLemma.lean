/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Games
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Deabort
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1Distance
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2Distance
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb2Hyb3Distance
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4Distance
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.QueryBudget

/-!
# Duplex-sponge to standard Fiat--Shamir comparison

Stable public entry point for the Section 5.8 hybrid chain.  The common experiments and
bounds live in `KeyLemma.Games`; Claims 5.22–5.24 live in their claim modules below this
directory. The sharp assembly retains the Claim 5.22 minimum; the closed-form
public bound is `3 Q² / |Σ|^c` plus the codec error.

- `discreteTVDist_dsfs_canonicalFS_le_of_total_query_budget` supplies the combined-budget
  distance estimate used by Theorems 6.1 and 6.2.
- `isQueryBoundP_verifierMessage_d2sAlgo` separately bounds the transformed prover's queries.
- `discreteTVDist_dsfs_canonicalFS_le` retains the paper's separate-budget interface.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  -- [CO25, Definition 4.1] codec: supplies sizes and Serialize/Deserialize via projections.
  [codec : Codec pSpec U]
  {δ : Nat}
  -- Pre-encoded salt type used by FS-standard side (paper's `{0,1}^{δ⋆}`); bridged from the
  -- on-sponge `Vector U δ` salt via `SaltCodec.encode = bin` ([CO25, §5.4 and §5.8]).
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type}
  {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

section KeyLemma

open scoped NNReal

/-- The salt-inclusive scalar `L_total` used throughout the four-hop Section-5 argument: the
paper's `L = L_δ + L_P + L_V` (Eq. (8)). It includes the initial salt absorption, and is not a
cursor-derived replay count. -/
abbrev hybridVerifierBlocks (δ : Nat) (pSpec : ProtocolSpec n)
    [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] : Nat :=
  L_totalRateBlocks (U := U) δ pSpec

/-! ### Main lemma 5.1: distance bounds for the concrete salted transforms -/

/-- **[CO25, Lemma 5.1]** Sharp distance component, retaining the Claim 5.22 minimum.
The transforms are fixed to `ProverTransform.d2sAlgo` and `d2sTraceSalted`, as required
by the Section 6 game identities. `discreteTVDist_dsfs_canonicalFS_le` derives the simpler
closed form; query accounting is proved separately by `isQueryBoundP_verifierMessage_d2sAlgo`.

`hRounds` generalizes the paper's paired schedule: both parties occur, the schedule strictly
alternates, and every message has positive encoded length; either party may start or finish.
The common four-hop verifier count is
the scalar `hybridVerifierBlocks δ pSpec = L_δ + L_schedule`; it includes salt work but
  does not
introduce a cursor-replay count. -/
theorem discreteTVDist_dsfs_canonicalFS_le_hybrid_envelope
    (decoderBias : Codec.DecoderBias codec)
    {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (oSpecImpl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (tₕ tₚ tₚᵢ : ℕ) (hRounds : DuplexSpongeFS.NondegenerateRounds pSpec) :
    ∀ (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ),
    IsProverQueryBound maliciousProver tₕ tₚ tₚᵢ → discreteTVDist
    (hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
    (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    (hyb4 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
    (ProverTransform.d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    ≤ 2 * quadraticHybridBound U tₕ tₚ tₚᵢ (hybridVerifierBlocks (U := U) δ pSpec)
      + hyb1Hyb2Envelope U tₕ tₚ tₚᵢ (hybridVerifierBlocks (U := U) δ pSpec)
          decoderBias.bound := by
  classical
  intro maliciousProver hMaliciousBound
  have h01 : discreteTVDist
      (hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
        (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
      (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
      ≤ quadraticHybridBound U tₕ tₚ tₚᵢ (hybridVerifierBlocks (U := U) δ pSpec) := by
    simpa only [hybridVerifierBlocks] using
      (hyb0_hyb1_indistinguishability_quadratic (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver tₕ tₚ tₚᵢ
        hMaliciousBound hRounds)
  have h12 := hyb1_hyb2_indistinguishability
    (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
    (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
    (pSpec := pSpec) (U := U) decoderBias oSpecImpl V maliciousProver tₕ tₚ tₚᵢ
    hMaliciousBound hRounds
  have h23 := discreteTVDist_hyb2_hyb3_eq_zero
    (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
    (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
    (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
  have h34 : discreteTVDist
      (hyb3 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
      (hyb4 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
        (ProverTransform.d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
      ≤ quadraticHybridBound U tₕ tₚ tₚᵢ (hybridVerifierBlocks (U := U) δ pSpec) := by
    simpa only [hybridVerifierBlocks] using
      (hyb3_hyb4_indistinguishability_quadratic (T_H := T_H) (T_P := T_P)
        oSpecImpl V maliciousProver tₕ tₚ tₚᵢ hMaliciousBound hRounds)
  have hb := (discreteTVDist.triangle _ _ _).trans (add_le_add h01
    ((discreteTVDist.triangle _ _ _).trans (add_le_add h12
      ((discreteTVDist.triangle _ _ _).trans (add_le_add h23.le h34)))))
  linarith

/-- **[CO25, Lemma 5.1]** With unbiased codecs, the middle hop costs zero rather than a third
collision term. -/
theorem discreteTVDist_dsfs_canonicalFS_le_of_zero_bias
    (decoderBias : Codec.DecoderBias codec)
    {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (oSpecImpl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (tₕ tₚ tₚᵢ : ℕ) (hRounds : DuplexSpongeFS.NondegenerateRounds pSpec)
    (hBias : ∀ i, decoderBias.bound i = 0) :
    ∀ (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ),
    IsProverQueryBound maliciousProver tₕ tₚ tₚᵢ → discreteTVDist
    (hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
    (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    (hyb4 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
    (ProverTransform.d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    ≤ 2 * quadraticHybridBound U tₕ tₚ tₚᵢ (hybridVerifierBlocks (U := U) δ pSpec) := by
  intro maliciousProver hBound
  have hb := discreteTVDist_dsfs_canonicalFS_le_hybrid_envelope
    (T_H := T_H) (T_P := T_P) (Salt := Salt)
    decoderBias oSpecImpl V tₕ tₚ tₚᵢ hRounds maliciousProver hBound
  have hm : hyb1Hyb2Envelope U tₕ tₚ tₚᵢ (hybridVerifierBlocks (U := U) δ pSpec)
      decoderBias.bound ≤ 0 := by
    unfold hyb1Hyb2Envelope
    refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    simp [hBias]
  linarith

/-- **[CO25, Lemma 5.1]** For the concrete prover and trace transforms, every
`(t_h, t_p, t_{p⁻¹})`-query malicious prover satisfies
`Δ(Hyb₀, Hyb₄) ≤ 3Q² / |Σ|^c + t_p · max_i ε_i + ∑_i ε_i`.
The independent lemma `isQueryBoundP_verifierMessage_d2sAlgo` bounds the transformed
prover by `t_p` single-salt FS queries.
Here `Q = t_h + t_p + t_{p⁻¹} + L + 1` and `L = L_δ + L_P + L_V` includes salt work.

`NondegenerateRounds` allows either party
at either endpoint while requiring both parties, strict alternation and positive encoded lengths.
Both experiments sample their oracle functions at initialization and use the same stateless
ambient handler. The transforms are `d2sAlgo` and `d2sTraceSalted`.
The public security theorems use the combined-budget distance estimate below and the
independent query bound. -/
theorem discreteTVDist_dsfs_canonicalFS_le
    (decoderBias : Codec.DecoderBias codec)
    {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (oSpecImpl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (tₕ tₚ tₚᵢ : ℕ) (hRounds : DuplexSpongeFS.NondegenerateRounds pSpec) :
    ∀ (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ),
    IsProverQueryBound maliciousProver tₕ tₚ tₚᵢ → discreteTVDist
    (hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
    (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    (hyb4 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
    (ProverTransform.d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    ≤ (ηStar U tₕ tₚ tₚᵢ (hybridVerifierBlocks (U := U) δ pSpec)
      (εcodec := decoderBias.bound) : ℝ) := by
  intro maliciousProver hMaliciousBound
  have hb := discreteTVDist_dsfs_canonicalFS_le_hybrid_envelope
    (T_H := T_H) (T_P := T_P) (Salt := Salt)
    decoderBias oSpecImpl V tₕ tₚ tₚᵢ hRounds maliciousProver hMaliciousBound
  apply hb.trans
  have hg : hyb1Hyb2Envelope U tₕ tₚ tₚᵢ (hybridVerifierBlocks (U := U) δ pSpec)
      decoderBias.bound ≤ hyb1Hyb2GlobalBound U tₕ tₚ tₚᵢ (hybridVerifierBlocks (U := U) δ pSpec)
      decoderBias.bound := (min_le_right _ _).trans (min_le_right _ _)
  have hid := hybridBounds_sum_eq_etaStar (U := U) (codec := codec)
    decoderBias tₕ tₚ tₚᵢ (hybridVerifierBlocks (U := U) δ pSpec)
  linarith

/-- **[CO25, Lemma 5.1]** Distance bound with one combined prover budget; no sum of
separate maxima. This is the combined-budget formulation of the main reduction lemma. -/
theorem discreteTVDist_dsfs_canonicalFS_le_of_total_query_budget
    (decoderBias : Codec.DecoderBias codec)
    {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (oSpecImpl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (t : ℕ) (hRounds : DuplexSpongeFS.NondegenerateRounds pSpec) :
    ∀ (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ),
    IsQueryBoundP maliciousProver
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t → discreteTVDist
    (hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
    (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    (hyb4 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
    (ProverTransform.d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
    ≤ ηStar U 0 t 0 (hybridVerifierBlocks (U := U) δ pSpec) decoderBias.bound := by
  classical
  intro maliciousProver hMaliciousBound
  have h01 : discreteTVDist
      (hyb0 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
        (d2sTraceSalted (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
      (hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
      ≤ quadraticHybridBound U 0 t 0 (hybridVerifierBlocks (U := U) δ pSpec) := by
    simpa only [hybridVerifierBlocks] using
      (hyb0_hyb1_indistinguishability_quadratic_total (T_H := T_H) (T_P := T_P) (δ := δ)
        (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver t
        hMaliciousBound hRounds)
  have h12 := hyb1_hyb2_indistinguishability_with_global_collision_bound_of_total_query_budget
    (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
    decoderBias oSpecImpl hRounds V maliciousProver hMaliciousBound
  have hq : (Hyb0Hyb1.hybridQueryBudget 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) : ℝ) ^ 2 /
      (Fintype.card U : ℝ) ^ (SpongeSize.C U) =
      quadraticHybridBound U 0 t 0 (hybridVerifierBlocks (U := U) δ pSpec) := by
    simp only [Hyb0Hyb1.hybridQueryBudget, quadraticHybridBound, hybridVerifierBlocks, Nat.zero_add,
      Nat.add_zero, Nat.cast_add, Nat.cast_one]
    congr 2
    ring
  rw [hq] at h12
  have h23 := discreteTVDist_hyb2_hyb3_eq_zero (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
    (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
    (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
  have h34 : discreteTVDist
      (hyb3 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
      (hyb4 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver
        (ProverTransform.d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)))
      ≤ quadraticHybridBound U 0 t 0 (hybridVerifierBlocks (U := U) δ pSpec) := by
    simpa only [hybridVerifierBlocks] using
      (hyb3_hyb4_indistinguishability_quadratic_total (T_H := T_H) (T_P := T_P)
        oSpecImpl V maliciousProver t hMaliciousBound hRounds)
  have hb := (discreteTVDist.triangle _ _ _).trans (add_le_add h01
    ((discreteTVDist.triangle _ _ _).trans (add_le_add h12
      ((discreteTVDist.triangle _ _ _).trans (add_le_add h23.le h34)))))
  unfold ηStar
  unfold hyb1Hyb2Bound at hb
  linarith

end KeyLemma

end DuplexSpongeFS.KeyLemma
