/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.VerifierHybrid

/-!
# Assembling the codec hybrid bound

The prover phase contributes `θ★ · ⨆ i, ε_cdc,i`. A supplied verifier-continuation bound
adds `εV`, while the exact bisimulation identifies the intermediate fiber game with lazy
`Hyb₂`. Eager/lazy transport gives the same bound for the public hybrids.

The per-round and total-query specializations are assembled in `Hyb1Hyb2Distance.lean`.
**Why the bisimulation needs halt-on-abort semantics.** Had `hybridGame` *de-aborted* after a
prover-phase abort, `Hyb₂`'s `D2SAlgoMemo` would be reset while `Hyb₁`'s verifier message table
persisted, which would make the cache/memo-equality coupling fail. The game instead halts on
abort (prover abort halts *both* games; see `hybridGame_run_eq_prover_verifier_bind`'s abort case
in `Games.lean`), so the divergent path is structurally absent, and the
bisimulation is proved as `evalDist_fiber_hybrid_eq_codec_hybrid` there.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open OracleComp.UniformPreimage DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage

namespace DuplexSpongeFS.KeyLemma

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

noncomputable local instance reductionSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

omit [VCVCompatible Salt] in
/-- **[CO25, Claim 5.22]** Reduced to its two remaining interfaces — tight (cushion-free) form.

Assuming
* `hVer` — the verifier-phase budget: at every prover-phase outcome and cache state, the two
  verifier continuations (lazy `Hyb₁` handler vs `Hyb_{1.5}` fiber handler) are within `εV`;
  and
* `hBisim` — the exact `Hyb_{1.5} ≡𝒟 lazy-Hyb₂` bisimulation,

the two proven legs compose directly:
`Δ(Hyb₁, Hyb₂) ≤ θ★ · ⨆_i ε_cdc,i + εV` with `θ★ = tₚ` — the prover phase is charged
`θ★ · ⨆_i ε_cdc,i` by the phase-split assembly and the verifier phase `εV` by `hVer`.
The per-round specialization sets `εV = ∑ i, ε_cdc,i`; the general statement also
allows the total-query verifier allowance. -/
theorem hyb1_hyb2_indistinguishability_of_verifier_bisim_budget
    {T_H : Type} {T_P : Type}
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (decoderBias : Codec.DecoderBias codec)
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (tₕ tₚ tₚᵢ : ℕ)
    (hBound : IsProverQueryBound maliciousProver tₕ tₚ tₚᵢ)
    {εV : ℝ} (hεV0 : 0 ≤ εV)
    (hVer : ∀ (x : HybProverOutcome (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
        (U := U) (T_H := T_H) (T_P := T_P) (δ := δ) (gSpec (U := U) StmtIn pSpec δ) PUnit)
      (c : (gSpec (U := U) StmtIn pSpec δ).QueryCache),
      discreteTVDist
        (hyb3VerifierCont (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (StmtOut := StmtOut)
          (hybVerifierMessageCacheImpl (U := U) oSpecImpl)
          (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) V
          (hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
            (pSpec := pSpec) (U := U)) x c)
        (hyb3VerifierCont (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (StmtOut := StmtOut)
          (hybFiberCacheImpl (U := U) oSpecImpl)
          (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) V
          (hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
            (pSpec := pSpec) (U := U)) x c)
        ≤ εV)
    (hBisim :
      (letI : MeasurableSpace (Option (BasicFiatShamirGameOutput (oSpec := oSpec)
        (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := ⊤
      𝒟[hybridGameDist (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
          (pSpec := pSpec) (U := U)
          (init := (pure ∅ : ProbComp (gSpec (U := U) StmtIn pSpec δ).QueryCache))
          (impl := hybFiberCacheImpl (U := U) oSpecImpl)
          (gImpl := hyb1GImpl) V maliciousProver
          (hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
            (pSpec := pSpec) (U := U))]
        = 𝒟[hybridGameDist (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
            (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
            (pSpec := pSpec) (U := U)
            (init := (pure ∅ : ProbComp (eSpec (U := U) StmtIn pSpec δ).QueryCache))
            (impl := hybVerifierMessageCacheImpl (U := U) oSpecImpl)
            (gImpl := hyb2GImpl (Salt := Salt) (StmtIn := StmtIn) (U := U)
              (pSpec := pSpec) (δ := δ))
            V maliciousProver
            (hyb2TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
              (pSpec := pSpec) (U := U))])) :
    discreteTVDist
      (hyb1 (δ := δ) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (Salt := Salt)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
      (hyb2 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
    ≤ (θStar tₕ tₚ tₚᵢ : ℝ) * (⨆ i, (decoderBias.bound i : ℝ)) + εV := by
  classical
  rw [discreteTVDist.congr_evalDistEq
    (evalDistEq_iff_evalDist_eq.mpr
      (evalDist_hyb1_eq_cacheImpl (U := U) oSpecImpl V maliciousProver))
    (evalDistEq_iff_evalDist_eq.mpr
      ((evalDist_hyb2_eq_cacheImpl (U := U) oSpecImpl V maliciousProver).trans hBisim.symm))]
  exact tvDist_hybridGameDist_cacheImpl_fiberCacheImpl_le
    (T_H := T_H) (T_P := T_P) decoderBias oSpecImpl
    (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ))
    (fun gq m => isQueryBoundP_verifierMessageNarrow_run_hyb1GImpl gq m)
    V maliciousProver hBound.2.1
    (hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
      (pSpec := pSpec) (U := U)) hεV0 hVer

end

end DuplexSpongeFS.KeyLemma
