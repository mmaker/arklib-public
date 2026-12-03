/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.PhaseSplit

/-!
# Per-round charging for the verifier phase of [CO25, Claim 5.22], step (V)

The Claim 5.22 verifier phase is charged the per-round sum `Σ_i ε_cdc,i`: the honest
verifier makes at most one verifier message-slot query per round, and round `i` costs
`ε_cdc,i`. The native labelled-query simulation theorem adds these costs directly, retaining
the joint output and cache through adaptive continuations. It applies the existing
cache/fiber answer-state law at verifier-message queries and exact equality at other queries.

`tvDist_run'_simulateQ_cacheImpl_fiberCacheImpl_le_sum` permits any separate budgets `k i`
and yields exactly `Σ_i k i · ε_cdc,i`, including arbitrary inherited caches.

* **`hVer_of_perRoundQueryBound`** — the (V) interface of
  `hyb1_hyb2_indistinguishability_of_verifier_bisim_budget`,
  reduced to the purely *combinatorial* obligation
  `∀ i x, IsQueryBoundP ((hybridGameTailO gImpl V x).run) (isVerifierMessageQueryAt i) 1`;
  `hVer_of_perRoundQueryBoundN` is the general-budget form.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open OracleComp.ProgramLogic.Relational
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

variable (decoderBias : Codec.DecoderBias codec)

noncomputable local instance verifierHybridSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

/-! ## Round-indexed verifier message-slot predicate -/

/-! ## Sum of the per-round query costs -/

section Chain

variable (oSpecImpl : QueryImpl oSpec ProbComp)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] [VCVCompatible Salt] in
omit [SpongeSize U] in
/-- **Per-round verifier-phase bound.**  A computation over the wide `gSpec` game surface
that makes at most `k i` verifier message-slot queries at each round `i`, interpreted
(`simulateQ`) by the lazy `Hyb₁` handler and by the `Hyb_{1.5}` fiber handler, agrees to within
`Σ_i k i · ε_cdc,i`, at every inherited cache. -/
theorem tvDist_run'_simulateQ_cacheImpl_fiberCacheImpl_le_sum
    {α : Type}
    (oa : OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
      (gSpec (U := U) StmtIn pSpec δ)) α)
    {k : pSpec.ChallengeIdx → ℕ}
    (hqb : ∀ i : pSpec.ChallengeIdx, IsQueryBoundP oa
      (isVerifierMessageQueryAt (oSpec := oSpec) (U := U) (StmtIn := StmtIn)
        (pSpec := pSpec) (δ := δ) i) (k i))
    (c : (gSpec (U := U) StmtIn pSpec δ).QueryCache) :
    discreteTVDist ((simulateQ (hybVerifierMessageCacheImpl (U := U) oSpecImpl) oa).run' c)
        ((simulateQ (hybFiberCacheImpl (U := U) oSpecImpl) oa).run' c)
      ≤ ∑ i, (k i : ℝ) * ((decoderBias.bound i : ℝ)) := by
  classical
  let label : (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
      (gSpec (U := U) StmtIn pSpec δ)).Domain → Option pSpec.ChallengeIdx
    | .inr (.inl qc) => some qc.1
    | _ => none
  refine (discreteTVDist.map_le _ _ Prod.fst).trans
    (discreteTVDist_simulateQ_run_le_sum_queryBounds
      (hybVerifierMessageCacheImpl (U := U) oSpecImpl)
      (hybFiberCacheImpl (U := U) oSpecImpl) label
      (fun i => (decoderBias.bound i : ℝ)) (fun _ => NNReal.zero_le_coe) ?_ ?_ oa ?_ c)
  · intro t i ht s
    rcases t with qS | qc | qU | qN
    all_goals simp only [label] at ht
    · contradiction
    · cases Option.some.inj ht
      exact tvDist_run_verifierMessageSlot_cacheImpl_fiberCacheImpl_le oSpecImpl decoderBias qc s
    · contradiction
    · contradiction
  · intro t ht s
    apply run_cacheImpl_eq_fiberCacheImpl_offVerifierMessage oSpecImpl t _ s
    rcases t with qS | qc | qU | qN <;> simp_all [label, isVerifierMessageQuery]
  · intro i
    have predicate : (fun t => label t = some i) =
        isVerifierMessageQueryAt (oSpec := oSpec) (U := U) (StmtIn := StmtIn)
          (pSpec := pSpec) (δ := δ) i := by
      funext t
      rcases t with qS | qc | qU | qN <;> simp [label, isVerifierMessageQueryAt]
    simpa only [predicate] using hqb i

end Chain

/-! ## The (V) interface of `hyb1_hyb2_indistinguishability_of_verifier_bisim_budget` -/

section Interface

variable (oSpecImpl : QueryImpl oSpec ProbComp)
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

omit [VCVCompatible Salt] in
omit [VCVCompatible StmtIn] in
/-- **Obligation (V), reduced to a per-round query count.**

If, at every prover-phase outcome `x`, the `Hyb₁`-side verifier tail makes at most `k i`
verifier message-slot queries at verifier message round `i`, then the two verifier continuations are
within
`Σ_i k i · ε_cdc,i`. -/
theorem hVer_of_perRoundQueryBoundN
    {M : Type} [Inhabited M]
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      (gSpec (U := U) StmtIn pSpec δ) M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (gSpec (U := U) StmtIn pSpec δ))
    {k : pSpec.ChallengeIdx → ℕ}
    (hcount : ∀ (x : HybProverOutcome (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
        (U := U) (T_H := T_H) (T_P := T_P) (δ := δ) (gSpec (U := U) StmtIn pSpec δ) M)
      (i : pSpec.ChallengeIdx),
      IsQueryBoundP ((hybridGameTailO (T_H := T_H) (T_P := T_P) gImpl V x).run)
        (isVerifierMessageQueryAt (oSpec := oSpec) (U := U) (StmtIn := StmtIn)
          (pSpec := pSpec) (δ := δ) i) (k i))
    (x : HybProverOutcome (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
      (U := U) (T_H := T_H) (T_P := T_P) (δ := δ) (gSpec (U := U) StmtIn pSpec δ) M)
    (c : (gSpec (U := U) StmtIn pSpec δ).QueryCache) :
    discreteTVDist
      (hyb3VerifierCont (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (StmtOut := StmtOut)
        (hybVerifierMessageCacheImpl (U := U) oSpecImpl) gImpl V traceMap x c)
      (hyb3VerifierCont (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (StmtOut := StmtOut)
        (hybFiberCacheImpl (U := U) oSpecImpl) gImpl V traceMap x c)
      ≤ ∑ i, (k i : ℝ) * ((decoderBias.bound i : ℝ)) := by
  classical
  rw [hyb3VerifierCont, hyb3VerifierCont]
  refine le_trans (discreteTVDist.bind_le _ _ _) ?_
  exact tvDist_run'_simulateQ_cacheImpl_fiberCacheImpl_le_sum (U := U) decoderBias oSpecImpl _
    (hcount x) c

omit [VCVCompatible Salt] in
omit [VCVCompatible StmtIn] in
/-- **Obligation (V) at one query per round.**

At most one verifier message-slot query per verifier message round gives `Σ_i ε_cdc,i` — exactly the
`hVer` hypothesis of `hyb1_hyb2_indistinguishability_of_verifier_bisim_budget`. -/
theorem hVer_of_perRoundQueryBound
    {M : Type} [Inhabited M]
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      (gSpec (U := U) StmtIn pSpec δ) M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (gSpec (U := U) StmtIn pSpec δ))
    (hcount : ∀ (x : HybProverOutcome (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
        (U := U) (T_H := T_H) (T_P := T_P) (δ := δ) (gSpec (U := U) StmtIn pSpec δ) M)
      (i : pSpec.ChallengeIdx),
      IsQueryBoundP ((hybridGameTailO (T_H := T_H) (T_P := T_P) gImpl V x).run)
        (isVerifierMessageQueryAt (oSpec := oSpec) (U := U) (StmtIn := StmtIn)
          (pSpec := pSpec) (δ := δ) i) 1)
    (x : HybProverOutcome (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
      (U := U) (T_H := T_H) (T_P := T_P) (δ := δ) (gSpec (U := U) StmtIn pSpec δ) M)
    (c : (gSpec (U := U) StmtIn pSpec δ).QueryCache) :
    discreteTVDist
      (hyb3VerifierCont (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (StmtOut := StmtOut)
        (hybVerifierMessageCacheImpl (U := U) oSpecImpl) gImpl V traceMap x c)
      (hyb3VerifierCont (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (StmtOut := StmtOut)
        (hybFiberCacheImpl (U := U) oSpecImpl) gImpl V traceMap x c)
      ≤ (∑ i, (decoderBias.bound i : ℝ)) := by
  refine le_trans (hVer_of_perRoundQueryBoundN (U := U) decoderBias oSpecImpl gImpl V traceMap
    (k := fun _ => 1) hcount x c) (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => by simp

omit [VCVCompatible StmtIn] [SpongeSize U] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Total-query alternative to per-round charging. It is valid at every inherited cache,
without asserting that the verifier visits each protocol round at most once. -/
theorem tvDist_run'_simulateQ_cacheImpl_fiberCacheImpl_le_total
    {α : Type}
    (oa : OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
      (gSpec (U := U) StmtIn pSpec δ)) α)
    {budget : ℕ}
    (h : IsQueryBoundP oa (isVerifierMessageQuery (oSpec := oSpec) (U := U)
      (verifierMessageSpec := gSpec (U := U) StmtIn pSpec δ)) budget)
    (c : (gSpec (U := U) StmtIn pSpec δ).QueryCache) :
    discreteTVDist ((simulateQ (hybVerifierMessageCacheImpl (U := U) oSpecImpl) oa).run' c)
      ((simulateQ (hybFiberCacheImpl (U := U) oSpecImpl) oa).run' c) ≤
      (budget : ℝ) * (⨆ i, (decoderBias.bound i : ℝ)) := by
  exact discreteTVDist_simulateQ_run'_le_queryBound_mul_slack
    (hybVerifierMessageCacheImpl (U := U) oSpecImpl)
    (hybFiberCacheImpl (U := U) oSpecImpl)
    (Real.iSup_nonneg fun i => NNReal.zero_le_coe)
    (isVerifierMessageQuery (oSpec := oSpec) (U := U)
      (verifierMessageSpec := gSpec (U := U) StmtIn pSpec δ))
    (fun t ht s => tvDist_run_cacheImpl_fiberCacheImpl_le_iSup decoderBias oSpecImpl t ht s)
    (fun t ht s => run_cacheImpl_eq_fiberCacheImpl_offVerifierMessage oSpecImpl t ht s)
    oa h c

end Interface

end

end DuplexSpongeFS.KeyLemma
