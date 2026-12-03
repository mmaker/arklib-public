/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Games
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Execution.LazySampling

/-!
# The lazy real oracle for `Hyb₀`

`Hyb₀`, which samples the random function and permutation eagerly, has the law of the same game
run against the lazily sampling handler `lazyRealImpl` ([CO25, §5.8]).
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec DuplexSpongeFS.Execution
open scoped ENNReal

namespace DuplexSpongeFS.KeyLemma.LazyReal

noncomputable section

section DSFS

open OracleComp.RandomPermutation

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type} [VCVCompatible StmtIn]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]

omit [VCVCompatible StmtIn] [VCVCompatible U] [SpongeUnit U] in
/-- The `Hyb₀` handler reads its carrier and never writes it. -/
lemma hyb0Impl_run (oSpecImpl : QueryImpl oSpec ProbComp)
    (q : (oSpec + duplexSpongeOracle StmtIn U).Domain)
    (k : DuplexSpongeOracleFamily StmtIn U) :
    (hyb0Impl (StmtIn := StmtIn) (U := U) oSpecImpl q).run k
      = (do let a ← dsEagerImpl oSpecImpl k q; pure (a, k)) := by
  rcases q with qS | qh | qp
  · simp [hyb0Impl, DuplexSpongeOracleFamily.withOracle, dsEagerImpl, StateT.run_lift]
  · rfl
  · rcases qp with s | s
    · rfl
    · rfl

omit [VCVCompatible StmtIn] [VCVCompatible U] [SpongeUnit U] in
/-- Running `Hyb₀`'s handler at a fixed realization is running the stateless `dsEagerImpl`. -/
lemma simulateQ_hyb0Impl_run' (oSpecImpl : QueryImpl oSpec ProbComp) {γ : Type}
    (oa : OracleComp (oSpec + duplexSpongeOracle StmtIn U) γ)
    (k : DuplexSpongeOracleFamily StmtIn U) :
    (simulateQ (hyb0Impl oSpecImpl) oa).run' k = simulateQ (dsEagerImpl oSpecImpl k) oa :=
  simulateQ_run'_eq_of_readOnly _ _ k (fun q => hyb0Impl_run oSpecImpl q k) oa

/-- **Lazification.** For any source computation, sampling `(h, p) ← 𝒟_𝔖` eagerly and running
`hyb0Impl` has the law of running `lazyRealImpl` from the empty state. -/
theorem evalDist_hyb0Init_bind_run'_eq_lazyRealImpl
    (oSpecImpl : QueryImpl oSpec ProbComp) {γ : Type} [MeasurableSpace γ]
    (oa : OracleComp (oSpec + duplexSpongeOracle StmtIn U) γ) :
    𝒟[do
      let k ← hyb0Init (StmtIn := StmtIn) (U := U)
      (simulateQ (hyb0Impl oSpecImpl) oa).run' k]
      = 𝒟[(simulateQ (lazyRealImpl oSpecImpl) oa).run'
          (emptyLazyRealState (StmtIn := StmtIn) (U := U))] := by
  change 𝒟[do
    let fam ← DuplexSpongeOracleFamily.sample StmtIn U
    (simulateQ (hyb0Impl oSpecImpl) oa).run' fam] = _
  simp only [simulateQ_hyb0Impl_run']
  exact evalDist_sample_bind_simulateQ_eq_lazyRealImpl oSpecImpl oa

end DSFS

section GameLevel

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [VCVCompatible Salt] in
/-- **[CO25, §5.8]** `Hyb₀` has the law of the same game run against the lazily sampling
handler `lazyRealImpl` from the empty state. -/
theorem evalDist_hyb0_eq_lazyReal
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
      (pSpec := pSpec) (U := U) (duplexSpongeOracle StmtIn U)) :
    (letI : MeasurableSpace (Option (BasicFiatShamirGameOutput (oSpec := oSpec)
      (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := ⊤
    𝒟[hyb0 (Salt := Salt) (δ := δ) (StmtOut := StmtOut) oSpecImpl V P traceMap]
      = 𝒟[mappedDSFSGameDist (instSampleable := SampleableType.ofFintype U)
          (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
          (Salt := Salt) (δ := δ)
          (init := (pure (emptyLazyRealState (StmtIn := StmtIn) (U := U))))
          (impl := lazyRealImpl oSpecImpl) V P traceMap]) := by
  let : MeasurableSpace (Option (BasicFiatShamirGameOutput (oSpec := oSpec)
      (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := ⊤
  simp only [hyb0, mappedDSFSGameDist, dsfsGameDist, pure_bind]
  let : MeasurableSpace (Option (DSFSGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (U := U) (δ := δ))) := ⊤
  refine ((evalDistEq_iff_evalDist_eq.mpr ?_).bind_left _).evalDist_eq
  exact evalDist_hyb0Init_bind_run'_eq_lazyRealImpl (StmtIn := StmtIn) (U := U) oSpecImpl
    (dsfsGame V P)

end GameLevel

end

end DuplexSpongeFS.KeyLemma.LazyReal
