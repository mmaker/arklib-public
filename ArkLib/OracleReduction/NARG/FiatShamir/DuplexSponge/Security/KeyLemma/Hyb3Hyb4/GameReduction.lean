/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Bounds
public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.LoggedRun

/-!
# Game reduction for [CO25, Claim 5.24]

Memo behavior, prover-phase equality, and the eager-carrier decomposition used to reduce
Claim 5.24 to its verifier-phase coupling.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

open scoped NNReal ENNReal

namespace DuplexSpongeFS.KeyLemma

/-! ## 2. Memo-hit behavior of the `Hyb_3` codec bridge

On a `tr_i` memo hit, `d2sCodecBridgeImplMemo` re-issues the (deterministic) `φ⁻¹` parse and
the `fᵢ`-query at the decoded key — so a `loggingOracle` layer over the ambient
`oSpec + D2SVerifierMessagePlusUnitOracle
  (fsVerifierMessageOracle (StmtIn × Salt) pSpec)` spec records
**exactly one `fsVerifierMessageOracle` entry per `gᵢ`-call**, hit or miss — and returns the cached
`ρ̂ᵢ` with the memo unchanged (no `ψ⁻¹` resample, no insert).  This per-call logging uniformity
across `Hyb_1`–`Hyb_4` is what makes `Hyb_3`'s verifier-phase verifier message log match
`fsSaltedVerify`'s round queries (conditioned on honest backtrack reconstruction). -/

section MemoHit

open DuplexSpongeFS.ProverTransform

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U]
  [codec : Codec pSpec U]
  {δ : ℕ}
  [DecidableEq StmtIn] [DecidableEq U] [Fintype U]
  [∀ i, Fintype (pSpec.Challenge i)] [∀ i, DecidableEq (pSpec.Challenge i)]
  [∀ i, Fintype (pSpec.Message i)]
  {Salt : Type} [SaltCodec U δ Salt]

omit [SpongeSize U] in
/-- On a memo hit, the memoized `Hyb_3` codec bridge re-issues the (deterministic) `φ⁻¹`
parse + `fᵢ`-query and returns the cached answer with the memo unchanged — no `ψ⁻¹`
resample, no memo insert. -/
lemma d2sCodecBridgeImplMemo_run_of_lookup_eq_some
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (r : Vector U (verifierMessageSize (pSpec := pSpec) q.1))
    (h : lookupD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ) (Salt := Salt) (pSpec := pSpec)
      memo q.1 q.2.1 (SaltCodec.encode (Salt := Salt) q.2.2.1) q.2.2.2 = some r) :
    (d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
        (Salt := Salt) q).run memo
      = (do
          let _ ← d2sCodecBridgeParseAndQueryF (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
            (Salt := Salt) q.1 q.2.1 (SaltCodec.encode (Salt := Salt) q.2.2.1) q.2.2.2
          pure (r, memo)) := by
  simp only [d2sCodecBridgeImplMemo, StateT.run_bind, StateT.run_get, pure_bind, h]
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run,
    bind_assoc, pure_bind]
  rfl

end MemoHit

/-! ## 3. Prover-phase equality (Claim 5.24)

`hyb4`'s prover surface `d2sAlgo 𝒜` is, as an `AbortComp` value, exactly the image of the raw
`d2fRaw` pipeline run by `hyb3`'s `hybridGame` prover phase (same `gImpl :=
d2sCodecBridgeImplMemo`, same `default` initial states) under the deterministic repackaging
`((stmt, (τ, msgs)), qState, memo) ↦ (stmt, (bin τ, msgs))`.  Consequently the logged prover
phases of the two hybrids coincide up to that output map (`Option.map` through the abort layer,
`Prod.map` through the `loggingOracle` log — the *log itself is untouched*). -/

section ProverPhase

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {ι : Type} {oSpec : OracleSpec ι}
  {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U]
  [codec : Codec pSpec U]
  {δ : ℕ}
  [DecidableEq StmtIn] [DecidableEq U] [Fintype U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)]
  [∀ i, Fintype (pSpec.Challenge i)] [∀ i, DecidableEq (pSpec.Challenge i)]
  {Salt : Type} [SaltCodec U δ Salt]

/-- **[CO25, §5.4]** Items 4–6 repackaging map: project away the `D2SQueryState` and `tr_i` memo and
binarize the salt (`τ̌ := bin τ = SaltCodec.encode τ`). -/
@[simp]
def d2sAlgoRepackage
    (t : ((StmtIn × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) ×
        ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P) ×
      D2SAlgoMemo StmtIn U δ Salt pSpec) :
    StmtIn × FSSaltedNARGString pSpec Salt :=
  (t.1.1.1, (SaltCodec.encode (Salt := Salt) t.1.1.2.1, t.1.1.2.2))

/-- **Prover-phase equality (core form).** `hyb4`'s prover `d2sAlgo 𝒜` *is* the `hyb3` prover
pipeline
`d2fRaw d2sCodecBridgeImplMemo 𝒜 default` followed by the deterministic repackaging map —
a monadic equality in `AbortComp`, not merely a distributional one. -/
lemma d2sAlgo_eq_map_d2fRaw (𝒜 : MaliciousProver oSpec pSpec StmtIn U δ) :
    d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) 𝒜
      = d2sAlgoRepackage (Salt := Salt) <$>
          d2fRaw (T_H := T_H) (T_P := T_P)
            (gImpl := d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
              (δ := δ) (Salt := Salt))
            𝒜 default := by
  simp only [d2sAlgo, D2FQueryProver, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_def, d2sAlgoRepackage]

/-- **Prover-phase equality (logged form).** The `Hyb_4` prover phase — `d2sAlgo 𝒜` simulated
under
`loggingOracle`, exactly as `basicFiatShamirGame` runs it — equals the `Hyb_3` prover phase
(`d2fRaw` under `loggingOracle`, exactly as `hybridGame` runs it) post-composed with
`Option.map d2sAlgoRepackage` on the result.  **The query log is the same.** -/
lemma simulateQ_loggingOracle_d2sAlgo_run (𝒜 : MaliciousProver oSpec pSpec StmtIn U δ) :
    (simulateQ loggingOracle
        (d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) 𝒜)).run
      = (fun p => (p.1.map (d2sAlgoRepackage (Salt := Salt)), p.2)) <$>
        (simulateQ loggingOracle
          (d2fRaw (T_H := T_H) (T_P := T_P)
            (gImpl := d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
              (δ := δ) (Salt := Salt))
            𝒜 default).run).run := by
  rw [d2sAlgo_eq_map_d2fRaw]
  have h' : (d2sAlgoRepackage (Salt := Salt) <$>
        d2fRaw (T_H := T_H) (T_P := T_P)
          (gImpl := d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
            (δ := δ) (Salt := Salt)) 𝒜 default :
        AbortComp _ _)
      = Option.map (d2sAlgoRepackage (Salt := Salt)) <$>
          (d2fRaw (T_H := T_H) (T_P := T_P)
            (gImpl := d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
              (δ := δ) (Salt := Salt)) 𝒜 default).run :=
    OptionT.run_map _ _
  rw [h', simulateQ_map, WriterT.run_map']
  rfl

end ProverPhase

/-! ## 7. Eager-carrier decomposition of `Hyb_3` vs `Hyb_4`

Both `hyb3` and `hyb4` sample the *same* eager salted FS oracle carrier
`k ← D_IP_salted.sample` and then run their games against the fixed `k`
(CO25: "the same `f ← 𝒟_IP`").  The first step of the Claim 5.24 assembly factors this
shared sample out via `discreteTVDist.bind_bind_le_of_forall_le`, reducing the claim to a
per-carrier comparison of the game *bodies*. -/

section GameDecomposition

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- Post-`init` body of `hybridGameDist`, at a fixed verifier message-carrier state `s`.
Verbatim the `hybridGameDist` continuation, so `hybridGameDist_eq_bind` is `rfl`. -/
noncomputable def hybridGameBody
    [∀ i, DecidableEq (pSpec.Message i)]
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    {M : Type} [Inhabited M]
    {σ : Type}
    (impl : QueryImpl
      (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT σ ProbComp))
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) verifierMessageSpec)
    (s : σ) :
    ProbComp (Option <| BasicFiatShamirGameOutput
      (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
      (pSpec := pSpec) (Salt := Salt)) := do
  let hybridOutput ←
    (simulateQ impl
      ((hybridGame
        (δ := δ)
        (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U)
        gImpl V P).run)).run' s
  match hybridOutput with
  | none => return none
  | some (⟨stmtIn, stmtOut, nargString, projectedTrace⟩ :
      (StmtIn × Option StmtOut × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
        TaggedQueryLog (oSpec + verifierMessageSpec))) => do
      let π : FSSaltedNARGString pSpec Salt :=
        (SaltCodec.encode (Salt := Salt) nargString.1, nargString.2)
      let outputFS? ←
        runHybridTraceMap
          (instSampleable := (SampleableType.ofFintype _))
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (Salt := Salt)
          traceMap projectedTrace
      match outputFS? with
      | none => return some (stmtIn, stmtOut, π, [])
      | some fullTraceFS => return some (stmtIn, stmtOut, π, fullTraceFS)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] [VCVCompatible StmtIn] in
/-- `hybridGameDist` is the verifier message-carrier sample bound into `hybridGameBody`. -/
lemma hybridGameDist_eq_bind
    [∀ i, DecidableEq (pSpec.Message i)]
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    {M : Type} [Inhabited M]
    {σ : Type}
    (init : ProbComp σ)
    (impl : QueryImpl
      (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT σ ProbComp))
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) verifierMessageSpec) :
    hybridGameDist (instSampleable := (SampleableType.ofFintype _))
      (δ := δ) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) (Salt := Salt)
        init impl gImpl V P traceMap
      = init >>= hybridGameBody (T_H := T_H) (T_P := T_P) impl gImpl V P traceMap := rfl

/-- Post-`init` body of `basicFiatShamirGameDist`, at a fixed verifier message-carrier state. -/
noncomputable def basicFSGameBody
    {σ : Type}
    (impl : QueryImpl (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StateT σ ProbComp))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : AbortComp (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StmtIn × FSSaltedNARGString pSpec Salt))
    (s : σ) :
    ProbComp (Option <| BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)) :=
  (simulateQ impl (basicFiatShamirGame (V := V) (Salt := Salt) P)).run' s

end GameDecomposition

/-! ## 8. Prover-phase peeling at a fixed carrier

Within a fixed verifier message carrier `k`, both game bodies factor as the **same** logged prover
phase (`hybProverPhase`, the prover-phase equality) followed by their respective verifier
continuations.  `discreteTVDist.bind_bind_le_of_forall_le` then reduces the per-carrier body
distance to an average over prover outcomes of the verifier-continuation distance — the shape the
conditional equivalence and the `E_𝒱` probability tail bound per-outcome. -/

section ProverPhasePeel

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- Outcome type of the logged `Hyb_3`-side prover phase: the (possibly aborted) `d2fRaw`
triple together with the raw prover query log. -/
abbrev HybProverOutcome {κ : Type} (verifierMessageSpec : OracleSpec κ) (M : Type) :=
  Option (((StmtIn × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) ×
      ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P) × M) ×
    QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)

/-- The logged `Hyb_3` prover phase — exactly the first bind of `hybridGame`. -/
noncomputable def hybProverPhase
    [∀ i, DecidableEq (pSpec.Message i)]
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    {M : Type} [Inhabited M]
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (HybProverOutcome (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (T_H := T_H) (T_P := T_P) (δ := δ) verifierMessageSpec M) :=
  (simulateQ loggingOracle
    ((d2fRaw (T_H := T_H) (T_P := T_P) gImpl P default).run)).run

/-- Everything `hybridGame` does after its prover phase, as a function of the (possibly
aborted) prover-phase outcome: on prover abort the game HALTS (halt-on-abort, `getM`), else it
runs `KeyLemma.hybridGameTail`, the verifier half factored out in `KeyLemma.lean`.  Verbatim
the `hybridGame` continuation, so `hybridGame_eq_bind` is `rfl`.  The `O` suffix (for the
`Option`-shaped prover outcome it consumes) distinguishes it from `KeyLemma.hybridGameTail`,
which takes the de-optioned components. -/
noncomputable def hybridGameTailO
    [∀ i, DecidableEq (pSpec.Message i)]
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    {M : Type} [Inhabited M]
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (x : HybProverOutcome (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
      (T_H := T_H) (T_P := T_P) (δ := δ) verifierMessageSpec M) :
    AbortComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StmtIn × Option StmtOut × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
        TaggedQueryLog (oSpec + verifierMessageSpec)) :=
  match x with
  | ⟨proverTriple?, proveQueryLogRaw⟩ => do
    let proverTriple ← proverTriple?.getM
    let stmtIn := proverTriple.1.1.1
    let nargString := proverTriple.1.1.2
    let d2sState₁ := proverTriple.1.2
    let memo₁ := proverTriple.2
    hybridGameTail (T_H := T_H) (T_P := T_P) gImpl V stmtIn nargString d2sState₁ memo₁
      proveQueryLogRaw

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U] [VCVCompatible StmtIn] in
/-- `hybridGame` is its logged prover phase bound into `hybridGameTailO`. -/
lemma hybridGame_eq_bind
    [∀ i, DecidableEq (pSpec.Message i)]
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    {M : Type} [Inhabited M]
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    hybridGame (δ := δ) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) gImpl V P
      = (liftM (hybProverPhase (T_H := T_H) (T_P := T_P) gImpl P) :
            AbortComp _ _) >>=
          hybridGameTailO (T_H := T_H) (T_P := T_P) gImpl V := rfl

/-- The logged `Hyb_4` prover phase — exactly the first bind of `basicFiatShamirGame`. -/
noncomputable def basicFSProverPhase
    (P : AbortComp (oSpec +
        D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
        (StmtIn × FSSaltedNARGString pSpec Salt)) :
    OracleComp (oSpec +
        D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      ((Option (StmtIn × FSSaltedNARGString pSpec Salt)) ×
        QueryLog (oSpec +
          D2SVerifierMessagePlusUnitOracle (U := U)
            (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) :=
  (simulateQ loggingOracle P).run

/-- Everything `basicFiatShamirGame` does after its prover phase: on prover abort the game
HALTS (halt-on-abort, `getM`), else it runs `KeyLemma.basicFSGameTail`, the verifier half
factored out in `KeyLemma.lean`.  Verbatim the `basicFiatShamirGame` continuation, so
`basicFiatShamirGame_eq_bind` is `rfl`.  The `O` suffix as in `hybridGameTailO`. -/
noncomputable def basicFSGameTailO
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (x : (Option (StmtIn × FSSaltedNARGString pSpec Salt)) ×
      QueryLog (oSpec +
        D2SVerifierMessagePlusUnitOracle (U := U)
          (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) :
    AbortComp (oSpec +
        D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)) :=
  match x with
  | ⟨stmtAndProof?, proveQueryLogRaw⟩ => do
    let stmtAndProof ← stmtAndProof?.getM
    basicFSGameTail V stmtAndProof proveQueryLogRaw

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U] codec
  [DecidableEq StmtIn] [DecidableEq U] [VCVCompatible StmtIn] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]  [VCVCompatible Salt] in
/-- `basicFiatShamirGame` is its logged prover phase bound into `basicFSGameTailO`. -/
lemma basicFiatShamirGame_eq_bind
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : AbortComp (oSpec +
        D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
        (StmtIn × FSSaltedNARGString pSpec Salt)) :
    basicFiatShamirGame (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (U := U) (Salt := Salt) V P
      = (liftM (basicFSProverPhase P) : AbortComp _ _) >>=
          basicFSGameTailO V := rfl

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- **Prover-phase equality, phase form**: `Hyb_4`'s logged prover phase on `d2sAlgo 𝒜` is the
repackaging image of `Hyb_3`'s logged prover phase (identical query log). -/
lemma basicFSProverPhase_d2sAlgo (𝒜 : MaliciousProver oSpec pSpec StmtIn U δ) :
    basicFSProverPhase (Salt := Salt)
        (d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) 𝒜)
      = (fun p => (p.1.map (d2sAlgoRepackage (Salt := Salt)), p.2)) <$>
          hybProverPhase (T_H := T_H) (T_P := T_P)
            (d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
              (δ := δ) (Salt := Salt)) 𝒜 :=
  simulateQ_loggingOracle_d2sAlgo_run (T_H := T_H) (T_P := T_P) 𝒜

/-- Line-4 post-processing of the hybrid game output (the trailing match of
`hybridGameDist` / `hybridGameBody`), factored as a function. -/
noncomputable def hybPostProcess
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) verifierMessageSpec)
    (hybridOutput : Option (StmtIn × Option StmtOut ×
      DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
      TaggedQueryLog (oSpec + verifierMessageSpec))) :
    ProbComp (Option <| BasicFiatShamirGameOutput
      (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
      (pSpec := pSpec) (Salt := Salt)) :=
  match hybridOutput with
  | none => return none
  | some (⟨stmtIn, stmtOut, nargString, projectedTrace⟩ :
      (StmtIn × Option StmtOut × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
        TaggedQueryLog (oSpec + verifierMessageSpec))) => do
      let π : FSSaltedNARGString pSpec Salt :=
        (SaltCodec.encode (Salt := Salt) nargString.1, nargString.2)
      let outputFS? ←
        runHybridTraceMap
          (instSampleable := (SampleableType.ofFintype _))
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (Salt := Salt)
          traceMap projectedTrace
      match outputFS? with
      | none => return some (stmtIn, stmtOut, π, [])
      | some fullTraceFS => return some (stmtIn, stmtOut, π, fullTraceFS)

/-- `Hyb_3`-side verifier continuation at a fixed carrier state: everything the game body
does after the prover phase, as a function of the prover-phase outcome `x` and the
post-prover carrier state `s`. -/
noncomputable def hyb3VerifierCont
    [∀ i, DecidableEq (pSpec.Message i)]
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    {M : Type} [Inhabited M]
    {σ : Type}
    (impl : QueryImpl
      (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT σ ProbComp))
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) verifierMessageSpec)
    (x : HybProverOutcome (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
      (T_H := T_H) (T_P := T_P) (δ := δ) verifierMessageSpec M)
    (s : σ) :
    ProbComp (Option <| BasicFiatShamirGameOutput
      (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
      (pSpec := pSpec) (Salt := Salt)) :=
  (simulateQ impl ((hybridGameTailO (T_H := T_H) (T_P := T_P) gImpl V x).run)).run' s >>=
    hybPostProcess (δ := δ) traceMap

/-- `Hyb_4`-side verifier continuation at a fixed carrier state. -/
noncomputable def hyb4VerifierCont
    {σ : Type}
    (impl : QueryImpl (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StateT σ ProbComp))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (x : (Option (StmtIn × FSSaltedNARGString pSpec Salt)) ×
      QueryLog (oSpec +
        D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec)))
    (s : σ) :
    ProbComp (Option <| BasicFiatShamirGameOutput
      (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
      (pSpec := pSpec) (Salt := Salt)) :=
  (simulateQ impl ((basicFSGameTailO V x).run)).run' s

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] [VCVCompatible StmtIn] in
/-- **Peel the prover phase out of the `Hyb_3` game body** at a fixed carrier `k`. -/
lemma hybridGameBody_peel
    [∀ i, DecidableEq (pSpec.Message i)]
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    {M : Type} [Inhabited M]
    {σ : Type}
    (impl : QueryImpl
      (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT σ ProbComp))
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) verifierMessageSpec)
    (k : σ) :
    hybridGameBody (T_H := T_H) (T_P := T_P) impl gImpl V P traceMap k
      = (simulateQ impl (hybProverPhase (T_H := T_H) (T_P := T_P) gImpl P)).run k >>=
          fun p => hyb3VerifierCont (T_H := T_H) (T_P := T_P)
            impl gImpl V traceMap p.1 p.2 := by
  have hbody : hybridGameBody (T_H := T_H) (T_P := T_P) impl gImpl V P traceMap k
      = (simulateQ impl
          ((hybridGame (δ := δ) (T_H := T_H) (T_P := T_P)
            (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
            (pSpec := pSpec) (U := U) gImpl V P).run)).run' k >>=
        hybPostProcess (δ := δ) traceMap := rfl
  rw [hbody, hybridGame_eq_bind, ProgramLogic.Relational.optionT_run_liftM_bind, simulateQ_bind,
    StateT.run'_eq, StateT.run_bind, map_bind, bind_assoc]
  refine bind_congr fun p => ?_
  rw [hyb3VerifierCont, StateT.run'_eq]

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- **Peel the prover phase out of the `Hyb_4` game body** at a fixed carrier `k`, with the
prover instantiated to `d2sAlgo 𝒜` and rewritten through the prover-phase equality to `Hyb_3`'s
prover phase followed by the repackaging map. -/
lemma basicFSGameBody_peel_d2sAlgo
    {σ : Type}
    (impl : QueryImpl (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StateT σ ProbComp))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (𝒜 : MaliciousProver oSpec pSpec StmtIn U δ)
    (k : σ) :
    basicFSGameBody impl V
        (d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) 𝒜) k
      = (simulateQ impl
          (hybProverPhase (T_H := T_H) (T_P := T_P)
            (d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
              (δ := δ) (Salt := Salt)) 𝒜)).run k >>=
          fun p => hyb4VerifierCont impl V
            ((fun q => (q.1.map (d2sAlgoRepackage (Salt := Salt)), q.2)) p.1) p.2 := by
  have hbody : basicFSGameBody impl V
      (d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) 𝒜) k
    = (simulateQ impl
        ((basicFiatShamirGame (oSpec := oSpec) (StmtIn := StmtIn)
          (StmtOut := StmtOut) (pSpec := pSpec) (U := U) (Salt := Salt) V
          (d2sAlgo (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
            (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) 𝒜)).run)).run' k :=
    rfl
  rw [hbody, basicFiatShamirGame_eq_bind, basicFSProverPhase_d2sAlgo (T_H := T_H) (T_P := T_P),
    ProgramLogic.Relational.optionT_run_liftM_bind, simulateQ_bind, simulateQ_map,
    StateT.run'_eq, StateT.run_bind]
  rw [show ((fun p => (p.1.map (d2sAlgoRepackage (Salt := Salt)), p.2)) <$>
      simulateQ impl (hybProverPhase (T_H := T_H) (T_P := T_P)
        (d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
          (δ := δ) (Salt := Salt)) 𝒜)).run k
    = (fun p => ((p.1.1.map (d2sAlgoRepackage (Salt := Salt)), p.1.2), p.2)) <$>
        (simulateQ impl (hybProverPhase (T_H := T_H) (T_P := T_P)
          (d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
            (δ := δ) (Salt := Salt)) 𝒜)).run k from StateT.run_map _ _ _]
  rw [bind_map_left, map_bind]
  refine bind_congr fun p => ?_
  rw [hyb4VerifierCont, StateT.run'_eq]

end ProverPhasePeel

end DuplexSpongeFS.KeyLemma
