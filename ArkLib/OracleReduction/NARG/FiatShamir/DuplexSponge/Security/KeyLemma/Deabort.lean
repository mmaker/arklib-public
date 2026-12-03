/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Games
public import VCVio.EvalDist.ProbabilityBounds

/-!
# De-aborting basic-FS game variant and the halt-vs-de-abort bridge

[CO25, §5.6, proof of Lemma 5.8] — "if `DSQuery` aborts then execution stops and the
query-answer trace is stopped at that point" — makes the §5.8 games **halt** on prover abort:
`hybridGame` and `basicFiatShamirGame` (`KeyLemma.lean`) both stop before the verifier phase.
That is also
what makes the paper's Hyb₃ asymmetry event `E_𝒱` ("`𝒱^{DSQuery}` aborts but
`𝒫̃^{DSQuery}` does not") well-posed.

The §6 NARG/SR reductions, however, run the `D2SAlgo` argument prover inside [CO25, Def. 3.5/3.6]
experiments (`adaptiveNARGSoundnessExp`, `adaptiveNARGKnowledgeSoundnessExp`)
whose prover argument is a **total** `OracleComp` — an aborting prover is not expressible
there, so those experiments necessarily de-abort (`nargInducedProver` substitutes
`defaultFSSaltedOutput`).

The de-aborting game has its own name and is related to the halting game by event domination:

* `basicFiatShamirGameDeabort` / `basicFiatShamirGameDistDeabort` / `hyb4Deabort` — the
  de-aborting variant, sharing `basicFSGameTail` with the halting game.
* `hyb4_le_hyb4Deabort` — `Pr{Hyb₄}[p] ≤ Pr{Hyb₄-de-abort}[p]` for any event false on
  `none`. An aborted run is not a soundness break, so every upper bound for the de-aborting
  game transfers to the halting one.
* `hyb4_bind_le_hyb4Deabort_bind` — the same comparison after applying a kernel, used for
  the Section 6 knowledge-soundness extractor.

## Stopped traces and the abort analysis

The state-retaining observer `statefulRawRun` records the trace even on abort.
`Hyb0Hyb1.statefulRawRun_abort_implies_E` applies the step-level Lemma 5.18
(`AbortAnalysis.d2sQuery_abort_implies_bad_event`) to prove that an aborted computation's
stopped trace satisfies `E`. This supplies the whole-run abort implication used in the
Section 5.6/5.8 probability argument without changing the public halting games.
The present file handles the separate Section 6 obligation: relating those games to the
total argument-prover interface. The stopped-trace observer does not make the halting and
fallback experiments equal.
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
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]

/-! ## The de-aborting basic-FS game -/

/-- **[CO25, Lemma 5.1]** **de-aborting** variant of `basicFiatShamirGame`: on prover abort it
substitutes `defaultFSSaltedOutput` and still runs `𝒱_std^f`, instead of halting.

Shares `basicFSGameTail` with the halting game verbatim, so the two differ *only* in how the
prover's `Option` output is consumed.  Used exclusively by the §6 NARG/SR bridges, whose
[CO25, Def. 3.5/3.6] experiments take a total prover; the paper-faithful game is
`basicFiatShamirGame`. -/
def basicFiatShamirGameDeabort (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : AbortComp (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StmtIn × FSSaltedNARGString pSpec Salt)) :
    AbortComp (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)) := do
  let ⟨stmtAndProof?, proveQueryLogRaw⟩ ← (simulateQ loggingOracle P).run
  -- De-aborted via `getD defaultFSSaltedOutput` bound to a *single, non-destructured* `let`
  -- (projected inside `basicFSGameTail`) — crucially NOT `let ⟨stmtIn, nargString⟩ := …`,
  -- since the pair-destructure floats `getD`'s `some/none` match out and duplicates the
  -- verifier into both
  -- branches, blocking the `hyb4_eq` log-strip.  The same value is used by the induced SR prover
  -- (`nargInducedProver`); acceptance on it is in `η★`.
  let stmtAndProof := stmtAndProof?.getD (defaultFSSaltedOutput (U := U) (δ := δ))
  basicFSGameTail V stmtAndProof proveQueryLogRaw

/-- **[CO25, Lemma 5.1]** Distribution of the de-aborting basic-FS game. -/
def basicFiatShamirGameDistDeabort
    {σ : Type}
    (init : ProbComp σ)
    (impl : QueryImpl (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StateT σ ProbComp))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : AbortComp (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StmtIn × FSSaltedNARGString pSpec Salt)) :
    ProbComp (Option <| BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)) := do
  (simulateQ impl (basicFiatShamirGameDeabort (V := V) (Salt := Salt) (δ := δ) P)).run' (← init)

/-- **[CO25, §5.8]** `Hyb_4`, de-aborting variant — the game shape the §6 NARG/SR experiments
match. -/
def hyb4Deabort
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (Salt := Salt)) :
    ProbComp (Option <| BasicFiatShamirGameOutput
      (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
      (pSpec := pSpec) (Salt := Salt)) :=
  let verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec
  basicFiatShamirGameDistDeabort
    (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
    (pSpec := pSpec) (Salt := Salt) (δ := δ)
    (init := D_IP_salted.sample (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec))
    (impl := hybVerifierMessageImpl (instSampleable := (SampleableType.ofFintype _))
      (oSpec := oSpec) (U := U) (verifierMessageSpec := verifierMessageSpec) oSpecImpl)
    V (d2sAlgoTransform maliciousProver)

/-! ## Halt-vs-de-abort bridge -/

section Bridge

omit [SpongeSize U] in
/-- Split an `AbortComp` bind, simulated and state-run, into a `ProbComp` bind over the shared
prefix.  The `none` branch (the prefix itself aborted) short-circuits to `pure none`. -/
private lemma simulateQ_run'_optionT_bind
    {ι' : Type} {spec : OracleSpec ι'} {σ' A' Out' : Type}
    (impl : QueryImpl spec (StateT σ' ProbComp)) (s : σ')
    (pre : OracleComp spec (Option A'))
    (g : A' → OracleComp spec (Option Out')) :
    (simulateQ impl (show OracleComp spec (Option Out') from
        ((pre : AbortComp spec A') >>= g : AbortComp spec Out'))).run' s
      = (simulateQ impl pre).run s >>= fun ps =>
          Option.elim ps.1 (pure none) (fun x => (simulateQ impl (g x)).run' ps.2) := by
  change StateT.run' (simulateQ impl
      (OptionT.run ((pre : AbortComp spec A') >>= g))) s = _
  rw [OptionT.run_bind]
  simp only [Option.elimM, simulateQ_bind, simulateQ_option_elim, OptionT.run]
  rw [StateT.run'_eq, StateT.run_bind, map_bind]
  refine bind_congr fun ps => ?_
  cases hps : ps.1 <;> simp

variable {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

omit codec [DecidableEq StmtIn] [DecidableEq U] in
/-- Kernel-composed form of `hyb4_le_hyb4Deabort`, for §6.2: if the kernel maps an aborted run
to an outcome outside the event (as `ksFactKernel` does — it emits a non-accepting 4-tuple,
which `nargKSFailEvent` reads as "no break"), halting again only removes mass. -/
theorem hyb4_bind_le_hyb4Deabort_bind {γ : Type}
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (k : Option (BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)) → ProbComp γ)
    (q : γ → Prop) (hk : Pr{let y ← k none}[q y] = 0) :
    Pr{let y ← hyb4 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
        oSpecImpl V maliciousProver d2sAlgoTransform >>= k}[q y]
      ≤ Pr{let y ← hyb4Deabort (δ := δ) (Salt := Salt) (oSpec := oSpec)
            (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
            oSpecImpl V maliciousProver d2sAlgoTransform >>= k}[q y] := by
  classical
  unfold hyb4 hyb4Deabort basicFiatShamirGameDist basicFiatShamirGameDistDeabort
  dsimp only
  rw [bind_assoc, bind_assoc]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ (fun s => ?_)
  unfold basicFiatShamirGame basicFiatShamirGameDeabort
  rw [simulateQ_run'_optionT_bind, simulateQ_run'_optionT_bind]
  rw [bind_assoc, bind_assoc]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ (fun ps => ?_)
  cases hps : ps.1 with
  | none =>
      refine (le_of_eq ?_).trans zero_le
      rw [← hk]
      congr 3
  | some x =>
      simp only [Option.elim]
      cases hx : x.1 with
      | none =>
          refine (le_of_eq ?_).trans zero_le
          rw [← hk]
          congr 3
      | some a =>
          refine le_of_eq ?_
          congr 3

omit codec [DecidableEq StmtIn] [DecidableEq U] in
/-- Halting on prover abort only *removes* mass: for any event false on `none` (an aborted run
is not a soundness break — cf. `nargSoundFailEvent`, `nargKSFailEvent`), the paper-faithful
halting `Hyb_4` assigns it no more probability than the de-aborting variant.

This is what transfers every §6 upper bound proven against `hyb4Deabort` — whose shape the
[CO25, Def. 3.5/3.6] experiments match, since they take a *total* prover — to `hyb4`. -/
theorem hyb4_le_hyb4Deabort
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (p : Option (BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
      (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)) → Prop)
    (hp : ¬ p none) :
    Pr{let z ← hyb4 (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
        oSpecImpl V maliciousProver d2sAlgoTransform}[p z]
      ≤ Pr{let z ← hyb4Deabort (δ := δ) (Salt := Salt) (oSpec := oSpec)
            (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
            oSpecImpl V maliciousProver d2sAlgoTransform}[p z] := by
  simpa only [bind_pure] using
    hyb4_bind_le_hyb4Deabort_bind oSpecImpl V maliciousProver d2sAlgoTransform
      pure p (by simp [prEvent_pure_prop, hp])

end Bridge

end DuplexSpongeFS.KeyLemma

end
