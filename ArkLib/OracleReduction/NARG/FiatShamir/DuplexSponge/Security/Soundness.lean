/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Security.PrivateCoins
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.PrivateCoins
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.KnowledgeSoundness
public import ArkLib.OracleReduction.Security.Implications
import all Init.Control.State

/-!
# Soundness and knowledge soundness of duplex-sponge Fiat–Shamir

Probability bounds supporting the ordinary parameterized security theorems.
Supporting execution laws and hybrid arguments live in `Security/Proofs/`.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS

section SoundnessAndKnowledgeSoundness

open ProverTransform TraceTransform DSTraceStorage KeyLemma CanonicalFS

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

noncomputable section

-- Sampling structures carry computational data, so the `VCVCompatible` bridges are installed
-- only in this section rather than exported as global instances.
local instance : SampleableType U := (SampleableType.ofFintype _)
local instance (i : pSpec.ChallengeIdx) : SampleableType (pSpec.Challenge i) :=
  (SampleableType.ofFintype _)

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- The D2S prover inherits the counted DSFS query budget as a verifier-message query bound. -/
private theorem d2sAlgo_verifierMessageQueryBound
    (P : MaliciousProver oSpec pSpec StmtIn U δ) (t : ℕ)
    (hP : P.IsQueryBoundP (isDSFSPublicQuery (oSpec := oSpec)) t) :
    IsD2SAlgoVerifierMessageQueryBound
      (ProverTransform.d2sAlgo (T_H := T_H) (T_P := T_P) (Salt := Salt) P) t := by
  classical
  let : DecidablePred (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :=
    Classical.decPred _
  have hPerm : P.IsQueryBoundP
      (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t :=
    OracleComp.IsQueryBoundP.of_imp (fun q hq => by
      rcases q with q | q <;> simp_all [isProverPermQuery, isDSFSPublicQuery]) hP
  unfold IsD2SAlgoVerifierMessageQueryBound
  convert KeyLemma.isQueryBoundP_verifierMessage_d2sAlgo
    (T_H := T_H) (T_P := T_P) (Salt := Salt) P t hPerm using 1
  funext q
  rcases q with _ | _ | _ <;> rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeSize U]
    [∀ i, VCVCompatible (pSpec.Message i)] [VCVCompatible Salt] [DecidableEq StmtIn] in
/-- Adding canonical private coins to the ambient implementation commutes with the SR lift. -/
private theorem srImplLift_add_id' (oSpecImpl : QueryImpl oSpec ProbComp) :
    srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec)
      (QueryImpl.id' unifSpec + oSpecImpl) =
    (QueryImpl.id' unifSpec).addLift
      (srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) oSpecImpl) := by
  ext q : 1
  cases q <;> rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
    [∀ i, VCVCompatible (pSpec.Message i)] codec [DecidableEq StmtIn] [DecidableEq U]
    [SpongeUnit U] in
/-- The public DSFS budget of a prover with private coins is the DSFS budget of its
coin-swapped form. -/
private theorem moveCoins_isQueryBoundP_isDSFSPublicQuery (t : ℕ)
    (P : OracleComp (unifSpec + (oSpec + duplexSpongeOracle StmtIn U))
      (StmtIn × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ))
    (hP : P.IsQueryBoundP (publicQuerySelector (isDSFSPublicQuery (oSpec := oSpec))) t) :
    P.moveCoins.IsQueryBoundP (isDSFSPublicQuery (oSpec := unifSpec + oSpec)) t := by
  change (simulateQ QueryImpl.moveCoins P).IsQueryBoundP _ _
  apply hP.simulateQ_of_step <;> intro q hq <;>
    rcases q with q | (q | q) <;>
    simp_all [QueryImpl.moveCoins, publicQuerySelector, isDSFSPublicQuery]

section SaltedSoundness

/-- Acceptance read-out, discarding the NARG string and translated query log. -/
private def soundnessOutcome (z : Option (BasicFiatShamirGameOutput (oSpec := oSpec)
    (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) :
    Option (StmtIn × StmtOut) := z.bind fun a => a.2.1.map (a.1, ·)

local instance : MeasurableSpace (Option (StmtIn × StmtOut)) := ⊤

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- Trace translation preserves the soundness experiment distribution. -/
private theorem evalDist_soundness_eq_hyb0
    (V : Verifier oSpec StmtIn StmtOut pSpec) (oSpecImpl : QueryImpl oSpec ProbComp)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    𝒟[adaptiveNARGSoundnessExp hyb0Init (hyb0Impl oSpecImpl)
      (Verifier.duplexSpongeFiatShamir δ V).toNARG (liftCompRight P)] =
    𝒟[soundnessOutcome <$> hyb0 (Salt := Salt) oSpecImpl V P
      (d2sTraceSalted (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
        (Salt := Salt) (δ := δ) (T_H := T_H) (T_P := T_P))] := by
  classical
  have htrace : 𝒟[soundnessOutcome <$> hyb0 (Salt := Salt) oSpecImpl V P
      (d2sTraceSalted (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
        (Salt := Salt) (δ := δ) (T_H := T_H) (T_P := T_P))] =
      𝒟[(fun z => z.bind fun a => a.2.1.map (a.1, ·)) <$>
        dsfsGameDist hyb0Init (hyb0Impl oSpecImpl) V P] := by
    unfold hyb0 mappedDSFSGameDist
    simp only [map_eq_bind_pure_comp, bind_assoc]
    refine evalDist_bind_congr (m := ProbComp) (β := Option (StmtIn × StmtOut)) _ _ _ fun z => ?_
    cases z with
    | none => rfl
    | some a =>
      trans 𝒟[runHybridTraceMap
        (d2sTraceSalted (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn)
        (Salt := Salt) (δ := δ) (T_H := T_H) (T_P := T_P)) a.2.2.2 >>=
          fun _ => pure (a.2.1.map (a.1, ·))]
      · simp only [bind_assoc]
        refine evalDist_bind_congr (m := ProbComp)
          (β := Option (StmtIn × StmtOut)) _ _ _ fun tr => ?_
        cases tr <;> rfl
      · exact evalDist_bind_const _ _
  rw [htrace]
  rw [adaptiveNARGSoundnessExp_liftComp]
  unfold dsfsGameDist
  simp only [Verifier.toNARG, dsfsSaltedVerifier_verify, dsfsNARGVerify]
  simp only [map_bind, ← StateT.run'_map', ← simulateQ_map]
  congr 1
  apply bind_congr
  intro state
  congr 2
  rw [dsfsGame_run_eq_deabortTag]
  simp only [map_bind, map_pure, Option.bind_some]
  conv_rhs =>
    enter [2, a]
    rw [loggingOracle.run_simulateQ_bind_fst
      (oa := runForwardVerifierWide δ V a.1.1 a.1.2)
      (ob := fun b => pure (b.map (a.1.1, ·)))]
  rw [loggingOracle.run_simulateQ_bind_fst (oa := P)
    (ob := fun a => runForwardVerifierWide δ V a.1 a.2 >>= fun b => pure (b.map (a.1, ·)))]
  change (do
    let a ← liftM P
    let b ← OptionT.mk (runForwardVerifierWide δ V a.1 a.2)
    pure (a.1, b) : OptionT (OracleComp (oSpec + duplexSpongeOracle StmtIn U))
      (StmtIn × StmtOut)).run = _
  simp only [OptionT.liftM_def, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind,
    OptionT.run_bind, OptionT.run_pure, OptionT.run_mk]
  apply bind_congr
  intro a
  apply bind_congr
  intro b
  cases b <;> rfl

omit codec [DecidableEq StmtIn] [DecidableEq U] in
/-- The de-aborted final hybrid has the basic-FS soundness read-out. -/
private theorem hyb4Deabort_soundness_eq_basicFS
    (V : Verifier oSpec StmtIn StmtOut pSpec) (oSpecImpl : QueryImpl oSpec ProbComp)
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (D : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    soundnessOutcome <$> hyb4Deabort (δ := δ) (Salt := Salt) oSpecImpl V P D =
    adaptiveNARGSoundnessExp
      (srInitDIP (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec))
      ((srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) oSpecImpl).addLift
        srChallengeQueryImpl')
      (Verifier.compileFiatShamir (Salt := Salt) V).toNARG
      (normalizePrivateCoins (d2sPrivateImpl (U := U)) (nargInducedProver P D)) := by
  classical
  rw [adaptiveNARGSoundnessExp_normalizePrivateCoins]
  unfold hyb4Deabort basicFiatShamirGameDistDeabort
  dsimp only
  rw [hybVerifierMessageImpl_eq_srAddLift]
  simp only [map_bind, ← StateT.run'_map', ← simulateQ_map]
  unfold srInitDIP
  apply bind_congr
  intro state
  change StateT.run' (simulateQ (srHyb4Impl (U := U) oSpecImpl)
    (soundnessOutcome <$> (basicFiatShamirGameDeabort (δ := δ) (U := U) V (D P)).run)) state = _
  rw [basicFiatShamirGame_run_eq_hyb4KSProverVerifierExp (δ := δ) (U := U) V P D]
  simp only [Functor.map_map]
  rw [simulateQ_map, StateT.run'_map']
  rw [← simulateQ_basicFSKSProverVerifierExp_eq_hyb4KSProverVerifierExp V oSpecImpl P D]
  rw [← StateT.run'_map', ← simulateQ_map]
  congr 2
  unfold basicFSKSProverVerifierExp liftCompRight
  simp only [map_bind, map_pure, soundnessOutcome, Option.bind_some]
  simp only [Verifier.toNARG, Verifier.compileFiatShamir, Fin.cons_zero]
  conv_lhs =>
    enter [2, 2, a]
    rw [bind_pure_comp, ← liftComp_bind_pure]
    rw [loggingOracle.run_simulateQ_bind_fst
      (oa := (fsSaltedVerify V a.1.1 a.1.2).run)
      (ob := fun b => pure (b.map (a.1.1, ·)))]
    simp only [liftComp_bind, liftComp_pure]
  rw [loggingOracle.run_simulateQ_bind_fst (oa := nargInducedProver P D)
    (ob := fun a => liftComp (spec := oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)
      (h := ⟨fun q => ⟨.inr q.input, q.cont⟩⟩) (fsSaltedVerify V a.1 a.2).run
      (((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)) >>=
        fun b => pure (b.map (a.1, ·)))]
  simp only [simulateQ_bind, simulateQ_pure, QueryImpl.addLift_def, QueryImpl.liftTarget_self,
    QueryImpl.simulateQ_add_liftComp_right]

/-- **[CO25, Theorem 6.1]** — Soundness of the duplex-sponge Fiat–Shamir scheme.

Ambient oracle queries use a stateless handler.
If the salted interactive verifier has state-restoration soundness error `ε_sr` against provers
making at most `t` verifier message-query moves, then the DSFS verifier has adaptive NARG soundness
error `ε_sr + ηStarTotal U t (L_totalRateBlocks δ pSpec) decoderBias.bound` against provers
with `IsQueryBoundP isDSFSPublicQuery t`. This combined budget counts hash, permutation,
and inverse-permutation queries; ambient protocol queries are excluded.

The Section-6 error uses `t + L_totalRateBlocks δ pSpec + 1` to include the salted verifier's
deterministic collision-analysis trace. Lemma 5.1 supplies the hybrid estimate under `hRounds`;
the first-bad engine retains the combined prover budget `t` throughout the hybrid hops. -/
private theorem soundness_of_core
    (decoderBias : Codec.DecoderBias codec)
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (langIn : Set StmtIn) (langOut : Set StmtOut)
    (t : ℕ)
    (ε_sr : ENNReal)
    (hRounds : NondegenerateRounds pSpec)
    (h_IP_SR_sound : Verifier.StateRestoration.soundnessQueryBounded (Salt := Salt)
      (queryBoundSelector := (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt)))
      (init := srInitDIP (StmtIn := StmtIn) (Salt := Salt)) (impl := srImplLift oSpecImpl)
      (langIn := langIn) (langOut := langOut)
      (verifier := V)
      (t := t) (error := ε_sr)) :
    ∀ P : MaliciousProver oSpec pSpec StmtIn U δ,
      P.IsQueryBoundP (isDSFSPublicQuery (oSpec := oSpec)) t →
      Pr{let out ← adaptiveNARGSoundnessExp (DuplexSpongeOracleFamily.sample StmtIn U)
            (DuplexSpongeOracleFamily.withOracle oSpecImpl)
            (V.duplexSpongeFiatShamir δ).toNARG (liftCompRight P)}[
              nargSoundFailEvent langIn langOut out] ≤
        ε_sr + ENNReal.ofReal
          (ηStarTotal U t (L_totalRateBlocks (U := U) δ pSpec) decoderBias.bound) := by
  classical
  rw [← hyb0Init, ← hyb0Impl]
  intro P hP
  let D := ProverTransform.d2sAlgo (T_H := T_H) (T_P := T_P) (Salt := Salt)
    (δ := δ) (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
  have hBound := isSaltedFSVerifierMessageBound_nargInducedProver P D
    (d2sAlgo_verifierMessageQueryBound (T_H := T_H) (T_P := T_P) (Salt := Salt) P t hP)
  have hBasic := canonicalFiatShamir_soundness_withSampler
    ((Unit →ₒ U) + unifSpec) d2sPrivateImpl V langIn langOut
    (srInitDIP (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec))
    (srImplLift oSpecImpl) (publicQuerySelector (Verifier.StateRestoration.isSrChallengeMove
      (Salt := Salt)))
    (publicQuerySelector (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt)))
    (fun _ h => h) t ε_sr
    (fun Q hQ => h_IP_SR_sound _ (hQ.normalizePrivateCoins _ _))
    (nargInducedProver P D) hBound
  let H0 := hyb0 (Salt := Salt) oSpecImpl V P
    (d2sTraceSalted (δ := δ) (T_H := T_H) (T_P := T_P))
  let H4 := hyb4 oSpecImpl V P D
  let k := fun z => (pure (soundnessOutcome
    (oSpec := oSpec) (pSpec := pSpec) (Salt := Salt) z) : ProbComp (Option (StmtIn × StmtOut)))
  have hEnd : Pr{let z ← H4 >>= k}[nargSoundFailEvent langIn langOut z] ≤ ε_sr := by
    apply (hyb4_bind_le_hyb4Deabort_bind oSpecImpl V P D k
      (nargSoundFailEvent langIn langOut) (by simp [k, soundnessOutcome, nargSoundFailEvent])).trans
    simpa only [k, bind_pure_comp, hyb4Deabort_soundness_eq_basicFS] using hBasic
  have hTV := KeyLemma.discreteTVDist_dsfs_canonicalFS_le_of_total_query_budget
    (Salt := Salt) (T_H := T_H) (T_P := T_P) decoderBias oSpecImpl V t hRounds P
    (isQueryBoundP_dsQuery_of_total P t hP)
  apply prEvent_le_of_discreteTVDist_le _ (H4 >>= k) _ _ hEnd
  rw [discreteTVDist.congr_evalDistEq
    (evalDistEq_iff_evalDist_eq.mpr
      (evalDist_soundness_eq_hyb0 (T_H := T_H) (T_P := T_P) (Salt := Salt) V oSpecImpl P)) .rfl]
  simpa only [k, bind_pure_comp, hybridVerifierBlocks] using
    ((discreteTVDist.map_le H0 H4 soundnessOutcome).trans hTV).trans
      (etaStar_le_etaStarTotal U 0 t 0 (L_totalRateBlocks (U := U) δ pSpec) t
        decoderBias.bound (by omega))

/-- **[CO25, Theorem 6.1]** DSFS soundness against provers with private uniform sampling.
Only hash and permutation queries count toward `t`; private samples and ambient protocol
queries are uncounted. The SR premise uses the same private-sampling convention. -/
theorem duplex_sponge_fiat_shamir_soundness
    (decoderBias : Codec.DecoderBias codec)
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (V : Verifier oSpec StmtIn StmtOut pSpec) (oSpecImpl : QueryImpl oSpec ProbComp)
    (langIn : Set StmtIn) (langOut : Set StmtOut) (t : ℕ) (ε_sr : ENNReal)
    (hRounds : NondegenerateRounds pSpec)
    (hSR : Verifier.StateRestoration.soundnessQueryBounded (Salt := Salt)
      (queryBoundSelector := (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt)))
      (init := srInitDIP (StmtIn := StmtIn) (Salt := Salt)) (impl := srImplLift oSpecImpl)
      (langIn := langIn) (langOut := langOut)
      (verifier := V)
      (t := t) (error := ε_sr)) :
    ∀ P : OracleComp (unifSpec + (oSpec + duplexSpongeOracle StmtIn U))
        (StmtIn × DSFSTypedNARGString pSpec U δ),
      P.IsQueryBoundP (publicQuerySelector (isDSFSPublicQuery (oSpec := oSpec))) t →
      Pr{let out ← (adaptiveNARGSoundnessExp (DuplexSpongeOracleFamily.sample StmtIn U)
        (DuplexSpongeOracleFamily.withOracle oSpecImpl)
        (V.duplexSpongeFiatShamir δ).toNARG P)}[nargSoundFailEvent langIn langOut out] ≤
      ε_sr + ENNReal.ofReal
        (ηStarTotal U t (L_totalRateBlocks (U := U) δ pSpec) decoderBias.bound) := by
  intro P hP
  have hSR' := Verifier.StateRestoration.soundnessQueryBounded_addPrivateCoins (Salt := Salt)
    (srInitDIP (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec))
    (srImplLift oSpecImpl) langIn langOut
    V t ε_sr hSR
  rw [← srImplLift_add_id' oSpecImpl] at hSR'
  have hBound := moveCoins_isQueryBoundP_isDSFSPublicQuery t P hP
  rw [← PrivateCoins.soundnessExp_moveCoins V oSpecImpl P]
  exact soundness_of_core (T_H := T_H) (T_P := T_P) decoderBias
    (V.liftOracles (targetSpec := unifSpec + oSpec)) (QueryImpl.id' unifSpec + oSpecImpl)
    langIn langOut t ε_sr hRounds hSR' P.moveCoins hBound

end SaltedSoundness

section SaltedKnowledgeSoundness

/-- **[CO25, Theorem 6.2]** — Knowledge soundness of the duplex-sponge Fiat–Shamir scheme,
adapted to the NARG extractor interface.

Ambient oracle queries use a stateless handler.
One SR extractor yields one DSFS extractor that works simultaneously for every natural-number
budget `t`. The SR premise bounds verifier message-query moves by `t`; the adaptive NARG conclusion
uses `IsQueryBoundP isDSFSPublicQuery t`, counting hash, permutation, and
inverse-permutation queries and excluding ambient protocol queries. Its error is
`ε_sr t + ηStarTotal U t (L_totalRateBlocks δ pSpec) decoderBias.bound`.
Lemma 5.1 supplies the hybrid estimate under `hRounds`, retaining the combined prover budget `t`
throughout the hybrid hops. The Section-6 error includes the salted verifier's deterministic
collision-analysis trace via `t + L_totalRateBlocks δ pSpec + 1`.

The extractor is randomized and trace-assisted: it runs `D2STrace` on the prover and verifier logs
(sampling via LookAhead) and delegates to the SR extractor, which may query the base oracle.
It has no prover handle and does not rewind. Randomness and verifier-trace access remain explicit;
this is an adaptation of Definition 3.6's deterministic, prover-trace-only extractor interface.
No extraction-time bound is formalized. -/
private theorem knowledgeSoundness_of_core
    (decoderBias : Codec.DecoderBias codec)
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (V : Verifier oSpec StmtIn StmtOut pSpec) (oSpecImpl : QueryImpl oSpec ProbComp)
    (relIn : Set (StmtIn × WitIn)) (langOut : Set StmtOut)
    (ε_sr : ℕ → ENNReal)
    (hRounds : NondegenerateRounds pSpec)
    (E : Extractor.StateRestoration oSpec StmtIn WitIn Unit pSpec (Salt := Salt))
    (hE : ∀ t, Verifier.StateRestoration.knowledgeSoundnessQueryBoundedWithExtractor (Salt := Salt)
      (queryBoundSelector := (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt)))
      (init := srInitDIP (StmtIn := StmtIn) (Salt := Salt)) (impl := srImplLift oSpecImpl)
      (relIn := relIn) (relOut := {yu : StmtOut × Unit | yu.1 ∈ langOut})
      (verifier := V)
      (extractor := E) (t := t) (error := ε_sr t)) :
      ∀ t, ∀ P : MaliciousProver oSpec pSpec StmtIn U δ,
        P.IsQueryBoundP (isDSFSPublicQuery (oSpec := oSpec)) t →
        Pr{let out ← adaptiveNARGKnowledgeSoundnessExp (DuplexSpongeOracleFamily.sample StmtIn U)
              (DuplexSpongeOracleFamily.withOracle oSpecImpl)
              (V.duplexSpongeFiatShamir δ).toNARG
              (liftNARGExtractor
                (PrivateCoins.dsfsSRExtractor (T_H := T_H) (T_P := T_P) oSpecImpl E))
              (liftCompRight P)}[
                nargKSFailEvent relIn langOut out] ≤
          ε_sr t + ENNReal.ofReal
            (ηStarTotal U t (L_totalRateBlocks (U := U) δ pSpec) decoderBias.bound) := by
  classical
  rw [← hyb0Init, ← hyb0Impl]
  intro t
  have hExact := dsfsNonRewindingKS_of_basicFS_fixedExtractor decoderBias
    (oSpecImpl + d2sPrivateImpl (U := U))
    (fun c => by
      rw [show liftComp c (oSpec + ((Unit →ₒ U) + unifSpec)) =
        liftComp (liftComp c ((Unit →ₒ U) + unifSpec)) _ from by
          simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
          rfl]
      rw [QueryImpl.simulateQ_add_liftComp_right]
      exact QueryImpl.simulateQ_add_liftComp_left _ _ c)
    (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
    V oSpecImpl relIn langOut (dsfsSRBaseExtractor E) t hRounds (ε_sr t)
    (by
      intro P hP
      erw [dsfsSRBaseExtractor_exp_eq_adaptiveNARGKnowledgeSoundnessExp E V oSpecImpl P]
      exact basicFS_nonRewindingKS_withCompiledBound_fixedExtractor
        (d2sAlgoTransform := ProverTransform.d2sAlgo
          (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
        V oSpecImpl relIn langOut E t
        (fun P hP => d2sAlgo_verifierMessageQueryBound (T_H := T_H) (T_P := T_P)
          (Salt := Salt) P t hP) (ε_sr t)
        (fun Q hQ => hE t _ (hQ.normalizePrivateCoins _ _)) P hP)
  intro P hP
  exact (hExact P hP).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (etaStar_le_etaStarTotal U 0 t 0 (L_totalRateBlocks (U := U) δ pSpec)
      t decoderBias.bound (by omega))))

/-- **[CO25, Theorem 6.2, Construction 6.3]** DSFS knowledge soundness with the *named*
extractor. If `E` is a state-restoration extractor for `V` with salt space `Salt`, then
`PrivateCoins.dsfsSRExtractor oSpecImpl E` — translate the DSFS trace with `D2STrace`, then run
`E` — is a non-rewinding DSFS extractor with the stated error, for every public-query budget `t`.

Private draws are absent from the extractor's supplied logs; its sampler does not grant
access to the sampled sponge oracles. The theorem gives the probability bound at the supplied
public-query budget `t`. -/
theorem duplex_sponge_fiat_shamir_knowledge_soundness_withExtractor
    (decoderBias : Codec.DecoderBias codec)
    {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (V : Verifier oSpec StmtIn StmtOut pSpec) (oSpecImpl : QueryImpl oSpec ProbComp)
    (relIn : Set (StmtIn × WitIn)) (langOut : Set StmtOut)
    (ε_sr : ℕ → ENNReal) (hRounds : NondegenerateRounds pSpec)
    (E : Extractor.StateRestoration oSpec StmtIn WitIn Unit pSpec (Salt := Salt))
    (hE : ∀ t, Verifier.StateRestoration.knowledgeSoundnessQueryBoundedWithExtractor (Salt := Salt)
      (queryBoundSelector := (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt)))
      (init := srInitDIP (StmtIn := StmtIn) (Salt := Salt)) (impl := srImplLift oSpecImpl)
      (relIn := relIn) (relOut := {yu : StmtOut × Unit | yu.1 ∈ langOut})
      (verifier := V)
      (extractor := E) (t := t) (error := ε_sr t))
    (t : ℕ) :
    ∀ P : OracleComp (unifSpec + (oSpec + duplexSpongeOracle StmtIn U))
        (StmtIn × DSFSTypedNARGString pSpec U δ),
      P.IsQueryBoundP (publicQuerySelector (isDSFSPublicQuery (oSpec := oSpec))) t →
      Pr{let out ← (adaptiveNARGKnowledgeSoundnessExp (DuplexSpongeOracleFamily.sample StmtIn U)
        (DuplexSpongeOracleFamily.withOracle oSpecImpl)
        (V.duplexSpongeFiatShamir δ).toNARG
        (liftNARGExtractor
          (PrivateCoins.dsfsSRExtractor (T_H := T_H) (T_P := T_P) oSpecImpl E))
        P)}[nargKSFailEvent relIn langOut out] ≤
      ε_sr t + ENNReal.ofReal
        (ηStarTotal U t (L_totalRateBlocks (U := U) δ pSpec) decoderBias.bound) := by
  intro P hP
  have hE' (budget : ℕ) :=
    Verifier.StateRestoration.knowledgeSoundnessQueryBoundedWithExtractor_addPrivateCoins
      (Salt := Salt)
      (srInitDIP (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec))
      (srImplLift oSpecImpl) E
      relIn {yu : StmtOut × Unit | yu.1 ∈ langOut}
      V budget (ε_sr budget) (hE budget)
  simp only [← srImplLift_add_id' oSpecImpl] at hE'
  have hBound := moveCoins_isQueryBoundP_isDSFSPublicQuery t P hP
  rw [← PrivateCoins.knowledgeSoundnessExp_moveCoins V oSpecImpl E P]
  exact knowledgeSoundness_of_core (T_H := T_H) (T_P := T_P) decoderBias
    (V.liftOracles (targetSpec := unifSpec + oSpec)) (QueryImpl.id' unifSpec + oSpecImpl)
    relIn langOut ε_sr hRounds (Verifier.StateRestoration.addPrivateCoinsExtractor (Salt := Salt) E)
    hE' t P.moveCoins hBound

end SaltedKnowledgeSoundness

end

end SoundnessAndKnowledgeSoundness

end DuplexSpongeFS
