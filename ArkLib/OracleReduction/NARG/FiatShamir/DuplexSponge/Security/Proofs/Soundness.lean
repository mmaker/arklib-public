/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma
public import ArkLib.OracleReduction.InteractiveProof.StateRestorationSoundness
public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical
public import ToMathlib.Control.OptionT
public import VCVio.EvalDist.DiscreteTVDist
public import VCVio.OracleComp.QueryTracking.QueryLog

/-!
# Soundness of Duplex Sponge Fiat–Shamir ([CO25, §6])

This file supplies the shared oracle, query-budget, and extractor infrastructure for
Construction 6.3 and Theorem 6.2 adapted to the NARG extractor interface. The derivation is
completed in
`KnowledgeSoundness.lean`: extractors receive both logs and may use randomness and oracle queries,
unlike the deterministic, prover-trace-only interface of Definition 3.6.

## Supported public results

The canonical ordinary-IP theorem statements are in `Security/Ordinary.lean`, indexed by
security parameter, instance-size bound and query budget.
This module contains their supporting arguments.

- **[CO25, Theorem 6.1]** (`publicCoin_soundness`): if the interactive proof IP
  has state-restoration soundness, then the DSFS scheme has adaptive NARG soundness against
  provers with a combined public-query budget `t`, with the repaired Section-6 error
  `ε_sr + ηStarTotal`. The collision budget is `t + L_totalRateBlocks δ pSpec + 1` and includes
  the salt blocks.

- **Construction 6.3 adaptation** (`dsfsNonRewindingExtractor`): randomized, non-rewinding
  extractor that converts both sponge logs via `D2STrace` and invokes the basic-FS extractor.
  Its concrete single-salt instance then reconstructs the IP transcript and invokes the SR
  extractor using the separated logs.

- **[CO25, Theorem 6.2]** (`publicCoin_knowledge_soundness`) uses the fixed-extractor
  reduction developed in `Proofs/KnowledgeSoundness.lean` and `Security/Soundness.lean`.

Soundness applies basic-FS soundness directly to the acceptance outcome of the main-lemma
hybrids. Its canonical theorem is in `Security/Ordinary.lean`; the DSFS reduction needs no
extractor. Basic-FS soundness directly transfers the false-acceptance event to the SR game.

## Proof strategy

```
DSFS KS game  ≈  Hyb_0   (oracle identification using hyb0Init/hyb0Impl)
Hyb_0 ≈ Hyb_4 + η★        (main lemma, Lemma 5.1)
Hyb_4 = IP SR game        (fsVerifierMessageOracle = srVerifierMessageOracle, alias)
IP SR game ≤ κ             (IP SR-soundness/KS hypothesis)
```

The headline theorems apply the proved Lemma 5.1 directly under `NondegenerateRounds`.
The public theorems retain one combined prover budget through the hybrid estimates; the
Section 5 interface supplies the transformed prover's verifier message-query bound.

## Type-level compatibility

- `Verifier.duplexSpongeFiatShamir δ V` is a `NonInteractiveVerifier` (0
  verifier message rounds), so its `srVerifierMessageOracle` is empty and SR prover = plain
  `OracleComp` against `duplexSpongeOracle` = `MaliciousProver`.

- The reduction samples its public oracles with `DuplexSpongeOracleFamily.sample StmtIn U` and uses
  `DuplexSpongeOracleFamily.withOracle oSpecImpl` to answer queries. The hybrid proofs call
  this execution
  `hyb0Init`/`hyb0Impl`. The ordinary-IP theorems specialize the ambient interface to the
  empty oracle.

- `fsVerifierMessageOracle = srVerifierMessageOracle` (alias), so `hyb4`'s oracle is the
  SR verifier-message oracle keyed by the original statement and separate salt context.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.KeyLemma CanonicalFS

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

section

-- Sampling structures carry computational data, so the `VCVCompatible` bridges are installed
-- only in this section rather than exported as global instances.
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)
noncomputable local instance (i : pSpec.ChallengeIdx) : SampleableType (pSpec.Challenge i) :=
  (SampleableType.ofFintype _)

/-- Count all DSFS public-function queries together, excluding the ambient interface. -/
def isDSFSPublicQuery : (oSpec + duplexSpongeOracle StmtIn U).Domain → Prop
  | .inl _ => False
  | .inr _ => True

/-- The combined DSFS query selector is decidable. -/
instance instDecidablePredDSFSPublicQuery :
    DecidablePred (isDSFSPublicQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) := fun q =>
  match q with
  | .inl _ => isFalse id
  | .inr _ => isTrue True.intro

omit [DecidableEq StmtIn] [DecidableEq U] [VCVCompatible StmtIn]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] codec in
/-- The public combined selector is the counted predicate used by the first-bad engine. -/
theorem isQueryBoundP_dsQuery_of_total
    (P : MaliciousProver oSpec pSpec StmtIn U δ) (t : ℕ)
    (h : P.IsQueryBoundP (isDSFSPublicQuery (oSpec := oSpec)) t) :
    P.IsQueryBoundP
      (Hyb0Hyb1.isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) t := by
  exact OracleComp.IsQueryBoundP.of_imp (fun q hq => by
    cases q <;> exact hq) h

/-!
## Construction 6.3: randomized, non-rewinding DSFS extractor

The SR game carries salt separately from the original IP statement.
-/

/-- **[CO25, Construction 6.3]** Adaptation: randomized, non-rewinding, two-log extractor, built
from the **basic-FS NARG-KS extractor `E_std`** (delivered by Theorem 3.19,
`canonicalFiatShamir_knowledgeSoundness_withSampler`). `D2STrace` samples via LookAhead, and
  both query
logs are read. The extractor has no prover handle and cannot rewind it. This proof-level
construction calls the ideal, non-executable `D2STrace` translation, whose finite-fiber codec
inversion and LookAhead sampling use classical choices. -/
noncomputable def dsfsNonRewindingExtractor
    {κE : Type} {extractorSpec : OracleSpec κE}
    [MonadLiftT (OracleQuery (Unit →ₒ U)) (OracleQuery extractorSpec)]
    [∀ i, DecidableEq (pSpec.Challenge i)]
    [∀ i, DecidableEq (pSpec.Message i)]
    (E_std : StmtIn → FSSaltedNARGString pSpec Salt →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
      QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) →
      OptionT (OracleComp extractorSpec) WitIn) :
    -- The helper interface supports trace-conversion sampling and base-oracle queries.
    StmtIn →
      FullTranscript ⟨!v[.P_to_V], !v[DSFSTypedNARGString (pSpec := pSpec) (U := U) δ]⟩ →
      QueryLog (oSpec + duplexSpongeOracle StmtIn U) →
      QueryLog (oSpec + duplexSpongeOracle StmtIn U) →
        OptionT (OracleComp extractorSpec) WitIn :=
  fun stmtIn transcript proveQueryLog verifyQueryLog =>
    let taggedP := proveQueryLog.map fun e => (SourceTag.prover, e)
    let taggedV := verifyQueryLog.map fun e => (SourceTag.verifier, e)
    let queryLog : TaggedQueryLog _ := taggedP ++ taggedV
    -- Regroup the single P→V message, the DSFS NARG string `(τ, messages)`,
    -- as a basic-FS NARG string.
    let saltedNARGString : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ := transcript 0
    let fsNARGString : FSSaltedNARGString pSpec Salt :=
      (SaltCodec.encode saltedNARGString.1, saltedNARGString.2)
    do
      -- step 1: `tr_std := D2STrace(tr ‖ tr_𝒱)` (real `d2sTraceSalted`; samples 𝒰(Σ)).  On a
      -- bad-trace abort (paper `tr = ⊥`), fall back to the empty trace and still run `E_std`,
      -- matching `mappedDSFSGameDist`/`Hyb₀`'s `none → []` branch (the bad event is bounded in η★,
      -- not a special extractor path) — so the §6.2 game-match `hL1` is an exact equality.
      let tr_std_raw? ← OptionT.lift
        (liftComp (d2sTraceSalted (T_H := T_H) (T_P := T_P) (Salt := Salt) (δ := δ)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          queryLog).run extractorSpec)
      let tr_std_raw := tr_std_raw?.getD []
      -- Split the prover and verifier logs. Both already use the ambient and SR oracles.
      -- `E_std` reads only this *oracle* transcript ([CO25, Definition 3.14]); the prover's
      -- `𝒰(Σ)`/`unifSpec` sampling coins are never part of what the extractor sees, matching the
      -- coin-stripped (`tr.fst`) supplied by the coin-bearing KS experiment.
      let tr_stdP := TaggedQueryLog.proverLog tr_std_raw
      let tr_stdV : QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) :=
        TaggedQueryLog.verifierLog tr_std_raw
      -- steps 3-4: run `E_std` on the reconstructed logs in the same helper interface.
      E_std stmtIn fsNARGString tr_stdP tr_stdV

/-- **The DSFS scheme as an argument verifier** — the verify map `𝒱^{h,p}(𝕩, ·)` of the
duplex-sponge FS NARG, packaged in [CO25, Definitions 3.5/3.6] shape
(`StmtIn → NargString → OptionT (OracleComp …) StmtOut`). This
is exactly the verify portion of `dsfsGame` (the §5.8 forward verifier `runForwardVerifierWide`, as
an `OptionT`); using it as the `verify` argument of `adaptiveNARGSoundness` /
`adaptiveNARGKnowledgeSoundness` makes those Def-3.5/3.6 notions *be about the DSFS
  NARG* (prover =
`MaliciousProver`, oracle spec `oSpec + duplexSpongeOracle StmtIn U`).  The DSFS scheme's
NARG experiment then equals `dsfsGameDist`/`dsfsKSGameDist` up to the marginalized prover/verify
query logs — see `probEvent_nargKSFail_adaptiveNARGKnowledgeSoundnessExp_eq_dsfsKSGameDist` for KS.
Soundness instead projects the main-lemma hybrids directly to the statement and verifier result. -/
def dsfsNARGVerify (V : Verifier oSpec StmtIn StmtOut pSpec) :
    StmtIn → DSFSTypedNARGString (pSpec := pSpec) (U := U) δ →
      OptionT (OracleComp (oSpec + duplexSpongeOracle StmtIn U)) StmtOut :=
  fun stmtIn nargString => OptionT.mk (runForwardVerifierWide δ V stmtIn nargString)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [VCVCompatible Salt] [VCVCompatible U] [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] in
/-- Canonical salted verification agrees with the Section 5 forward-verifier computation. -/
lemma dsfsSaltedVerifier_verify (V : Verifier oSpec StmtIn StmtOut pSpec)
    (x : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    (Verifier.duplexSpongeFiatShamir δ V).verify x (Fin.cons π (fun i => i.elim0))
      = dsfsNARGVerify V x π := by
  rw [Verifier.duplexSpongeFiatShamir_verify]
  rfl

/-! ### Canonical state-restoration oracle model matching `hyb4`

`hyb4` samples its Fiat–Shamir oracle eagerly from `D_IP_salted.sample`, a uniform sampler over
`QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id`. Its carrier is
`(q : Domain) → Range q` is definitionally
`QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id`
(recall `fsVerifierMessageOracle = srVerifierMessageOracle` and `Id α = α`).
The two definitions below package
that same uniform-function model as the `(init, impl)` pair consumed by
`Verifier.StateRestoration.soundnessQueryBounded`, so the IP's SR-soundness hypothesis is stated
against exactly the oracle distribution `hyb4` uses. -/

/-- Canonical SR verifier message-oracle `init` matching `hyb4`'s eager `𝒟_IP_salted` sampling:
draw one uniform Fiat–Shamir verifier message function. -/
noncomputable def srInitDIP :
    ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :=
  D_IP_salted.sample (StmtIn := StmtIn) (Salt := Salt) pSpec

/-- Canonical SR shared-oracle handler: answer `oSpec` queries via `oSpecImpl`, ignoring the
pre-sampled verifier message function held in the state, matching the `.inl` branch of
`hybVerifierMessageImpl`. -/
def srImplLift (oSpecImpl : QueryImpl oSpec ProbComp) :
    QueryImpl oSpec
      (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp) :=
  ⟨fun q => StateT.lift (oSpecImpl q)⟩

/-- The sampler for `D2SAlgo`'s private coins `(Unit →ₒ U) + unifSpec`: alphabet samples via
`d2sUnitSampleImpl`, uniform `unifSpec` samples forwarded. This is the `privateImpl` that the
coin-bearing SR-soundness experiment uses to answer the `D2SAlgo` argument prover's coins —
exactly what `hybVerifierMessageImpl`'s private-sampling branches do in `Hyb₄`. -/
def d2sPrivateImpl [SampleableType U] :
    QueryImpl ((Unit →ₒ U) + unifSpec) ProbComp :=
  d2sUnitSampleImpl.addLift ⟨fun q => (query (spec := unifSpec) q : ProbComp _)⟩

/-- The §6.1 canonical SR handler for `Hyb₄`'s oracle model, written as an explicit 4-slot handler
(avoiding nested-`addLift` elaboration): `oSpec` via `srImplLift oSpecImpl`, the pre-sampled FS
verifier message function via `srChallengeQueryImpl'`, `D2SAlgo`'s `(Unit →ₒ U)` coins via
`d2sUnitSampleImpl`, and its `unifSpec` coins forwarded.  This is exactly the per-slot reduction of
`(srImplLift oSpecImpl).addLift (srChallengeQueryImpl'.addLift d2sPrivateImpl)` used by
`soundnessFailureProb` (each `addLift` slot unfolds via `add_apply_inl/inr` + `liftTarget`). -/
noncomputable def srHyb4Impl (oSpecImpl : QueryImpl oSpec ProbComp) :
    QueryImpl (oSpec + (srVerifierMessageOracle (StmtIn × Salt) pSpec + ((Unit →ₒ U) + unifSpec)))
      (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp) :=
  ⟨fun
  | .inl qS => StateT.lift (oSpecImpl qS)
  | .inr (.inl qC) => srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec) qC
  | .inr (.inr (.inl qU)) => StateT.lift (d2sUnitSampleImpl (U := U) qU)
  | .inr (.inr (.inr qN)) => StateT.lift (query (spec := unifSpec) qN)⟩

omit [SpongeUnit U] [SpongeSize U] [SaltCodec U δ Salt] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] [VCVCompatible Salt]
  [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **DSFS §6.1 handler identity.** The eager 4-slot hybrid handler `hybVerifierMessageImpl` for the
salted FS oracle `𝒟_IP_salted` answers each of its four query slots *exactly* as the canonical SR
handler `srHyb4Impl`. The only non-`rfl` slot is the verifier message oracle:
 the eagerly-sampled uniform
function-table answers a query by applying the table
(`pure (k q)`), which is precisely
`srChallengeQueryImpl'`; the other three slots are `StateT.lift`s of the same per-slot samplers
(the eager `get` is discarded). -/
theorem hybVerifierMessageImpl_eq_srAddLift (oSpecImpl : QueryImpl oSpec ProbComp) :
    hybVerifierMessageImpl (oSpec := oSpec) (U := U)
        (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec)
        oSpecImpl
      = srHyb4Impl oSpecImpl := by
  ext q : 1
  rcases q with qS | qC | qU | qN
  · -- `oSpec` slot: `StateT.lift (oSpecImpl qS)` (the eager `get` is discarded).
    funext s
    simp [hybVerifierMessageImpl, srHyb4Impl, StateT.lift]
  · -- verifier message slot: `pure (k qC)`, matching `srChallengeQueryImpl'`.
    funext s
    simp only [hybVerifierMessageImpl, srHyb4Impl, srChallengeQueryImpl']
    rfl
  · -- `(Unit →ₒ U)` coin slot: `StateT.lift (d2sUnitSampleImpl qU)`.
    funext s
    simp [hybVerifierMessageImpl, srHyb4Impl, StateT.lift]
  · -- `unifSpec` coin slot: `StateT.lift (query unifSpec qN)`.
    funext s
    simp [hybVerifierMessageImpl, srHyb4Impl, StateT.lift]

/-- Regroups the oracle sum for spec restoration. -/
def srReassocImpl :
    QueryImpl (oSpec + (srVerifierMessageOracle (StmtIn × Salt) pSpec + ((Unit →ₒ U) + unifSpec)))
      (OracleComp
        (((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))) :=
  ⟨fun
  | .inl qO =>
    query (spec :=
      ((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      (Sum.inr (Sum.inl qO))
  | .inr (.inl qC) =>
    query (spec :=
      ((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      (Sum.inr (Sum.inr qC))
  | .inr (.inr qA) =>
    query (spec :=
      ((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      (Sum.inl qA)⟩

/-- Reassociate a wide Hyb₄ query log in the same way as `srReassocImpl`. -/
def srReassocQueryLog
    (log : QueryLog (oSpec + (srVerifierMessageOracle (StmtIn × Salt) pSpec +
      ((Unit →ₒ U) + unifSpec)))) :
    QueryLog (((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)) :=
  log.map fun
    | ⟨.inl q, r⟩ => ⟨.inr (.inl q), r⟩
    | ⟨.inr (.inl q), r⟩ => ⟨.inr (.inr q), r⟩
    | ⟨.inr (.inr q), r⟩ => ⟨.inl q, r⟩

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt]
  [DecidableEq StmtIn] [DecidableEq U] in
theorem srReassocQueryLog_snd
    (log : QueryLog (oSpec + (srVerifierMessageOracle (StmtIn × Salt) pSpec +
      ((Unit →ₒ U) + unifSpec)))) :
    (srReassocQueryLog log).snd =
      filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log := by
  rw [srReassocQueryLog, QueryLog.snd, List.filterMap_map]
  refine List.filterMap_congr fun entry _ => ?_
  obtain ⟨q, r⟩ := entry
  rcases q with q | q | q <;> rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt]
  [DecidableEq StmtIn] [DecidableEq U] in
theorem withQueryLog_simulateQ_srReassoc {α : Type}
    (X : OracleComp (oSpec + (srVerifierMessageOracle (StmtIn × Salt) pSpec +
      ((Unit →ₒ U) + unifSpec))) α) :
    (simulateQ loggingOracle (simulateQ srReassocImpl X)).run =
      (fun p => (p.1, srReassocQueryLog p.2)) <$>
        simulateQ srReassocImpl (simulateQ loggingOracle X).run := by
  refine withQueryLog_simulateQ_of_query srReassocImpl _ ?_ X
  rintro (q | q | q) <;>
    simp [OracleComp.withQueryLog, srReassocImpl, QueryImpl.withLogging_apply, WriterT.run_tell]

/-- Embed a basic-FS query log into the wide Hyb₄ oracle sum. -/
def liftFSQueryLog
    (log : QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)) :
    QueryLog (oSpec + (srVerifierMessageOracle (StmtIn × Salt) pSpec +
      ((Unit →ₒ U) + unifSpec))) :=
  log.map fun
    | ⟨.inl q, r⟩ => ⟨.inl q, r⟩
    | ⟨.inr q, r⟩ => ⟨.inr (.inl q), r⟩

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt]
  [DecidableEq StmtIn] [DecidableEq U] in
theorem filter_liftFSQueryLog
    (log : QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)) :
    filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U)
      (liftFSQueryLog (U := U) log) = log := by
  rw [liftFSQueryLog, filterD2SVerifierMessagePlusUnitQueryLog, List.filterMap_map]
  refine (List.filterMap_congr (g := some) ?_).trans List.filterMap_some
  rintro ⟨q, r⟩ _
  cases q <;> rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt]
  [DecidableEq StmtIn] [DecidableEq U] in
theorem withQueryLog_simulateQ_liftFS {α : Type}
    (X : OracleComp (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) α) :
    (simulateQ loggingOracle
        (simulateQ (liftFSSaltedQueriesToD2SVerifierMessagePlusUnit (U := U)) X)).run =
      (fun p => (p.1, liftFSQueryLog (U := U) p.2)) <$>
        simulateQ (liftFSSaltedQueriesToD2SVerifierMessagePlusUnit (U := U))
          (simulateQ loggingOracle X).run := by
  refine withQueryLog_simulateQ_of_query
    (liftFSSaltedQueriesToD2SVerifierMessagePlusUnit (U := U)) _ ?_ X
  rintro (q | q) <;>
    simp [OracleComp.withQueryLog, liftFSSaltedQueriesToD2SVerifierMessagePlusUnit,
      QueryImpl.withLogging_apply, WriterT.run_tell]

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] codec [VCVCompatible Salt]
  [DecidableEq StmtIn] [DecidableEq U] in
theorem filter_withQueryLog_simulateQ_liftFS {α : Type}
    (X : OracleComp (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec) α) :
    (fun p => (p.1,
        filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) p.2)) <$>
        (simulateQ loggingOracle
          (simulateQ (liftFSSaltedQueriesToD2SVerifierMessagePlusUnit (U := U)) X)).run =
      simulateQ (liftFSSaltedQueriesToD2SVerifierMessagePlusUnit (U := U))
        (simulateQ loggingOracle X).run := by
  rw [withQueryLog_simulateQ_liftFS]
  simp only [Functor.map_map, filter_liftFSQueryLog, Prod.eta]
  change id <$> _ = _
  rw [id_map]

omit [VCVCompatible StmtIn] [SpongeUnit U] [SpongeSize U] [∀ i, VCVCompatible (pSpec.Message i)]
  [SaltCodec U δ Salt] codec [VCVCompatible Salt] [DecidableEq StmtIn] [DecidableEq U]
  [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **§6.1 infra lemma 1 — prover spec-reassoc collapse.** Composing the SR experiment
handler with the associator `srReassocImpl` recovers the eager `Hyb₄` handler. -/
theorem srHyb4Impl_eq_expHandler_compose_srReassoc (oSpecImpl : QueryImpl oSpec ProbComp) :
    (((d2sPrivateImpl (U := U)).addLift
        (srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) oSpecImpl +
          (srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec))) :
        QueryImpl
          (((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
          (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp)) ∘ₛ
        srReassocImpl)
      = srHyb4Impl oSpecImpl := by
  ext q : 1
  rcases q with qO | qC | qU | qN <;> funext state <;>
    simp [srReassocImpl, srHyb4Impl, QueryImpl.addLift_def,
      srImplLift, srChallengeQueryImpl', d2sPrivateImpl, StateT.lift]
  all_goals simp only [StateT.liftM_def, StateT.lift, bind_pure_comp]

omit [SpongeUnit U] [SpongeSize U] [DecidableEq StmtIn] [DecidableEq U] codec
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] [VCVCompatible Salt]
  [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **§6.1 infra lemma 2 — verifier transcript-routing collapse.** The eager `Hyb₄` handler
composed with `liftFSSaltedQueriesToD2SVerifierMessagePlusUnit` equals the bare SR verifier
handler. -/
theorem expVerifyHandler_eq_hybVerifierMessageImpl_compose_liftFS
    (oSpecImpl : QueryImpl oSpec ProbComp) :
    ((hybVerifierMessageImpl (oSpec := oSpec) (U := U)
          (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec)
          oSpecImpl)
        ∘ₛ liftFSSaltedQueriesToD2SVerifierMessagePlusUnit)
      = ((srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) oSpecImpl).addLift
          (srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec)) :
        QueryImpl (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)
          (StateT (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id) ProbComp)) := by
  ext q : 1
  rcases q with qO | qC <;>
    funext s <;>
    simp [QueryImpl.compose, liftFSSaltedQueriesToD2SVerifierMessagePlusUnit,
      QueryImpl.addLift, srImplLift, srChallengeQueryImpl', StateT.lift] <;>
    simp [hybVerifierMessageImpl, StateT.lift]
  rfl

/-- The argument prover `D2SAlgo^f(𝒫̃)` as a coin-bearing argument prover for the single-salt FS:
de-abort with the shared `defaultFSSaltedOutput` (matching `basicFiatShamirGame`'s
`·.getD (defaultFSSaltedOutput …)` — salt = encoded DS default), then `srReassocImpl`
regroups `oSpec + (vmsg + aux) → aux + (oSpec + vmsg)`.  No output reassoc (the argument prover
output `StmtIn × FSSaltedNARGString` is the `D2SAlgo` argument prover's output verbatim). -/
def nargInducedProver
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    OracleComp (((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StmtIn × FSSaltedNARGString pSpec Salt) :=
  simulateQ srReassocImpl
    ((fun o => o.getD (defaultFSSaltedOutput (U := U) (δ := δ))) <$>
      (d2sAlgoTransform maliciousProver).run)

/-- Aggregate bound on the basic-FS verifier message calls of a regrouped single-salt prover. -/
abbrev IsSaltedFSVerifierMessageQueryBound {α : Type}
    (prover : OracleComp
      (((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)) α)
    (t : ℕ) : Prop :=
  prover.IsQueryBoundP (publicQuerySelector
    (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt) (oSpec := oSpec))) t

omit [∀ i, VCVCompatible (pSpec.Challenge i)] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible Salt] in
/-- Regrouping the D2S output preserves its aggregate basic-FS verifier message-query budget. -/
theorem isSaltedFSVerifierMessageBound_nargInducedProver
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    {t : ℕ}
    (hBound : IsD2SAlgoVerifierMessageQueryBound (d2sAlgoTransform maliciousProver) t) :
    IsSaltedFSVerifierMessageQueryBound (nargInducedProver maliciousProver d2sAlgoTransform) t := by
  classical
  unfold nargInducedProver
  rw [simulateQ_map]
  change OracleComp.IsQueryBoundP
    ((fun o => o.getD (defaultFSSaltedOutput (U := U) (δ := δ))) <$> simulateQ srReassocImpl
      (d2sAlgoTransform maliciousProver).run)
    (publicQuerySelector (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt))) t
  rw [OracleComp.isQueryBoundP_map_iff]
  refine hBound.simulateQ_of_step ?_ ?_
  · rintro (qO | qC | qA) hq
    · simp [isD2SAlgoVerifierMessageQuery] at hq
    · simp only [srReassocImpl]
      change OracleComp.IsQueryBoundP (liftM (OracleSpec.query _) :
        OracleComp
          (((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)) _)
        (publicQuerySelector (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt))) 1
      rw [OracleComp.isQueryBoundP_query_iff]
      simp [publicQuerySelector, Verifier.StateRestoration.isSrChallengeMove]
    · simp [isD2SAlgoVerifierMessageQuery] at hq
  · rintro (qO | qC | qA) hq
    · simp only [srReassocImpl]
      change OracleComp.IsQueryBoundP (liftM (OracleSpec.query _) :
        OracleComp
          (((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)) _)
        (publicQuerySelector (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt))) 0
      rw [OracleComp.isQueryBoundP_query_iff]
      simp [publicQuerySelector, Verifier.StateRestoration.isSrChallengeMove]
    · simp [isD2SAlgoVerifierMessageQuery] at hq
    · simp only [srReassocImpl]
      change OracleComp.IsQueryBoundP (liftM (OracleSpec.query _) :
        OracleComp
          (((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)) _)
        (publicQuerySelector (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt))) 0
      rw [OracleComp.isQueryBoundP_query_iff]
      simp [publicQuerySelector]

omit [∀ i, VCVCompatible (pSpec.Challenge i)] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible Salt] in
/-- The single-salt SR-KS wrapper only repackages the `D2SAlgo` argument prover's output, so it
preserves the same aggregate basic-FS verifier message-query bound. -/
theorem isSaltedFSVerifierMessageBound_srInducedProverKS
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    {t : ℕ}
    (hBound : IsD2SAlgoVerifierMessageQueryBound (d2sAlgoTransform maliciousProver) t) :
    IsSaltedFSVerifierMessageQueryBound
      (srInducedProverKS (nargInducedProver maliciousProver d2sAlgoTransform)) t := by
  classical
  rw [srInducedProverKS_eq_map]
  change OracleComp.IsQueryBoundP
    ((fun p => ((p.1, p.2.1), p.2.2, ())) <$>
      nargInducedProver maliciousProver d2sAlgoTransform)
    (publicQuerySelector (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt))) t
  rw [OracleComp.isQueryBoundP_map_iff]
  exact isSaltedFSVerifierMessageBound_nargInducedProver maliciousProver d2sAlgoTransform hBound

/-- The basic-FS prover class produced by a fixed D2S algorithm transform. -/
def basicFSCompiledKSBound
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (t : ℕ) :
    OracleComp (((Unit →ₒ U) + unifSpec) + (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StmtIn × FSSaltedNARGString pSpec Salt) → Prop :=
  fun prover => ∃ maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ,
    maliciousProver.IsQueryBoundP (isDSFSPublicQuery (oSpec := oSpec)) t ∧
      prover = nargInducedProver maliciousProver d2sAlgoTransform

omit [∀ i, VCVCompatible (pSpec.Challenge i)] codec [DecidableEq StmtIn] [DecidableEq U]
  [VCVCompatible Salt] in
/-- The Lemma-5.1 output bound places every `D2SAlgo` argument prover in the corresponding SR-KS
class. -/
theorem basicFSCompiledKSBound_to_sr
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (t : ℕ)
    (hD2SBound : ∀ maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ,
      maliciousProver.IsQueryBoundP (isDSFSPublicQuery (oSpec := oSpec)) t →
        IsD2SAlgoVerifierMessageQueryBound (d2sAlgoTransform maliciousProver) t)
    (prover : OracleComp
      (((Unit →ₒ U) + unifSpec) + (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StmtIn × FSSaltedNARGString pSpec Salt))
    (hBound : basicFSCompiledKSBound d2sAlgoTransform t prover) :
    IsSaltedFSVerifierMessageQueryBound (srInducedProverKS prover) t := by
  classical
  obtain ⟨maliciousProver, hMaliciousBound, rfl⟩ := hBound
  exact isSaltedFSVerifierMessageBound_srInducedProverKS maliciousProver d2sAlgoTransform
    (hD2SBound maliciousProver hMaliciousBound)

omit [DecidableEq U] codec in
/-- Compiled-bound reduction preserving the supplied SR extractor. -/
theorem basicFS_nonRewindingKS_withCompiledBound_fixedExtractor
    [∀ i, DecidableEq (pSpec.Message i)]
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ) (Salt := Salt)
      (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (relIn : Set (StmtIn × WitIn)) (langOut : Set StmtOut)
    (E : Extractor.StateRestoration oSpec StmtIn WitIn Unit pSpec (Salt := Salt))
    (t : ℕ)
    (hD2SBound : ∀ maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ,
      maliciousProver.IsQueryBoundP (isDSFSPublicQuery (oSpec := oSpec)) t →
        IsD2SAlgoVerifierMessageQueryBound (d2sAlgoTransform maliciousProver) t)
    (ε_sr : ENNReal)
    (h_IP_SR_KS : ∀ P : OracleComp
        (((Unit →ₒ U) + unifSpec) + (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec))
        ((StmtIn × Salt) × pSpec.Messages × Unit),
      P.IsQueryBoundP (publicQuerySelector (Verifier.StateRestoration.isSrChallengeMove
        (Salt := Salt) (oSpec := oSpec))) t →
      Verifier.StateRestoration.knowledgeSoundnessFailureProb (Salt := Salt)
        (init := srInitDIP) (impl := srImplLift oSpecImpl) E
        relIn {yu : StmtOut × Unit | yu.1 ∈ langOut}
        V (normalizePrivateCoins (d2sPrivateImpl (U := U)) P) ≤ ε_sr) :
    ∀ P, basicFSCompiledKSBound d2sAlgoTransform t P →
      Pr{let z ← adaptiveNARGKnowledgeSoundnessExp
            (srInitDIP (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec))
                ((srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec)
                  oSpecImpl).addLift srChallengeQueryImpl')
                (Verifier.compileFiatShamir (Salt := Salt) V).toNARG
                (fsSRDelegatingNARGExtractor E)
                (normalizePrivateCoins (d2sPrivateImpl (U := U)) P)}[
                  nargKSFailEvent relIn langOut z] ≤ ε_sr := by
  intro P hP
  have hBound := basicFSCompiledKSBound_to_sr d2sAlgoTransform t hD2SBound P hP
  unfold IsSaltedFSVerifierMessageQueryBound at hBound
  rw [srInducedProverKS_eq_map, OracleComp.isQueryBoundP_map_iff] at hBound
  exact CanonicalFS.canonicalFiatShamir_knowledgeSoundness_of_fixedExtractor
    (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (WitIn := WitIn)
    (pSpec := pSpec) (Salt := Salt) ((Unit →ₒ U) + unifSpec) d2sPrivateImpl
    V relIn langOut
    (srInitDIP (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec))
    (srImplLift (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) oSpecImpl) E
    (publicQuerySelector (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt)))
    (publicQuerySelector (Verifier.StateRestoration.isSrChallengeMove (Salt := Salt)))
    (fun _ h => h) t ε_sr h_IP_SR_KS P hBound

end

end DuplexSpongeFS
