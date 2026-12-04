/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Construction
public import ArkLib.OracleReduction.NARG.FiatShamir.DecoderBias
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Defs
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Nondegeneracy
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness.ReferenceExecution
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.ProverTransform
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.TraceTransform
public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical
public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind
public import VCVio.OracleComp.QueryTracking.QueryBound

/-!
# Games and bounds for duplex-sponge Fiat--Shamir

This module defines the common experiments, their numbered hybrid distributions, numerical
bounds, and prover query-budget hypotheses. All five hybrids return the same observable
`Option BasicFiatShamirGameOutput`: statement, verifier output, salted NARG string, and tagged
query trace. The `none` outcome records prover abort.

## Hybrid numbering

* `hyb0`: the real duplex-sponge game, with an eagerly sampled `(h, p)` oracle family and
  the supplied trace transformation into the common observable output.
* `hyb1`: the sponge game run through the oracle wrapper `D2SQuery`, with an eagerly sampled
  uniform encoded-verifier-message oracle `g`. The prover's oracle-wrapper state is retained
  for the verifier.
* `hyb2`: the same oracle wrapper with a uniform decoded-verifier-message oracle `e` and memoized
  uniform-preimage sampling through the codec.
* `hyb3`: the oracle wrapper with the salted Fiat--Shamir oracle `f`, encoded-prefix key conversion,
  and memoized codec-preimage sampling, retaining the prover's state for the verifier.
* `hyb4`: the transformed prover followed by the standard salted Fiat--Shamir verifier under
  the same kind of salted oracle `f`.

The adjacent comparison modules export `hyb0_hyb1_indistinguishability`,
`hyb1_hyb2_indistinguishability`, `discreteTVDist_hyb2_hyb3_eq_zero`, and
`hyb3_hyb4_indistinguishability`. They correspond to [CO25, Claims 5.21--5.24]. The encoded/decoded
carrier comparison has distance zero; the other comparisons retain their existing proved
bounds and hypotheses. `KeyLemma.lean` combines the four transitions into the final transform
comparison, including the sharper codec-switch envelope.

## Parameters and owners

`StmtIn` represents the paper's hash-input space for a fixed instance-size bound. The `n` in
`pSpec : ProtocolSpec n` counts protocol messages (`2k` under `NondegenerateRounds`, where the
paper's `k` counts rounds), and `codec.decodingBias` supplies the fixed per-round codec errors.
This file owns game definitions and numerical bounds; the adjacent comparison modules own their
coupling arguments. Shared probability laws come from VCVio; reduction-specific relational
and query-tracking lemmas live in `Security/Proofs/Support/`. `QueryBudget.lean` proves the
transformed-prover query bounds.

## References

* [Chiesa, A. and Orrù, M., *A Fiat--Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage

section Predicates

variable {ι : Type} {oSpec : OracleSpec ι} {U : Type} {κ : Type}
  {verifierMessageSpec : OracleSpec κ}

/-- verifier message-slot queries of the wide §5.8 game surface
`oSpec + D2SVerifierMessagePlusUnitOracle verifierMessageSpec`.  Generalizes
`isD2SAlgoVerifierMessageQuery` (KeyLemma) from the basic-FS instantiation to an arbitrary
verifier message spec. -/
def isVerifierMessageQuery :
    (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

instance : DecidablePred
    (isVerifierMessageQuery (oSpec := oSpec) (U := U)
      (verifierMessageSpec := verifierMessageSpec)) := fun t =>
  match t with
  | .inl _ => Decidable.isFalse fun h => h
  | .inr (.inl _) => Decidable.isTrue trivial
  | .inr (.inr _) => Decidable.isFalse fun h => h

/-- verifier message-slot queries of the narrow spec
`D2SVerifierMessagePlusUnitOracle verifierMessageSpec` (the `gImpl` target surface). -/
def isVerifierMessageQueryNarrow :
    (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec).Domain → Prop
  | .inl _ => True
  | .inr _ => False

instance : DecidablePred
    (isVerifierMessageQueryNarrow (U := U) (verifierMessageSpec := verifierMessageSpec)) := fun t =>
  match t with
  | .inl _ => Decidable.isTrue trivial
  | .inr _ => Decidable.isFalse fun h => h

@[simp]
lemma not_isVerifierMessageQueryNarrow_inr (t : ((Unit →ₒ U) + unifSpec).Domain) :
    ¬ isVerifierMessageQueryNarrow (U := U) (verifierMessageSpec := verifierMessageSpec) (.inr t) :=
  fun h => h

end Predicates

namespace Hyb0Hyb1

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn U : Type}
  [SpongeUnit U] [SpongeSize U]

/-- Any duplex-sponge query (`h`, `p`, or `p⁻¹`) on the wide Lemma 5.1 surface. -/
def isProverDSQuery :
    (oSpec + duplexSpongeOracle StmtIn U).Domain → Prop
  | .inr _ => True
  | _ => False

instance : DecidablePred (isProverDSQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :=
  fun q => match q with
  | .inl _ => .isFalse fun h => h
  | .inr _ => .isTrue trivial

end Hyb0Hyb1

section RoundQueryPredicate

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn U : Type} [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U] {δ : ℕ}

/-- verifier message-slot queries of the wide `gSpec` game surface **at a fixed verifier message
round**
`i`. Refinement of `isVerifierMessageQuery`: one charged label of the native simulation bound. -/
def isVerifierMessageQueryAt (i : pSpec.ChallengeIdx) :
    (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
      (gSpec (U := U) StmtIn pSpec δ)).Domain → Prop
  | .inr (.inl qc) => qc.1 = i
  | _ => False

instance instDecidablePredIsVerifierMessageQueryAt (i : pSpec.ChallengeIdx) :
    DecidablePred (isVerifierMessageQueryAt (oSpec := oSpec) (U := U) (StmtIn := StmtIn)
      (pSpec := pSpec) (δ := δ) i) := fun t =>
  match t with
  | .inl _ => Decidable.isFalse fun h => h
  | .inr (.inl qc) => decidable_of_iff (qc.1 = i) Iff.rfl
  | .inr (.inr _) => Decidable.isFalse fun h => h

end RoundQueryPredicate

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  -- [CO25, Def. 4.1] codec: supplies sizes and Serialize/Deserialize via projections.
  [codec : Codec pSpec U]
  {δ : Nat}
  -- Pre-encoded salt type used by FS-standard side (paper's `{0,1}^{δ⋆}`); bridged from the
  -- on-sponge `Vector U δ` salt via `SaltCodec.encode = bin` (the binary salt representation
  -- of [CO25, §5.4]).
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type}
  {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

-- Statement shorthands for this file's pinned spellings (see `Security/KeyLemma/README.md`).
-- No notation pins `T_H`/`T_P`: several theorems (incl. the frozen
-- `discreteTVDist_hyb2_hyb3_eq_zero`) bind their
-- own pair, which a file-level capture would silently bypass.  The frozen §HybAssembly
-- claim statement keeps its literal spelling.
local notation "DIPSalted" => D_IP_salted.sample (StmtIn := StmtIn) (Salt := Salt)
local notation "DSFSTypedNARGStringₚ" => DSFSTypedNARGString (pSpec := pSpec) (U := U)
local notation "GImplₚ" => GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "CodecBridgeMemo" => d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "D2STraceTransformₚ" => D2STraceTransform (Salt := Salt) (oSpec := oSpec)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "hyb2TraceTranslationₚ" => hyb2TraceTranslation (δ := δ) (Salt := Salt)
  (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

section SecurityGames

/-! ### Spec plumbing — lift verifier queries and project auxiliary log entries -/

/-- Simple query impl lift:
Lift salted basic-FS verifier queries into the external `f_i` oracle plus D2S auxiliary
sampling oracles used by `D2SAlgo^f`.  Salt is the pre-encoded type `{0,1}^{δ⋆}` (paper). -/
def liftFSSaltedQueriesToD2SVerifierMessagePlusUnit :
    QueryImpl (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec) (OracleComp (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) :=
  ⟨fun q =>
    match q with
    | .inl qShared =>
        query
          (spec := oSpec +
            D2SVerifierMessagePlusUnitOracle (U := U)
              (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
          (Sum.inl qShared)
    | .inr qFS =>
        query
          (spec := oSpec +
            D2SVerifierMessagePlusUnitOracle (U := U)
              (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
          (Sum.inr (Sum.inl qFS))⟩

/-- **[CO25, §5.8]** Project out the auxiliary unit-sampling queries from logs over
`oSpec + (verifierMessageSpec + Unit →ₒ U)`, retaining only shared and verifier message entries. -/
def filterD2SVerifierMessagePlusUnitQueryLog {κ : Type} {verifierMessageSpec : OracleSpec κ}
    (log : QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)) :
    QueryLog (oSpec + verifierMessageSpec) :=
  log.filterMap fun entry =>
    match entry with
    | ⟨.inl q, r⟩ => some ⟨.inl q, r⟩
    | ⟨.inr (.inl q), r⟩ => some ⟨.inr q, r⟩
    | ⟨.inr (.inr _), _⟩ => none

local notation "filterLogₚ" => filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U)

/-! ### Game output types and game bodies (`Hyb_0` / `Hyb_4`) -/

/-- **[CO25, Lemma 5.1]** Output type for the salted basic Fiat-Shamir game (`Hyb_4`):
`(b, 𝕩, π = (τ̌, messages), tr)` where
- `none : Option StmtOut` represents `b = 0`, while `some stmtOut` represents `b = 1`
- `τ̌ = bin (τ) ∈ {0,1}^{δ⋆}`
- `tr` is the combined query log over the salted `fsVerifierMessageOracle (StmtIn × Salt) pSpec`
-/
abbrev BasicFiatShamirGameOutput :=
  StmtIn × Option StmtOut × FSSaltedNARGString pSpec Salt ×
    TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)

local notation "CanonicalFSOut" => BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
  (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)

/-- **[CO25, Lemma 5.1]** Output type for the duplex-sponge Fiat-Shamir game (`Hyb_0` left-hand
experiment): statement-in, optional statement-out/decision, salted NARG string, and combined query
log over `duplexSpongeOracle`.  A rejected execution retains the other three fields. -/
abbrev DSFSGameOutput :=
  StmtIn × Option StmtOut × DSFSTypedNARGStringₚ δ ×
    TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)

/-- **[CO25, Lemma 5.1]** The basic-FS verifier `𝒱_std^f` as a standalone computation: derive the FS
transcript from the salted NARG string — routing `fsVerifierMessageOracle` queries into the wide
`D2SVerifierMessagePlusUnitOracle` spec via `liftFSSaltedQueriesToD2SVerifierMessagePlusUnit`,
lifting the `V.verify` call (which uses only `oSpec`) the same way — and return the optional
output statement.
Factored out of `basicFiatShamirGame` so the `hyb4_eq` log-strip treats it opaquely; it equals
the FS argument verifier `fsSaltedVerify` routed through the same lift (the `hyb4_eq` verifier
part). -/
def basicFSVerifierComp (V : Verifier oSpec StmtIn StmtOut pSpec)
    (stmtAndProof : StmtIn × FSSaltedNARGString pSpec Salt) : OracleComp
    (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
    (Option StmtOut) :=
  -- `𝒱_std^f` IS the FS argument verifier `fsSaltedVerify`, with ALL its queries (the
  -- `deriveTranscriptFS` verifier message queries AND the `oSpec`-only `V.verify` queries) routed
  -- into the wide spec by the single relabel `liftFSSaltedQueriesToD2SVerifierMessagePlusUnit`.
  -- Defining it this way (not routing `deriveTranscriptFS` and `V.verify` separately) makes the
  -- `hyb4_eq` verifier collapse a one-liner: `simulateQ Hyb₄ (basicFSVerifierComp V p) =
  -- simulateQ ⟨Hyb₄ ∘ₛ liftFS⟩ (fsSaltedVerify …).run` by `simulateQ_compose` + infra lemma 2.
  simulateQ
    (liftFSSaltedQueriesToD2SVerifierMessagePlusUnit
      (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    ((fsSaltedVerify (Salt := Salt) V stmtAndProof.1 stmtAndProof.2).run)

/-- Shared de-abort value for the basic-FS side: on prover abort, `basicFiatShamirGame`
(`Hyb_4`) and the induced SR/argument provers (`nargInducedProver`, `nargInducedProverKS`,
`hyb4KSProverVerifierExp`) all fall back to this statement and NARG string pair.

Its salt component is the **encoded DS-side default** `SaltCodec.encode (default : Vector U δ)`
— matching `hybridGame`'s de-abort (`nargString := default : DSFSTypedNARGString`, whose salt
`hybridGameDist` then encodes) — so that `Hyb_3` and `Hyb_4` agree on the emitted NARG string (and
on the verifier's subsequent `f`-query keys) conditioned on a prover abort. A plain
`(default : Salt)` here would let the two games diverge by exactly the prover-abort
probability: no `SaltCodec` law relates `encode default` and `default`, and the abort mass is
prover phase, which a verifier-only collision estimate does not cover. Single source of truth
so the game and the induced provers cannot drift apart. -/
def defaultFSSaltedOutput : StmtIn × FSSaltedNARGString pSpec Salt :=
  (default, (SaltCodec.encode (Salt := Salt) (default : Vector U δ), default))

/-- **[CO25, Lemma 5.1]** Verifier half of the basic-FS game, shared by `basicFiatShamirGame`
(which halts on prover abort) and `basicFiatShamirGameDeabort` (which substitutes
`defaultFSSaltedOutput`).  Given the prover's statement, NARG string and raw query log, runs
`𝒱_std^f` and assembles the tagged output.

Factored out so the two abort conventions share a **syntactically identical** continuation:
the halt-vs-de-abort bridge lemmas (`KeyLemmaDeabort.lean`) then never have to unfold the
verifier body. -/
def basicFSGameTail (V : Verifier oSpec StmtIn StmtOut pSpec)
    (stmtAndProof : StmtIn × FSSaltedNARGString pSpec Salt) (proveQueryLogRaw : QueryLog (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) :
    AbortComp (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
    (CanonicalFSOut) := do
  let verifierComp :
      OracleComp (oSpec +
        D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
        (Option StmtOut) := basicFSVerifierComp V stmtAndProof
  let ⟨stmtOut, verifyQueryLogRaw⟩ ← (simulateQ loggingOracle verifierComp).run
  let proveQueryLog :=
    filterLogₚ proveQueryLogRaw
  let verifyQueryLog :=
    filterLogₚ verifyQueryLogRaw
  let taggedP := proveQueryLog.map fun e => (SourceTag.prover, e)
  let taggedV := verifyQueryLog.map fun e => (SourceTag.verifier, e)
  return ⟨stmtAndProof.1, stmtOut, stmtAndProof.2, taggedP ++ taggedV⟩

/-- **[CO25, Lemma 5.1]** Right-hand game for Lemma 5.1 (the basic-FS game).
Runs `𝒱_std^f` against the `D2SAlgo` argument prover `D2SAlgo^f(𝒫̃~)`.
- Prover outputs `(𝕩, (τ̌, messages))`
- Verifier queries `f` at `(𝕩, τ̌, messages)`
-/
def basicFiatShamirGame (V : Verifier oSpec StmtIn StmtOut pSpec) (P : AbortComp (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
    (StmtIn × FSSaltedNARGString pSpec Salt)) : AbortComp (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
    (CanonicalFSOut) := do
  let ⟨stmtAndProof?, proveQueryLogRaw⟩ ← (simulateQ loggingOracle P).run
  -- [CO25, §5.6, proof of Lemma 5.8]: "if `DSQuery` aborts then execution stops and the
  -- query-answer trace is stopped at that point" — on prover abort the game HALTS; the verifier
  -- phase does not run.  Symmetric with `hybridGame` (both games must move together: asymmetric
  -- abort conventions create tvDist mass no claim bound covers).
  -- The de-aborting variant (kept for the §6 NARG/SR bridges, whose experiments take a *total*
  -- prover) is `basicFiatShamirGameDeabort` in `KeyLemmaDeabort.lean`; it shares
  -- `basicFSGameTail` verbatim, and `hyb4_le_hyb4Deabort` bridges the two.
  let stmtAndProof ← stmtAndProof?.getM
  basicFSGameTail V stmtAndProof proveQueryLogRaw

/-- **[CO25, Lemma 5.1]** Left-hand game for Lemma 5.1 (the DSFS game).
Runs `𝒱^{h,p}` against the malicious argument prover `𝒫̃~` (this is `Hyb_0`).
- Prover outputs `(𝕩, (τ, messages))`
- Verifier queries `h, p` only (no `p⁻¹` per Figure 4 line 3)
-/
def dsfsGame (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    AbortComp (oSpec + duplexSpongeOracle StmtIn U)
    (DSFSGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U) (δ := δ)) := do
  let ⟨⟨stmtIn, nargString⟩, proveQueryLog⟩ ← (simulateQ loggingOracle P).run
  -- Type-level [CO25, Figure 4] line 3 (`𝒱^{h,p}`): the narrow forward-only verifier is built and
  -- `liftComp`-ed to the wide spec via `runForwardVerifierWide`; the subsequent
  -- `simulateQ loggingOracle` emits a wide-spec query log with no `p⁻¹` entries from `V`.
  let verifyCompWide := runForwardVerifierWide δ V stmtIn nargString
  let ⟨stmtOut, verifyQueryLog⟩ ← liftM (simulateQ loggingOracle verifyCompWide).run
  let taggedP := proveQueryLog.map fun e => (SourceTag.prover, e)
  let taggedV := verifyQueryLog.map fun e => (SourceTag.verifier, e)
  return ⟨stmtIn, stmtOut, nargString, taggedP ++ taggedV⟩

/-- **[CO25, §5.8]** Execute a Section 5.8 line-4 trace map (e.g. D2STrace = `(φ⁻¹, ψ) ∘ StdTrace`)
inside `ProbComp` by interpreting the auxiliary unit-sampling oracle uniformly. -/
def runHybridTraceMap [instSampleable : SampleableType U]
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    (traceMap : D2STraceTransformₚ verifierMessageSpec)
    (fullTrace : TaggedQueryLog (oSpec + verifierMessageSpec)) : ProbComp
    (Option (TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec))) :=
  simulateQ
    (d2sUnitSampleImpl (instSampleable := instSampleable) (U := U))
    ((traceMap fullTrace).run)

/-- The narrow-to-wide `D2SVerifierMessagePlusUnitOracle` injection used by the shared hybrid
handlers and by the Claim 5.22/5.23 relational simulations. -/
def stepInj {κ : Type} (verifierMessageSpec : OracleSpec κ) :
    QueryImpl (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)) :=
  ⟨fun t => liftM (OracleSpec.query
    (spec := oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) (Sum.inr t))⟩

/-! ### Common eager-sample handler for `Hyb_1` / `Hyb_2` / `Hyb_3` / `Hyb_4` -/

/-- **[CO25, §5.8]** Stateless 4-slot query handler for the §5.8 hybrid experiment: ambient `oSpec`
queries → caller-supplied `oSpecImpl`; verifier message queries → `pure (k_vmsg q)` (paper
`𝒟_Σ` / `𝒟_e` / `𝒟_IP_salted`); auxiliary unit queries → `d2sUnitSampleImpl` (fresh per
call); auxiliary `unifSpec` queries → ambient `ProbComp` uniform sampling.  The deterministic table
carrier is read from the state but never mutated — sampled once at game initialization
and held fixed [CO25, Eqs. (18), (55), (57)].  The paper has no ambient distribution; we
take an arbitrary `QueryImpl oSpec ProbComp` instead, which the caller specializes (e.g. to
the empty spec for paper fidelity). -/
def hybVerifierMessageImpl [instSampleable : SampleableType U]
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    (oSpecImpl : QueryImpl oSpec ProbComp) :
    QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT (QueryImpl verifierMessageSpec Id) ProbComp) :=
      -- the sampled oracle function is embedded into StateT as
      -- `(QueryImpl verifierMessageSpec Id)` type
  ⟨fun
    | .inl (qShared : ι) =>
        StateT.lift <| oSpecImpl qShared
    | .inr (.inl (qVMsg : κ)) => do -- `κ`
        let kC : (QueryImpl verifierMessageSpec Id) ← get
        StateT.lift <| pure (kC qVMsg)
    | .inr (.inr (.inl (qUnit : Unit))) => -- (Unit →ₒ U) => alphabet sampling, e.g. in LookAhead
        StateT.lift <| d2sUnitSampleImpl (instSampleable := instSampleable) (U := U) qUnit
    | .inr (.inr (.inr (qUnif : ℕ))) => -- unifSpec => default from ProbComp, we adopt it for `ψ⁻¹`
        StateT.lift <|
          (show ProbComp (unifSpec.Range qUnif) from
            query (spec := unifSpec) qUnif)⟩

/-! ### DSFS-side handler for `Hyb_0` -/

/-- **[CO25, §5.8]** Hyb_0. Sampler for the DSFS-side experiment carrier: draws one realization of
`(h, p)` from the duplex-sponge oracle distribution `𝒟_𝔖` [CO25, Def. 4.3].  The carrier is
held fixed by `hyb0Impl` for the entire game run. -/
def hyb0Init : ProbComp (DuplexSpongeOracleFamily StmtIn U) :=
  DuplexSpongeOracleFamily.sample StmtIn U

/-- **[CO25, §5.8]** Hyb_0 uses the Construction 4.4 implementation
`DuplexSpongeOracleFamily.withOracle`.
Ambient queries use the caller-supplied stateless `oSpecImpl`; sponge queries use
`DuplexSpongeOracleFamily.answer`.
The realization `(h, p)` is sampled once by `hyb0Init` and remains fixed throughout the game. -/
def hyb0Impl (oSpecImpl : QueryImpl oSpec ProbComp) :
    QueryImpl (oSpec + duplexSpongeOracle StmtIn U)
    (StateT (DuplexSpongeOracleFamily StmtIn U) ProbComp) :=
  DuplexSpongeOracleFamily.withOracle oSpecImpl

/-! ### Common hybrid game skeleton (Figure 4 lines 2–3) -/

/-- **[CO25, §5.8]** Verifier half of the hybrid game skeleton (Figure 4 line 3), shared by every
abort convention: given the prover phase's statement, NARG string, threaded memo and raw query log,
runs `𝒱^{D2SQuery^g}` and assembles the tagged output.

Factored out (like `basicFSGameTail`) so that any variant of the prover-abort handling shares
a **syntactically identical** continuation — bridge lemmas never unfold the verifier body. -/
def hybridGameTail [∀ i, DecidableEq (pSpec.Message i)]
    {κ : Type} {verifierMessageSpec : OracleSpec κ} {T_H : Type} {T_P : Type}
    [LawfulTraceNablaImpl T_H T_P StmtIn U] {M : Type} [Inhabited M]
    (gImpl : GImplₚ verifierMessageSpec M) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (stmtIn : StmtIn) (nargString : DSFSTypedNARGStringₚ δ)
    (d2sState₁ : D2SQueryState StmtIn pSpec U δ T_H T_P)
    (memo₁ : M)
    (proveQueryLogRaw :
      QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)) :
    AbortComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
    (StmtIn × Option StmtOut × DSFSTypedNARGStringₚ δ ×
      TaggedQueryLog (oSpec + verifierMessageSpec)) := do
  -- Type-level [CO25, Figure 4] line 3 (`𝒱^{h,p}`): the narrow forward-only verifier is built and
  -- `liftComp`-ed to the wide spec, via `runForwardVerifierWide`.
  let rawVerifierComp := runForwardVerifierWide δ V stmtIn nargString
  -- Verifier: resume both layers of the prover's oracle-wrapper state.  The outer
  -- `D2SQueryState` carries the accumulated trace, `trΔ`, and rate-only cache; the inner
  -- `memo₁` carries the paper's global `tr_i` codec memo (vacuous for `M := PUnit`).
  let verifierComp :=
    d2fRawFrom (T_H := T_H) (T_P := T_P) gImpl rawVerifierComp d2sState₁ memo₁
  -- V gets the same oracle-wrapper `(h,p,p⁻¹)` access via `D2SQuery^{gImpl}` as `P~`.
  let ⟨verifierTriple?, verifyQueryLogRaw⟩ ← (simulateQ loggingOracle verifierComp.run).run
  -- De-aborted: on *verifier*-side compilation failure, treat it as a verifier *reject*
  -- (`stmtOut? := none`) rather than aborting the game. `Option StmtOut` is `Inhabited` (`none`),
  -- so this needs no `Inhabited StmtOut`.  The verifier decision remains inside the observable
  -- game output: `none` represents the paper's `b = 0`, rather than aborting the whole game.
  -- (This is the paper's `E_𝒱` asymmetry event, which Claim 5.24 bounds — it is deliberately
  -- NOT a halt, unlike the prover-abort handling in `hybridGame`.)
  let stmtOut? :=
    match verifierTriple? with
    | some ⟨⟨stmtOut?, _⟩, _⟩ => stmtOut?
    | none => none
  let proveQueryLog :=
    filterLogₚ proveQueryLogRaw
  let verifyQueryLog :=
    filterLogₚ verifyQueryLogRaw
  let taggedP := proveQueryLog.map fun e => (SourceTag.prover, e)
  let taggedV := verifyQueryLog.map fun e => (SourceTag.verifier, e)
  return ⟨stmtIn, stmtOut?, nargString, taggedP ++ taggedV⟩

/-- **[CO25, Figure 4]** Common hybrid game skeleton (Figure 4 lines 2–3): run `𝒫̃^{D2SQuery^g}` and
`𝒱^{D2SQuery^g}` exposing only the chosen external verifier message-oracle family, then project
away the auxiliary unit-sampling randomness. Polymorphic over the **inner state type `M`**
that `gImpl` carries beneath `D2SQuery`'s own `StateT (D2SQueryState …)` layer:

- `Hyb_1`: trivial inner state `M := PUnit` (no memo — the fixed table `g` is already
  deterministic per key; pass `StateT.lift ∘ oldGImpl`).
- `Hyb_2` / `Hyb_3` (paper §5.4 D2SAlgo Item 3): `M := D2SAlgoMemo …`. The `tr_i` memo is
  **initialized fresh at the start of the prover run** and **passed forward to the verifier
  run** (same `d2fRaw` pipeline), so a repeated encoded `gᵢ` key reuses the
  cached `ρ̂_i` — paper's "`tr_i` is global to a single run of `D2SAlgo`".

For `M := PUnit`, the threaded state is vacuous and the body collapses to the plain
no-memo skeleton; for `M := D2SAlgoMemo …`, threading realizes the paper's
`𝒫̃^{D2SQuery^{ψ⁻¹∘f∘φ⁻¹}}` (paper Eq. (19) RHS), mirroring `D2FQueryProver` in
`ProverTransform.lean`. -/
def hybridGame [∀ i, DecidableEq (pSpec.Message i)]
    {κ : Type} {verifierMessageSpec : OracleSpec κ} {T_H : Type} {T_P : Type}
    [LawfulTraceNablaImpl T_H T_P StmtIn U] {M : Type} [Inhabited M]
    (gImpl : GImplₚ verifierMessageSpec M) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    AbortComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
    (StmtIn × Option StmtOut × DSFSTypedNARGStringₚ δ ×
      TaggedQueryLog (oSpec + verifierMessageSpec)) := do
  -- D2SQuery wraps gImpl, layering `StateT (D2SQueryState …)` on top. Built once via the
  -- Prover: fresh `D2SQueryState`, fresh inner state `M`. Both post-run states are
  -- threaded into the verifier because the two phases form one logical hybrid execution.
  let proverComp := d2fRaw (T_H := T_H) (T_P := T_P) gImpl P default
  let ⟨proverTriple?, proveQueryLogRaw⟩ ← (simulateQ loggingOracle proverComp.run).run
  -- [CO25, §5.6, proof of Lemma 5.8]: "if `DSQuery` aborts then execution stops and the
  -- query-answer trace is stopped at that point" — on prover abort (a `gImpl`/`D2SQuery` abort)
  -- the game HALTS; the verifier phase does not run.  This is also what makes the paper's Hyb₃
  -- abort-asymmetry event
  -- (`E_𝒱` — "`𝒱^{DSQuery}` aborts but `𝒫̃^{DSQuery}` does not") well-posed: there is no
  -- post-prover-abort verifier run to model.  Symmetric with `basicFiatShamirGame`.
  -- Keep the pair intact so downstream log-removal equations can use its projections.
  let proverTriple ← proverTriple?.getM
  let stmtIn := proverTriple.1.1.1
  let nargString := proverTriple.1.1.2
  let d2sState₁ := proverTriple.1.2
  let memo₁ := proverTriple.2
  hybridGameTail (T_H := T_H) (T_P := T_P) gImpl V stmtIn nargString d2sState₁ memo₁
    proveQueryLogRaw

omit [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Challenge i)] in
omit [VCVCompatible StmtIn] in
/-- **`hybridGame` as a base-monad bind chain**: the prover-phase run, a halt on prover
abort, and the verifier-phase run with its decision retained as an in-band `Option StmtOut`.
Both phases retain their actual ordered logs and share the oracle-wrapper state and memo. -/
lemma hybridGame_run_eq_prover_verifier_bind
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    {M : Type} [Inhabited M]
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    (hybridGame (T_H := T_H) (T_P := T_P) (δ := δ) (StmtOut := StmtOut) gImpl V P).run
      = (simulateQ loggingOracle
            ((d2fRaw (T_H := T_H) (T_P := T_P) gImpl P default).run)).run >>= fun pr =>
        match pr.1 with
        | none => pure none
        | some t =>
          (simulateQ loggingOracle
              ((d2fRawFrom (T_H := T_H) (T_P := T_P) gImpl
                (runForwardVerifierWide δ V t.1.1.1 t.1.1.2) t.1.2 t.2).run)).run >>= fun vr =>
            pure (some (t.1.1.1,
              (match vr.1 with | some x => x.1.1 | none => none), t.1.1.2,
              (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) pr.2).map
                  (fun e => (SourceTag.prover, e))
                ++ (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) vr.2).map
                  (fun e => (SourceTag.verifier, e)))) := by
  unfold hybridGame
  erw [OptionT.run_bind_lift]
  refine bind_congr fun pr => ?_
  obtain ⟨t?, plog⟩ := pr
  rcases t? with _ | t
  · rfl
  · change (hybridGameTail (T_H := T_H) (T_P := T_P) gImpl V t.1.1.1 t.1.1.2
      t.1.2 t.2 plog).run = _
    unfold hybridGameTail
    erw [OptionT.run_bind_lift]
    refine bind_congr fun vr => ?_
    obtain ⟨vt?, vlog⟩ := vr
    rcases vt? with _ | ⟨⟨so?, stv⟩, mm⟩ <;> rfl

/-! ### Distribution wrappers (game → `ProbComp`) -/

/-- **[CO25, Figure 4]** Distribution of a Section 5.8 hybrid game after applying its line-4 trace
map (Figure 4 line 4: `tr := (φ⁻¹,ψ)(tr_𝒫̃ ‖ tr_𝒱)` or `φ⁻¹(…)` or identity). Collapses the hybrid
game output to `BasicFiatShamirGameOutput`, enabling the TV-distance chain of Claims 5.21–5.24.
Polymorphic over the **inner state type `M`** that `gImpl` carries (trivial `PUnit` for `Hyb_1`;
`D2SAlgoMemo …` for the `tr_i` table of `Hyb_2` / `Hyb_3` — see `hybridGame`). -/
def hybridGameDist -- apply traceMap into output of `hybridGame`
    [instSampleable : SampleableType U]
    [∀ i, DecidableEq (pSpec.Message i)]
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    {T_H : Type} {T_P : Type}
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    {M : Type} [Inhabited M]
    {σ : Type}
    (init : ProbComp σ)
    (impl : QueryImpl
      (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT σ ProbComp))
    (gImpl : GImplₚ verifierMessageSpec M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (traceMap : D2STraceTransformₚ verifierMessageSpec) :
    ProbComp (Option <| CanonicalFSOut) := do
  let hybridOutput ←
    (simulateQ impl
      ((hybridGame
        (δ := δ)
        (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U)
        gImpl V P).run)).run' (← init)
  match hybridOutput with
  | none => return none
  | some (⟨stmtIn, stmtOut, nargString, projectedTrace⟩ :
      (StmtIn × Option StmtOut × DSFSTypedNARGStringₚ δ ×
        TaggedQueryLog (oSpec + verifierMessageSpec))) => do
      -- Paper Items 4-6: bridge on-sponge `Vector U δ` salt → FS-std `Salt` via
      -- `SaltCodec.encode = bin` at the hybrid game boundary.
      let π : FSSaltedNARGString pSpec Salt :=
        (SaltCodec.encode (Salt := Salt) nargString.1, nargString.2)
      let outputFS? ←
        runHybridTraceMap
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (Salt := Salt)
          traceMap projectedTrace
      match outputFS? with
      | none => -- NOTE: this is for consistency with `mappedDSFSGameDist`,
        -- even though this branch won't be reached in `Hyb₂, Hyb₃, Hyb₄`
        return some (stmtIn, stmtOut, π, [])
      | some fullTraceFS =>
          return some (stmtIn, stmtOut, π, fullTraceFS)

/-- **[CO25, Lemma 5.1]** Distribution of the basic-FS game (`Hyb_4` right-hand side) under a
concrete oracle implementation (oracle family `𝒟_IP`). Used for `hyb4`. -/
def basicFiatShamirGameDist {σ : Type} (init : ProbComp σ) (impl : QueryImpl (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
    (StateT σ ProbComp)) (V : Verifier oSpec StmtIn StmtOut pSpec) (P : AbortComp (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
    (StmtIn × FSSaltedNARGString pSpec Salt)) : ProbComp (Option <| CanonicalFSOut) := do
  (simulateQ impl (basicFiatShamirGame (V := V) (Salt := Salt) P)).run' (← init)

/-- **[CO25, Lemma 5.1]** Distribution of the DSFS game (`Hyb_0` left-hand side) under a concrete
oracle implementation (oracle family `𝒟_𝔖`). Used via `mappedDSFSGameDist`. -/
def dsfsGameDist {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl (oSpec + duplexSpongeOracle StmtIn U) (StateT σ ProbComp))
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    ProbComp (Option <| DSFSGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
    (StmtOut := StmtOut) (pSpec := pSpec) (U := U) (δ := δ)) := do
  (simulateQ impl (dsfsGame (V := V) P)).run' (← init)

/-- **[CO25, Lemma 5.1]** Left experiment (`Hyb₀`): run DSFS, encode its salt into the
single-salt FS representation, and translate the tagged log by `D2STrace`.
Returns the statement, optional verifier output, NARG string and translated log.
A failed translation substitutes the empty log without changing the verifier output. -/
def mappedDSFSGameDist [instSampleable : SampleableType U]
    {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl (oSpec + duplexSpongeOracle StmtIn U) (StateT σ ProbComp))
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (traceMap : D2STraceTransformₚ (duplexSpongeOracle StmtIn U)) :
    ProbComp (Option <| CanonicalFSOut) := do
  let outputDS ← dsfsGameDist
    (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec)
    (U := U) init impl V P
  match outputDS with
  | none => return none
  | some ⟨stmtIn, stmtOut, nargString, fullTraceDS⟩ => do
      -- Paper Items 4-6: bridge on-sponge `Vector U δ` salt → FS-std `Salt` via
      -- `SaltCodec.encode = bin` at the DS→FS boundary on the LHS experiment.
      let π : FSSaltedNARGString pSpec Salt :=
        (SaltCodec.encode (Salt := Salt) nargString.1, nargString.2)
      let outputFS? ←
        runHybridTraceMap
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          traceMap fullTraceDS
      match outputFS? with
      -- Trace-synthesis abort (a sponge bad event) is a distinguished bad-trace value, NOT a
      -- suppressed acceptance: the verifier's `(𝕩, stmtOut)` decision survives. Matches CO25
      -- Hyb₀, where a `tr = ⊥` bad event keeps the acceptance bit `b`; the abort then lives only
      -- in the trace component, inside `tvDist(Hyb₀, Hyb₄) ≤ η★` (Claims 5.21–5.24), rather than
      -- wrongly zeroing the soundness event.
      | none => return some (stmtIn, stmtOut, π, [])
      | some fullTraceFS => return some (stmtIn, stmtOut, π, fullTraceFS)

end SecurityGames

local notation "filterLogₚ" => filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U)
local notation "CanonicalFSOut" => BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
  (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)
local notation "hybVMsgImplFS" => hybVerifierMessageImpl (oSpec := oSpec) (U := U)
  (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec)
local notation "hybVMsgImplE" => hybVerifierMessageImpl (oSpec := oSpec) (U := U)
  (verifierMessageSpec := eSpec (U := U) StmtIn pSpec δ)
section KeyLemma

open scoped NNReal

/-! ### Numerical bounds: `θ★`, `CodecBias`, `η★`, per-claim bounds -/

/-- **[CO25, Lemma 5.1, Eq. (6)]** `θ★(t) := t_p` — permutation query budget of `𝒫̃`,
used as the query-bound multiplier in `η★`. ArkLib does not state the paper's running-time
bound. -/
def θStar (_tₕ tₚ _tₚᵢ : ℕ) : ℕ := tₚ

/-- **[CO25, Definition 4.1]** Per-round codec bias profile `i ↦ ε_{cdc,i}(λ,n)`.
Parameters `(λ, n)` are suppressed (assumed fixed by the ambient instantiation); `CodecBias`
carries only the per-round values `ε_{cdc,i}` used in Claims 5.22 and the `η★` formula. -/
abbrev CodecBias :=
  pSpec.ChallengeIdx → ℝ≥0

/-- **[CO25, Claims 5.21 and 5.24]** Collision estimate of the first and last hybrid hops:
`Q² / |Σ|^c`, where `Q = t_h + t_p + t_{p⁻¹} + L + 1`.
Here `Σ = U`, `c` is the capacity, and `L` counts salt and protocol rate blocks;
the extra `1` accounts for the verifier's initial hash query. -/
def quadraticHybridBound (U : Type) [SpongeSize U] [Fintype U]
    (tₕ tₚ tₚᵢ L : ℕ) : ℝ :=
  (tₕ + tₚ + tₚᵢ + (L + 1) : ℕ) ^ 2 / (Fintype.card U : ℝ) ^ (SpongeSize.C U)

/-- The main-lemma error at separate hash, permutation, and inverse-permutation
budgets: `3 Q² / |Σ|^c + t_p · max_i ε_i + ∑_i ε_i`, where
`Q = t_h + t_p + t_{p⁻¹} + L + 1` and `L = L_totalRateBlocks` includes salt absorption.
Each nonzero hybrid hop contributes one quadratic term over the complete execution;
the codec hop also admits the sharper `hyb1Hyb2Envelope`. -/
def ηStar (U : Type) [SpongeSize U] [Fintype U]
    (tₕ tₚ tₚᵢ L : ℕ) (εcodec : CodecBias (pSpec := pSpec)) : ℝ :=
  3 * quadraticHybridBound U tₕ tₚ tₚᵢ L
    + (θStar tₕ tₚ tₚᵢ : ℝ) * iSup (fun i => (εcodec i : ℝ))
    + ∑ i, (εcodec i : ℝ)

/-- The soundness and knowledge-soundness reduction loss for one combined malicious-prover
query budget `t`. The honest-verifier work `L` includes salt absorption; the collision budget
is `t + L + 1`:
`η★_total(t,L) = 3(t + L + 1)² / |Σ|^c + t · maxᵢ εᵢ + ∑ᵢ εᵢ`.
Here `Σ = U`, `c` is the capacity, and `εᵢ` is the decoder bias at verifier position `i`.
This bounds `ηStar` and is not an additional error to add to it. -/
def _root_.DuplexSpongeFS.ηStarTotal (U : Type) [SpongeSize U] [Fintype U]
    (t L : ℕ) (εcodec : CodecBias (pSpec := pSpec)) : ℝ :=
  3 * (t + (L + 1) : ℕ) ^ 2 / (Fintype.card U : ℝ) ^ (SpongeSize.C U)
    + (t : ℝ) * iSup (fun i => (εcodec i : ℝ))
    + ∑ i, (εcodec i : ℝ)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Reducing the honest block budget cannot increase the Section 6 error. -/
theorem _root_.DuplexSpongeFS.ηStarTotal_mono (U : Type) [SpongeSize U] [Fintype U]
    (t : ℕ) (εcodec : CodecBias (pSpec := pSpec)) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    DuplexSpongeFS.ηStarTotal U t L₁ εcodec ≤ DuplexSpongeFS.ηStarTotal U t L₂ εcodec := by
  unfold DuplexSpongeFS.ηStarTotal
  gcongr

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- The main-lemma error is bounded by the combined-budget error for every allocation
of oracle-family budgets within `t`. -/
lemma _root_.DuplexSpongeFS.etaStar_le_etaStarTotal
    (U : Type) [SpongeSize U] [Fintype U]
    (tₕ tₚ tₚᵢ L t : ℕ) (εcodec : CodecBias (pSpec := pSpec))
    (hTotal : tₕ + tₚ + tₚᵢ ≤ t) :
    ηStar U tₕ tₚ tₚᵢ L εcodec ≤ DuplexSpongeFS.ηStarTotal U t L εcodec := by
  have hq : (tₕ + tₚ + tₚᵢ + (L + 1) : ℕ) ≤ t + (L + 1) := by omega
  have hp : tₚ ≤ t := by omega
  have he : 0 ≤ iSup (fun i => (εcodec i : ℝ)) :=
    Real.iSup_nonneg fun _ => NNReal.zero_le_coe
  unfold ηStar quadraticHybridBound θStar DuplexSpongeFS.ηStarTotal
  rw [← mul_div_assoc]
  gcongr

/-- Weaker closed form `(7·T² − 3·T) / (2·|Σ|^c)` of the first-hop collision estimate, where
`T = t_h + 1 + t_p + L + t_{p⁻¹}`; it is at least `quadraticHybridBound`. -/
def hyb0Hyb1Bound (U : Type) [SpongeSize U] [Fintype U] (tₕ tₚ tₚᵢ L : ℕ) : ℝ :=
  let tShift : ℝ := (tₕ + 1 + tₚ + L + tₚᵢ : ℕ)
  (7 * tShift ^ 2 - 3 * tShift) / (2 * ((Fintype.card U : ℕ) : ℝ) ^ (SpongeSize.C U))

/-- **[CO25, Claim 5.22]** Codec cost when the verifier makes at most one fresh query per round:
`θ★(t_h, t_p, t_{p⁻¹}) · max_i ε_{cdc,i} + ∑_i ε_{cdc,i}`.

**ε-convention.** `Codec.decodingBias i` directly bounds VCVio total variation, so this
cost uses the paper's convention with no conversion factor. It is not an unconditional
statistical-distance bound; use `hyb1Hyb2Envelope` for the full hybrid comparison
(`Hyb1Hyb2Distance.lean`). -/
def hyb1Hyb2Bound (tₕ tₚ tₚᵢ : ℕ) (εcodec : CodecBias (pSpec := pSpec)) : ℝ :=
  (θStar tₕ tₚ tₚᵢ : ℝ) * iSup (fun i => (εcodec i : ℝ))
    + ∑ i, (εcodec i : ℝ)

/-- **[CO25, Claim 5.22]** Third term of the Claim 5.22 minimum: the per-round codec estimate
`hyb1Hyb2Bound` plus the complete-execution bad-event charge
`(t_h + 1 + t_p + L + t_{p⁻¹})² / |Σ|^c`. -/
def hyb1Hyb2GlobalBound (U : Type) [SpongeSize U] [Fintype U]
    (tₕ tₚ tₚᵢ L : ℕ) (εcodec : CodecBias (pSpec := pSpec)) : ℝ :=
  hyb1Hyb2Bound tₕ tₚ tₚᵢ εcodec +
    (tₕ + 1 + tₚ + L + tₚᵢ : ℝ) ^ 2 / (Fintype.card U : ℝ) ^ (SpongeSize.C U)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  [DecidableEq U] in
omit [SpongeUnit U] in
/-- Supporting lemma for **[CO25, Lemma 5.1]**. The numerical identity used by the four-hop proof of
Lemma 5.1. -/
lemma hybridBounds_sum_eq_etaStar (decoderBias : Codec.DecoderBias codec)
    (tₕ tₚ tₚᵢ L : ℕ) :
    quadraticHybridBound U tₕ tₚ tₚᵢ L
      + hyb1Hyb2GlobalBound U tₕ tₚ tₚᵢ L (εcodec := decoderBias.bound)
      + 0 + quadraticHybridBound U tₕ tₚ tₚᵢ L
      = ηStar U tₕ tₚ tₚᵢ L (εcodec := decoderBias.bound) := by
  simp only [quadraticHybridBound, hyb1Hyb2GlobalBound,
    hyb1Hyb2Bound, ηStar, θStar]
  push_cast
  ring

/-- **[CO25, Claim 5.22]** Pointwise minimum of the three proved estimates; no optimality claim is
made. -/
def hyb1Hyb2Envelope (U : Type) [SpongeSize U] [Fintype U]
    (tₕ tₚ tₚᵢ L : ℕ) (εcodec : CodecBias (pSpec := pSpec)) : ℝ :=
  min 1 (min (((tₚ + L : ℕ) : ℝ) * iSup (fun i => (εcodec i : ℝ)))
    (hyb1Hyb2GlobalBound U tₕ tₚ tₚᵢ L εcodec))

/-- Weaker whole-experiment bound `(7Q² - 3Q)/(2|Σ|^c)` for the last hop, where
`Q = tₕ + tₚ + tₚᵢ + 1 + L`. Retained for compatibility;
`hyb3_hyb4_indistinguishability_quadratic` proves the Claim 5.24 bound `quadraticHybridBound`. -/
def hyb3Hyb4GlobalBound (U : Type) [SpongeSize U] [Fintype U]
    (tₕ tₚ tₚᵢ L : ℕ) : ℝ :=
  hyb0Hyb1Bound U tₕ tₚ tₚᵢ L

/-! ### Query-bound predicate for the malicious argument prover
(used by Claims 5.21–5.24 / Lemma 5.1) -/

/-- DS hash queries in the combined Lemma 5.1 prover surface. -/
def isProverHashQuery :
    (oSpec + duplexSpongeOracle StmtIn U).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

/-- DS permutation queries in the combined Lemma 5.1 prover surface. -/
def isProverPermQuery :
    (oSpec + duplexSpongeOracle StmtIn U).Domain → Prop
  | .inr (.inr (.inl _)) => True
  | _ => False

/-- DS inverse-permutation queries in the combined Lemma 5.1 prover surface. -/
def isProverPermInvQuery :
    (oSpec + duplexSpongeOracle StmtIn U).Domain → Prop
  | .inr (.inr (.inr _)) => True
  | _ => False

/-- **[CO25, Lemma 5.1]** Query-bound predicate for the malicious argument prover `𝒫̃`.
`t_h`, `t_p`, and `t_{p⁻¹}` are aggregate bounds for the hash, permutation, and
inverse-permutation oracle families.  The ambient `oSpec` handler is unconstrained: CO25's
statement contains no ambient-oracle query budget. -/
abbrev IsProverQueryBound (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (tₕ tₚ tₚᵢ : ℕ) : Prop := by
  classical
  exact OracleComp.IsQueryBoundP maliciousProver
      (isProverHashQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) tₕ ∧
    OracleComp.IsQueryBoundP maliciousProver
      (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) tₚ ∧
    OracleComp.IsQueryBoundP maliciousProver
      (isProverPermInvQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) tₚᵢ

/-! ### Numbered hybrid distributions

`hyb0` through `hyb4` are the common-output distributions compared by the four adjacent
indistinguishability theorems. Their coupling proofs live in the corresponding comparison
modules, downstream of these definitions. -/

/-- **[CO25, Figure 4]** `Hyb_0` left-experiment distribution sampled via state-based evaluation
(`simulateQ` with `StateT`): ambient `oSpec` answered by caller-supplied `oSpecImpl`,
duplex-sponge oracle `(h, p, p⁻¹) ← 𝒟_𝔖(λ,n)` [CO25, Def. 4.3] sampled eagerly via
`DuplexSpongeOracleFamily.sample`. Line-4 trace map = D2STrace = `(φ⁻¹, ψ) ∘ StdTrace`.
Samples `(h, p)` eagerly at game start rather than via a lazy random-oracle cache for `h`. -/
def hyb0
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) -- (x, π)
    (traceMap : D2STraceTransformₚ (duplexSpongeOracle StmtIn U)) :
    ProbComp (Option <| CanonicalFSOut) :=
  mappedDSFSGameDist (instSampleable := (SampleableType.ofFintype _))
    (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
    (pSpec := pSpec) (U := U) (Salt := Salt)
    (init := hyb0Init (StmtIn := StmtIn) (U := U))
    (impl := hyb0Impl (oSpec := oSpec) (StmtIn := StmtIn) (U := U) oSpecImpl)
    V maliciousProver (traceMap := traceMap)

/-- **[CO25, Figure 4]** `Hyb_1` distribution sampled via state-based evaluation
(`simulateQ` with `StateT`): ambient `oSpec` answered by caller-supplied `oSpecImpl`,
encoded verifier message oracle
`g := (g_i)_{i ∈ [k]} ← 𝒟_Σ(λ,n)` [CO25, Eq. (18)] sampled eagerly via
`D_Sigma.sample`, auxiliary `(Unit →ₒ U)` and `unifSpec` slots handled
inline (fresh per call).

Line-4 trace map is `(φ⁻¹, ψ)(tr_𝒫̃ ‖ tr_𝒱)` (`hyb1TraceTranslation`). -/
def hyb1 {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (oSpecImpl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) :
    ProbComp (Option <| CanonicalFSOut) := by
  let verifierMessageSpec := gSpec (U := U) StmtIn pSpec δ -- implemented via using `g ← D_g`
  let sampleChallenge := D_Sigma.sample
    (instSampleable := instSampleableTypeEncodedVerifierMessageOracle) (U := U) StmtIn pSpec δ
  -- `Hyb_1` `gᵢ`-realization: forward each `gSpec` query straight into the encoded verifier message
  -- oracle exposed by `verifierMessageSpec`.  No `ψᵢ⁻¹` step is needed since `verifierMessageSpec`
  -- already returns the encoded `ρ̂ᵢ ∈ Σ^{ℓ_V(i)}`.  Trivial inner state `M := PUnit` —
  -- `StateT.lift` adds the vacuous `StateT PUnit` layer required by the unified
  -- `hybridGameDist` skeleton (paper's `tr_i` memo collapses to `()` here).
  let gImpl : GImplₚ verifierMessageSpec PUnit :=
    ⟨fun q =>
      StateT.lift <|
        OptionT.lift <|
          (show OracleComp
              (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
              (Vector U (verifierMessageSize (pSpec := pSpec) q.1)) from
            query
              (spec := D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
              (.inl q))⟩
  exact
    hybridGameDist (instSampleable := (SampleableType.ofFintype _))
      (δ := δ) (Salt := Salt)
      (T_H := T_H) (T_P := T_P)
      (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
      (pSpec := pSpec) (U := U)
      (init := sampleChallenge)
      (impl := hybVerifierMessageImpl (instSampleable := (SampleableType.ofFintype _))
        (oSpec := oSpec) (U := U) (verifierMessageSpec := verifierMessageSpec) oSpecImpl)
      (gImpl := gImpl) V maliciousProver
      (hyb1TraceTranslation
        (δ := δ) (Salt := Salt)
        (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))

/-! The first-hop bounds are proved in `Hyb0Hyb1Distance.lean`, downstream of these games. -/

/-- **[CO25, §5.8]** Memoized encoded replies for `Hyb₂`.
For a round key `(i, x, τ, α̂₁, …, α̂ₘ)`, query `eᵢ` on every invocation, including
memo hits, so each call is logged. On a miss, sample a uniform preimage
`ρ̂ᵢ ∈ Decᵢ⁻¹(eᵢ(x, τ, α̂₁, …, α̂ₘ))` and store it; on a hit, return the stored preimage.

The memo persists from prover to verifier. This makes repeated replies consistent with
`Hyb₁`'s fixed function table while retaining the query log needed by the comparison. -/
def hyb2GImpl : GImplₚ (eSpec (U := U) StmtIn pSpec δ) (D2SAlgoMemo StmtIn U δ Salt pSpec) :=
  let verifierMessageSpec := eSpec (U := U) StmtIn pSpec δ
  ⟨fun q =>
    let roundIdx : pSpec.ChallengeIdx := q.1
    let stmt : StmtIn := q.2.1
    let salt : Vector U δ := q.2.2.1
    let encodedProverMessages : pSpec.EncodedProverMessagesBefore U roundIdx.1.castSucc := q.2.2.2
    -- Paper Item 3c — binarize `τ̂ := bin(τ) ∈ Salt` once before memo lookup/insert.
    let encodedSalt : Salt := SaltCodec.encode (U := U) (δ := δ) (Salt := Salt) salt
    -- (always) query `e` at the encoded key — one logged verifier message entry per `gᵢ`-call.
    let queryE :
        OptionT (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec))
          (pSpec.Challenge roundIdx) :=
      OptionT.lift <|
        (show OracleComp
            (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
            (pSpec.Challenge roundIdx) from
          query
            (spec := D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
            (.inl q))
    do
      let memo ← get
      match lookupD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ) (Salt := Salt)
          (pSpec := pSpec) memo roundIdx stmt encodedSalt encodedProverMessages with
      | some response => do
          -- Item 3 cache hit: still query `e` (fixed table; answer discarded — see above),
          -- return stored `ρ̂ᵢ`, leave the memo untouched.
          let _ ← queryE
          pure response
      | none => do
          -- Item 3 cache miss: query `e`, apply `ψᵢ⁻¹` on the answer `ρᵢ` to get `ρ̂ᵢ`,
          -- then insert `(key ↦ ρ̂ᵢ)`.
          let verifierMessage ← queryE
          let response ←
            (OptionT.lift <|
              uniformDeserializePreimage
                (pSpec := pSpec) (U := U)
                (verifierMessageSpec := verifierMessageSpec) verifierMessage :
              OptionT (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec))
                (Vector U (verifierMessageSize (pSpec := pSpec) roundIdx)))
          modify (fun m =>
            insertD2SAlgoMemo
              (StmtIn := StmtIn) (U := U) (δ := δ) (Salt := Salt) (pSpec := pSpec) m
              { roundIdx := roundIdx, stmt := stmt, salt := encodedSalt,
                encodedProverMessages := encodedProverMessages, response := response })
          pure response⟩

/-- **[CO25, Figure 4]** `Hyb_2` distribution sampled via state-based evaluation
(`simulateQ` with `StateT`): ambient `oSpec` answered by caller-supplied `oSpecImpl`,
decoded verifier message oracle
`e := (e_i)_{i ∈ [k]}` [CO25, Eq. (55)] sampled eagerly via `D_e.sample`,
auxiliary slots inline. The `gᵢ`-realization is the named `hyb2GImpl` and carries the
[CO25, §5.4, D2SAlgo Item 3] `tr_i`
memo (`M := D2SAlgoMemo …`, threaded prover→verifier by `hybridGame`) with the same
hit/miss query-and-log convention as `Hyb_3`'s `d2sCodecBridgeImplMemo`: repeat keys answer
deterministically from the memo while still logging one `e`-entry per call. Line-4 trace map
is `φ⁻¹(tr_𝒫̃ ‖ tr_𝒱)` (`hyb2TraceTranslation`). -/
def hyb2 {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (oSpecImpl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) :
    ProbComp (Option <| CanonicalFSOut) := by
  let verifierMessageSpec := eSpec (U := U) StmtIn pSpec δ
  let sampleChallenge := D_e.sample
    (instSampleable := instSampleableTypeDecodedVerifierMessageOracle) (U := U) StmtIn pSpec δ
  -- `Hyb_2` `gᵢ`-realization (memoized — [CO25, §5.4, D2SAlgo Item 3]).  See `hyb2GImpl`'s
  -- docstring for the full memo/logging discipline: the hit/miss query-and-log convention,
  -- the D2SAlgo Steps 1–2 citation, and why the memo is required.
  let gImpl := hyb2GImpl (Salt := Salt) (StmtIn := StmtIn) (U := U)
    (pSpec := pSpec) (δ := δ)
  exact
    hybridGameDist (instSampleable := (SampleableType.ofFintype _))
      (δ := δ) (Salt := Salt)
      (T_H := T_H) (T_P := T_P)
      (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
      (pSpec := pSpec) (U := U)
      (init := sampleChallenge)
      (impl := hybVerifierMessageImpl (instSampleable := (SampleableType.ofFintype _))
        (oSpec := oSpec) (U := U) (verifierMessageSpec := verifierMessageSpec) oSpecImpl)
      gImpl V maliciousProver
      (hyb2TraceTranslationₚ)

/-! `hyb1_hyb2_indistinguishability` is proved in `Hyb1Hyb2Distance.lean` with
`hyb1Hyb2Envelope` for the
state-threaded implementation. The paper-exact codec expression is retained as
`hyb1Hyb2Bound`, but is not the unconditional public estimate. The proof chain
builds on this file, so the theorem lives downstream. -/

/-- **[CO25, Figure 4]** `Hyb_3` distribution sampled via state-based evaluation
(`simulateQ` with `StateT`): ambient `oSpec` answered by caller-supplied `oSpecImpl`,
salted Fiat–Shamir oracle
`f := (f_i)_{i ∈ [k]} ← 𝒟_IP(λ,n)` [CO25, Eq. (57)] sampled eagerly via
`D_IP_salted.sample`, auxiliary slots inline. Line-4 trace map is identity
(`hyb3TraceTranslation`). -/
def hyb3 {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
    (oSpecImpl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) :
    ProbComp (Option <| CanonicalFSOut) := by
  let verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec
  let sampleChallenge :=
    DIPSalted (pSpec := pSpec)
  -- `Hyb_3` `gᵢ`-realization [CO25, Eq. (19)]: `φ⁻¹` parse encoded prefix → query salted
  -- `fᵢ` oracle (keyed at `StmtIn × Salt`, with the on-sponge `Vector U δ` salt
  -- bridged via `SaltCodec.encode = bin`) → `ψᵢ⁻¹` uniform preimage.  The `OptionT`
  -- abort layer carries `φ⁻¹` parse failure (⊥ on malformed encoded-message prefixes).
  -- [CO25, §5.4, D2SAlgo Item 3] — paper's `𝒫̃^{D2SQuery^{ψ⁻¹∘f∘φ⁻¹}}` threads a `tr_i` memo
  -- (`d2sCodecBridgeImplMemo`) so repeated encoded `gᵢ` keys reuse the cached `ρ̂_i`; the
  -- unified `hybridGameDist` instantiated at `M := D2SAlgoMemo …` shares that memo between
  -- prover and verifier within one game run (Item 3: `tr_i` is global to a single run of
  -- `D2SAlgo`).
  let gImpl := CodecBridgeMemo
  exact
    hybridGameDist (instSampleable := (SampleableType.ofFintype _))
      (δ := δ) (Salt := Salt)
      (T_H := T_H) (T_P := T_P)
      (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
      (pSpec := pSpec) (U := U)
      (init := sampleChallenge)
      (impl := hybVerifierMessageImpl (instSampleable := (SampleableType.ofFintype _))
        (oSpec := oSpec) (U := U) (verifierMessageSpec := verifierMessageSpec) oSpecImpl)
      gImpl V maliciousProver
      (traceMap := hyb3TraceTranslation (Salt := Salt) (oSpec := oSpec)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U))

/-- **[CO25, Figure 4]** `Hyb₄` samples the same single-salt functions
`f = (fᵢ) ← 𝒟_IP` as `Hyb₃`. With the canonical transform, both run the malicious prover
through the same memoized `D2SQuery` simulation. `d2sAlgo` then maps the salt by
`SaltCodec.encode`, giving the common output representation.

The verifier changes: `Hyb₃` reconstructs the sponge transcript through the inherited
wrapper state, whereas `Hyb₄` queries `fᵢ` directly on the statement, encoded salt and
prover-message prefix. Ambient queries use the fixed handler `oSpecImpl`.

The comparison proof charges failed reconstruction on the combined prover/verifier trace;
it does not identify the distance with the paper's verifier-only failure probability. -/
def hyb4 (oSpecImpl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)
    (d2sAlgoTransform : D2SAlgoTransform (δ := δ)
    (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (Salt := Salt)) :
    ProbComp (Option <| CanonicalFSOut) :=
  let verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec
  let sampleChallenge :=
    DIPSalted (pSpec := pSpec)
  basicFiatShamirGameDist
    (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
    (pSpec := pSpec) (Salt := Salt)
    (init := sampleChallenge)
    (impl := hybVerifierMessageImpl (instSampleable := (SampleableType.ofFintype _))
      (oSpec := oSpec) (U := U) (verifierMessageSpec := verifierMessageSpec) oSpecImpl)
    V (d2sAlgoTransform maliciousProver)

/-! ### Query-bound interface for the transformed prover -/

/-- Basic-FS verifier message queries made by `D2SAlgo`; ambient queries and its private sampling
oracles are deliberately excluded. -/
def isD2SAlgoVerifierMessageQuery :
    (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec)).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

/-- **[CO25, Lemma 5.1]** The `θ★` query bound for the transformed prover. This counts precisely the
basic-FS verifier message-oracle calls; `oSpec` and D2SAlgo's private sampling oracles are not
adversary queries in the target FS security game. -/
abbrev IsD2SAlgoVerifierMessageQueryBound
    (prover : AbortComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec)) (StmtIn × FSSaltedNARGString pSpec Salt))
    (t : ℕ) : Prop := by
  classical
  exact OracleComp.IsQueryBoundP prover
    (isD2SAlgoVerifierMessageQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
      (Salt := Salt) (pSpec := pSpec)) t

/-! ### Global-bad variant of [CO25, Claim 5.24]

The public `hyb3_hyb4_indistinguishability` lives in `KeyLemma/Hyb3Hyb4.lean` and targets
`hyb3Hyb4GlobalBound`. It follows from the proved
`hyb3_hyb4_indistinguishability_quadratic`, which bounds
the inherited-state games by `quadraticHybridBound`. -/

end KeyLemma

end DuplexSpongeFS.KeyLemma
