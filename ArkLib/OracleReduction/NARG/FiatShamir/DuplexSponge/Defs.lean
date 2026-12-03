/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Devon Tuma
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.Codec
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Sponge
public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Construction
public import ArkLib.OracleReduction.Security.OracleSampling
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Duplex-sponge Fiat–Shamir oracle and payload interfaces

This module describes the ideal hash and permutation oracles and the proof payload.
The prover and verifier are defined in `Construction.lean`.

## Main definitions

* `OracleSpec.duplexSpongeOracle` and `OracleSpec.duplexSpongeForwardOracle` specify the full
  public oracle and the verifier's restricted oracle.
* `OracleSpec.DuplexSpongeOracleFamily.sample` samples the ideal public oracle once.
  `OracleSpec.DuplexSpongeOracleFamily.sampleWithState` pairs it with an independent
  ambient initialization.
* `OracleSpec.DuplexSpongeOracleFamily.realizationAnswer` interprets a fixed realization.
  `OracleSpec.DuplexSpongeOracleFamily.withStatefulOracle` combines it with the ambient
  stateful handler.
* `DSFSTypedNARGString` pairs the salt with the prover messages, and `DSFSNARGString` is its byte
  representation. The prover and verifier algorithms are in `Construction.lean`.

## Main results

* `OracleSpec.DuplexSpongeOracleFamily.answer_run` gives the answer to each query and preserves
  the sampled realization.
-/

@[expose] public section

namespace OracleSpec

/-- **[CO25, Definition 4.2]** The oracle specification for duplex-sponge Fiat–Shamir
(Construction 4.3). Its distribution is the paper's `𝒟_𝔖`. It provides three query
families `(h, p, p⁻¹)`, where:
- `h : StartType → Vector U (SpongeSize.C U)` is the random function on statements
- `p : Vector U (SpongeSize.N U) → Vector U (SpongeSize.N U)`
is the forward direction of the random permutation
- `p⁻¹ : Vector U (SpongeSize.N U) → Vector U (SpongeSize.N U)`
is the backward direction of the random permutation
-/
@[reducible]
def duplexSpongeOracle (StartType : Type) (U : Type) [SpongeSize U] :
    OracleSpec (StartType ⊕ CanonicalSpongeState U ⊕ CanonicalSpongeState U) :=
  (StartType →ₒ Vector U (SpongeSize.C U)) + permutationOracle (CanonicalSpongeState U)

/-- One query and answer in the duplex-sponge oracle trace. -/
abbrev duplexSpongeTraceEntry {StartType U : Type} [SpongeSize U] :=
  Sigma (duplexSpongeOracle StartType U)

/-- The hash query index in a duplex-sponge trace. -/
@[match_pattern, reducible]
def dsHashQuery {StartType U : Type} [SpongeSize U] (stmt : StartType) :
    (duplexSpongeOracle StartType U).Domain :=
  .inl stmt

/-- The forward permutation query index in a duplex-sponge trace. -/
@[match_pattern, reducible]
def dsPermQuery {StartType U : Type} [SpongeSize U]
    (stateIn : CanonicalSpongeState U) : (duplexSpongeOracle StartType U).Domain :=
  .inr (.inl stateIn)

/-- The inverse permutation query index in a duplex-sponge trace. -/
@[match_pattern, reducible]
def dsPermInvQuery {StartType U : Type} [SpongeSize U]
    (stateOut : CanonicalSpongeState U) : (duplexSpongeOracle StartType U).Domain :=
  .inr (.inr stateOut)

/-- **[CO25, Definition 4.2]** Forward-only sub-spec of `duplexSpongeOracle`: only `h` and
the permutation slot `p` are exposed. The backward slot `p⁻¹` is omitted.

This encodes the oracle access of the honest verifier in Construction 4.3, invoked as
`𝒱^{h,p}` in Hyb₀, line 3 of Figure 4. It is used by `deriveTranscriptDSFS` and
`Verifier.duplexSpongeFiatShamirForward`. The protocol compiler lifts the verifier into the full
`duplexSpongeOracle` so the prover and verifier share one oracle specification.
-/
@[reducible]
def duplexSpongeForwardOracle (StartType : Type) (U : Type) [SpongeSize U] :
    OracleSpec (StartType ⊕ CanonicalSpongeState U) :=
  (StartType →ₒ Vector U (SpongeSize.C U)) + forwardPermutationOracle (CanonicalSpongeState U)

section OracleDistribution

/-- One sampled realization of the DSFS ideal oracle distribution `𝒟_𝔖`:
a random function `h : StartType → Σ^c` and a random permutation `p : Σ^{r+c} → Σ^{r+c}`.
The inverse oracle `p⁻¹` is *derived* as `p.symm`, not sampled — the bijection invariant
`p ∘ p⁻¹ = id` holds by construction since the carrier is `Equiv.Perm`. -/
abbrev DuplexSpongeOracleFamily (StartType : Type) (U : Type) [SpongeSize U] :=
  (QueryImpl (StartType →ₒ Vector U (SpongeSize.C U)) Id) ×
    Equiv.Perm (CanonicalSpongeState U)

/-- Deterministic answers from one sampled hash and permutation. -/
@[simps]
def DuplexSpongeOracleFamily.realizationAnswer {StartType U : Type} [SpongeSize U]
    (realization : DuplexSpongeOracleFamily StartType U) :
    QueryImpl (duplexSpongeOracle StartType U) Id where
  toFun
  | .inl q => realization.1 q
  | .inr (.inl q) => realization.2 q
  | .inr (.inr q) => realization.2.symm q

/-- **[CO25, Definition 4.2]** Interpret one sampled `𝒟_𝔖` realization as the concrete `(h, p, p⁻¹)`
query implementation. -/
@[simps]
def duplexSpongeOracleQueryImpl
    {StartType U : Type} [SpongeSize U]
    (realization : DuplexSpongeOracleFamily StartType U) :
    QueryImpl (duplexSpongeOracle StartType U) ProbComp where
  toFun q := pure (DuplexSpongeOracleFamily.realizationAnswer realization q)

/-- **[CO25, Definition 4.2]** Answer using the initially sampled pair `(h, p) ← 𝒟_𝔖` throughout the
experiment. Hash queries use `h`, forward queries use `p`, and inverse queries use `p.symm`. The
pair is read but never modified: this handler does not sample a new oracle. -/
def DuplexSpongeOracleFamily.answer {StartType U : Type} [SpongeSize U] :
    QueryImpl (duplexSpongeOracle StartType U)
      (StateT (DuplexSpongeOracleFamily StartType U) ProbComp) where
  toFun q := do
    let realization ← get
    StateT.lift (duplexSpongeOracleQueryImpl realization q)

/-- **[CO25, Construction 4.3]** Oracle implementation with stateless ambient queries.
The sampled sponge realization is shared and unchanged throughout the execution. -/
@[simps]
def DuplexSpongeOracleFamily.withOracle {ι : Type} {oSpec : OracleSpec ι} {StartType U : Type}
    [SpongeSize U] (oSpecImpl : QueryImpl oSpec ProbComp) :
    QueryImpl (oSpec + duplexSpongeOracle StartType U)
      (StateT (DuplexSpongeOracleFamily StartType U) ProbComp) where
  toFun
  | .inl q => StateT.lift (oSpecImpl q)
  | .inr q => DuplexSpongeOracleFamily.answer q

/-- Interpret the ambient oracles statefully and keep the public sponge realization fixed. -/
@[simps]
def DuplexSpongeOracleFamily.withStatefulOracle {ι σ StmtIn U : Type} {oSpec : OracleSpec ι}
    [SpongeSize U] (impl : QueryImpl oSpec (StateT σ ProbComp)) :
    QueryImpl (oSpec + duplexSpongeOracle StmtIn U)
      (StateT (σ × DuplexSpongeOracleFamily StmtIn U) ProbComp) where
  toFun
  | .inl q => StateT.mk fun (s, realization) =>
      (fun x => (x.1, x.2, realization)) <$> (impl q).run s
  | .inr q => StateT.mk fun (s, realization) =>
      pure (DuplexSpongeOracleFamily.realizationAnswer realization q, (s, realization))

/-- **[CO25, Definition 4.2]** Fixed-oracle contract: every query returns the prescribed
deterministic answer together with the unchanged realization. In particular there is no per-query
resampling or failure. This equation applies to every realization, irrespective of the distribution
used to sample it. -/
@[simp]
theorem DuplexSpongeOracleFamily.answer_run {StartType U : Type} [SpongeSize U]
    (realization : DuplexSpongeOracleFamily StartType U)
    (q : (duplexSpongeOracle StartType U).Domain) :
    (DuplexSpongeOracleFamily.answer q).run realization =
      match q with
      | Sum.inl x => pure (realization.1 x, realization)
      | Sum.inr (Sum.inl s) => pure (realization.2 s, realization)
      | Sum.inr (Sum.inr s) => pure (realization.2.symm s, realization) := by
  rcases q with x | s | s <;>
    simp [DuplexSpongeOracleFamily.answer, DuplexSpongeOracleFamily.realizationAnswer]

/-- `CanonicalSpongeState U = Vector U (SpongeSize.N U)` is `VCVCompatible` whenever `U` is.
Needed so `VCVCompatible U` implies `SampleableType (Equiv.Perm (CanonicalSpongeState U))`. -/
instance instVCVCompatibleCanonicalSpongeState
    {U : Type} [SpongeSize U] [VCVCompatible U] :
    VCVCompatible (CanonicalSpongeState U) :=
  (inferInstance : VCVCompatible (Vector U (SpongeSize.N U)))

/-- **[CO25, Definition 4.2]** Uniform random-function distribution for the `h` component of
`𝒟_𝔖`. -/
noncomputable def duplexSpongeHashOracleDistribution (StartType U : Type) [SpongeSize U]
    [VCVCompatible StartType] [VCVCompatible U] :
    (ProbComp (QueryImpl (StartType →ₒ Vector U (SpongeSize.C U)) Id)) :=
  QueryImpl.mk <$> uniformSample _
    (h := SampleableType.piOfFintype fun _ : StartType => Vector U (SpongeSize.C U))

/-- **[CO25, Definition 4.2]** Uniform random-permutation distribution for the `(p, p⁻¹)` component
of `𝒟_𝔖`.

Only `p` is sampled; `p⁻¹` is derived as `p.symm`. -/
noncomputable def duplexSpongePermutationOracleDistribution (U : Type) [SpongeSize U]
    [VCVCompatible U] :
    ProbComp (Equiv.Perm (CanonicalSpongeState U)) :=
  uniformSample _ (h := SampleableType.ofFintype _)

/-- **[CO25, Definition 4.2]** Ideal duplex-sponge oracle distribution `𝒟_𝔖`.

Samples `h` as a uniform random function and `p` as a uniform random permutation, then answers
inverse-permutation queries using `p.symm`. -/
noncomputable def DuplexSpongeOracleFamily.sample (StartType U : Type) [SpongeSize U]
    [VCVCompatible StartType] [VCVCompatible U] :
    ProbComp (DuplexSpongeOracleFamily StartType U) := do
  let h ← duplexSpongeHashOracleDistribution StartType U
  let p ← duplexSpongePermutationOracleDistribution U
  pure (h, p)

/-- Initialize ambient state and independently sample the public sponge realization. -/
noncomputable def DuplexSpongeOracleFamily.sampleWithState {σ StmtIn U : Type}
    [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible U]
    (init : ProbComp σ) : ProbComp (σ × DuplexSpongeOracleFamily StmtIn U) := do
  return (← init, ← DuplexSpongeOracleFamily.sample StmtIn U)

/-- Supporting lemma for **[CO25, Definition 4.2]**: `DuplexSpongeOracleFamily.sample`
samples `h` and `p` uniformly. -/
@[simp]
lemma DuplexSpongeOracleFamily.sample_eq
    (StartType U : Type) [SpongeSize U]
    [VCVCompatible StartType] [VCVCompatible U] :
    (DuplexSpongeOracleFamily.sample StartType U) =
      (do
        let h ← duplexSpongeHashOracleDistribution StartType U
        let p ← uniformSample _ (h := SampleableType.ofFintype _)
        pure (h, p)) := rfl

end OracleDistribution

end OracleSpec

/-- Source of a query in a combined prover and verifier log. -/
inductive SourceTag | prover | verifier
  deriving Inhabited, DecidableEq, Repr

/-- Query log with an explicit prover or verifier source tag. -/
abbrev TaggedQueryLog {ι : Type} (spec : OracleSpec ι) :=
  List (SourceTag × Sigma spec)

namespace TaggedQueryLog

def proverLog {ι : Type} {spec : OracleSpec ι}
    (log : TaggedQueryLog spec) : OracleSpec.QueryLog spec :=
  log.filterMap fun ⟨tag, entry⟩ => if tag = SourceTag.prover then some entry else none

def verifierLog {ι : Type} {spec : OracleSpec ι}
    (log : TaggedQueryLog spec) : OracleSpec.QueryLog spec :=
  log.filterMap fun ⟨tag, entry⟩ => if tag = SourceTag.verifier then some entry else none

def untagged {ι : Type} {spec : OracleSpec ι}
    (log : TaggedQueryLog spec) : OracleSpec.QueryLog spec :=
  log.map Prod.snd

theorem proverLog_tagAppend {ι : Type} {spec : OracleSpec ι}
    (P V : OracleSpec.QueryLog spec) :
    proverLog (P.map (fun e => (SourceTag.prover, e)) ++
      V.map (fun e => (SourceTag.verifier, e))) = P := by
  simp [proverLog, List.filterMap_append, List.filterMap_map, Function.comp]

theorem verifierLog_tagAppend {ι : Type} {spec : OracleSpec ι}
    (P V : OracleSpec.QueryLog spec) :
    verifierLog (P.map (fun e => (SourceTag.prover, e)) ++
      V.map (fun e => (SourceTag.verifier, e))) = V := by
  simp [verifierLog, List.filterMap_append, List.filterMap_map, Function.comp]

end TaggedQueryLog

namespace ProtocolSpec

/-! Rate-block budgets for Section 5 game bounds. -/

section BlockCounts

variable {n : ℕ} (pSpec : ProtocolSpec n) {U : Type} [SpongeSize U]

/-- Salt blocks, rounded up to the sponge rate. -/
def numSaltBlocks (δ : Nat) : Nat := Nat.ceil ((δ : ℚ) / SpongeSize.R U)

/-- Rate blocks for one encoded prover message. -/
def numPermQueriesProverMessage [HasProverMessageSize pSpec]
    (i : pSpec.MessageIdx) : Nat :=
  Nat.ceil ((proverMessageSize i : ℚ) / SpongeSize.R U)

alias Lₚᵢ := numPermQueriesProverMessage

/-- Total rate blocks for prover messages. -/
def totalNumPermQueriesProverMessage [HasProverMessageSize pSpec] : Nat :=
  ∑ i, pSpec.numPermQueriesProverMessage (U := U) i

alias Lₚ := totalNumPermQueriesProverMessage

/-- Rate blocks for one encoded verifier message. -/
def numPermQueriesVerifierMessage [HasVerifierMessageSize pSpec]
    (i : pSpec.ChallengeIdx) : Nat :=
  Nat.ceil ((verifierMessageSize i : ℚ) / SpongeSize.R U)

alias Lᵥᵢ := numPermQueriesVerifierMessage

/-- Total rate blocks for verifier messages. -/
def totalNumPermQueriesVerifierMessage [HasVerifierMessageSize pSpec] : Nat :=
  ∑ i, pSpec.numPermQueriesVerifierMessage (U := U) i

alias Lᵥ := totalNumPermQueriesVerifierMessage

/-- Total rate blocks for protocol messages. -/
def totalNumPermQueries [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] : Nat :=
  pSpec.totalNumPermQueriesProverMessage (U := U) +
    pSpec.totalNumPermQueriesVerifierMessage (U := U)

alias L := totalNumPermQueries

end BlockCounts

/-- Salt-inclusive upper bound on the verifier's permutation queries. -/
def L_totalRateBlocks {n : ℕ} {U : Type} [SpongeSize U]
    (δ : Nat) (pSpec : ProtocolSpec n)
    [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] : Nat :=
  numSaltBlocks (U := U) δ + pSpec.totalNumPermQueries (U := U)

@[simp] theorem L_totalRateBlocks_zero {n : ℕ} {U : Type} [SpongeSize U]
    (pSpec : ProtocolSpec n) [HasProverMessageSize pSpec]
    [HasVerifierMessageSize pSpec] :
    L_totalRateBlocks (U := U) 0 pSpec = pSpec.totalNumPermQueries (U := U) := by
  simp [L_totalRateBlocks, numSaltBlocks]

/-- Section 5.8 `Hyb₁` verifier message-oracle surface: encoded prover-prefix queries, encoded
verifier messages.

In the paper's alternating, prover-first schedule [CO25, Eq. (18)],
`dom_i = {0,1}^≤n × Σ^δ × Σ^{ℓ_P(1)} × … × Σ^{ℓ_P(i)}` and
`gᵢ : dom_i → Σ^{ℓ_V(i)}`.

More generally, let `mᵢ` count the prover messages strictly before verifier position `i`. Then
`dom_i = StmtIn × Σ^δ × ∏_{j=1}^{mᵢ} Σ^{ℓ_P(j)}`, with `Σ = U`.
Lean represents this product by `pSpec.EncodedProverMessagesBefore U i.1.castSucc`; the empty
product at an initial verifier position is a singleton. The paper's `{0,1}^≤n` is generalized
to `StmtIn` (its instance-size bound is distinct from Lean's schedule length `n`).
Finite component types give a finite query space for the eager uniform function sampler. -/
@[inline, reducible]
def gSpecInterface
    {U : Type} [SpongeUnit U]
    {n : ℕ} (StmtIn : Type) (pSpec : ProtocolSpec n)
    (δ : Nat)
    [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] :
    ∀ i, OracleInterface (Vector U (verifierMessageSize (pSpec := pSpec) i)) := fun i =>
  { Query :=
      StmtIn × Vector U δ ×
        pSpec.EncodedProverMessagesBefore U i.1.castSucc
    spec := fun _ => Vector U (verifierMessageSize (pSpec := pSpec) i)
    answer := fun c _ => c }

/-- Oracle family for the `gᵢ` queries in Section 5.8 `Hyb₁`. -/
@[inline, reducible]
def gSpec
    {U : Type} [SpongeUnit U]
    (StmtIn : Type) {n : ℕ} (pSpec : ProtocolSpec n)
    (δ : Nat)
    [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] :
    OracleSpec (((i : pSpec.ChallengeIdx) ×
      (gSpecInterface (U := U) StmtIn pSpec δ i).Query)) :=
  [fun i => Vector U (verifierMessageSize (pSpec := pSpec) i)]ₒ'
    (gSpecInterface (U := U) StmtIn pSpec δ)

/-- Section 5.8 `Hyb₂` verifier message-oracle surface: encoded prover-prefix queries, decoded
verifier messages.

As in [CO25, Eq. (55)], `eᵢ : dom_i → ℳ_{V,i}`, where
`dom_i = StmtIn × Σ^δ × ∏_{j=1}^{mᵢ} Σ^{ℓ_P(j)}` and `mᵢ` counts preceding prover messages.
The domain is the same as `gSpecInterface`; the answer is a decoded verifier message
(`pSpec.Challenge i`) rather than an element of `Σ^{ℓ_V(i)}`. -/
@[inline, reducible]
def eSpecInterface
    {U : Type} [SpongeUnit U]
    {n : ℕ} (StmtIn : Type) (pSpec : ProtocolSpec n) (δ : Nat) [HasProverMessageSize pSpec] :
    ∀ i, OracleInterface (pSpec.Challenge i) := fun i =>
  { Query :=
      StmtIn × Vector U δ ×
        pSpec.EncodedProverMessagesBefore U i.1.castSucc
    spec := fun _ => pSpec.Challenge i
    answer := fun c _ => c }

/-- Oracle family for the `eᵢ` queries in Section 5.8 `Hyb₂`. -/
@[inline, reducible]
def eSpec
    {U : Type} [SpongeUnit U]
    (StmtIn : Type) {n : ℕ} (pSpec : ProtocolSpec n) (δ : Nat) [HasProverMessageSize pSpec] :
    OracleSpec (((i : pSpec.ChallengeIdx) ×
      (eSpecInterface (U := U) StmtIn pSpec δ i).Query)) :=
  [pSpec.Challenge]ₒ'
    (eSpecInterface (U := U) StmtIn pSpec δ)


/-- **[CO25, Eq. (18)]** Eager full-table distribution over the encoded verifier messages.
Samples a single full random table `g : (q : Domain) → Range q` once at game start; all subsequent
queries deterministically index into this fixed table. The `[SampleableType (QueryImpl _ Id)]`
hypothesis matches CO25: with a fixed-length round-indexed prefix (see
`EncodedProverMessagesBefore`), the oracle's domain is finite, and uniform sampling of the function
table is the canonical realization of `g ← 𝒰((dom_i → Σ^{ℓ_V(i)})_{i∈[k]})`. -/
def D_Sigma.sample
    {U : Type} [SpongeUnit U]
    (StmtIn : Type) {n : ℕ} (pSpec : ProtocolSpec n)
    (δ : Nat)
    [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec]
    [instSampleable : SampleableType (QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id)] :
    ProbComp (QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id) :=
  OracleReduction.sampleRandomOracleTable _ (instSampleable := instSampleable)

/-- Uniform full-table sampling for `gSpec` (Hyb₁'s `g`), derived from finite nonempty
statement and alphabet types. Each round has domain
`StmtIn × U^δ × ∏_{j < i, P→V} U^{ℓ_P(j)}` and range `U^{ℓ_V(i)}`.
These hypotheses suffice for finite table sampling; they are not claimed necessary in
degenerate cases such as an empty round family or singleton answer spaces. -/
noncomputable instance instSampleableTypeEncodedVerifierMessageOracle
    {U : Type} [SpongeUnit U] {n : ℕ} {StmtIn : Type} {pSpec : ProtocolSpec n} {δ : Nat}
    [VCVCompatible StmtIn] [VCVCompatible U]
    [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] :
    SampleableType (QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id) := by
  -- The `gSpec` domain is definitionally the sigma of a verifier message index and its query type;
  -- state the `Fintype`/`DecidableEq` instances on the unfolded form (default-transparency
  -- unification sees through `toOracleSpec`, which is not reducible for TC search).
  letI : Fintype (gSpec (U := U) StmtIn pSpec δ).Domain :=
    (inferInstance : Fintype ((i : pSpec.ChallengeIdx) ×
      (StmtIn × Vector U δ × pSpec.EncodedProverMessagesBefore U i.1.castSucc)))
  letI : DecidableEq (gSpec (U := U) StmtIn pSpec δ).Domain :=
    (inferInstance : DecidableEq ((i : pSpec.ChallengeIdx) ×
      (StmtIn × Vector U δ × pSpec.EncodedProverMessagesBefore U i.1.castSucc)))
  letI : ∀ q : (gSpec (U := U) StmtIn pSpec δ).Domain,
      Fintype ((gSpec (U := U) StmtIn pSpec δ).Range q) := fun q =>
    (inferInstance : Fintype (Vector U (verifierMessageSize (pSpec := pSpec) q.1)))
  letI : Fintype (QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id) :=
    Fintype.ofEquiv _ ({
      toFun := fun f => ⟨f⟩
      invFun := fun q => q.toFun
      left_inv := fun f => rfl
      right_inv := fun x => by cases x; rfl } :
      ((q : (gSpec (U := U) StmtIn pSpec δ).Domain) →
        (gSpec (U := U) StmtIn pSpec δ).Range q) ≃
        QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id)
  -- Every encoded answer type is inhabited (`U` has a default element).
  letI : Nonempty (QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id) :=
    ⟨⟨fun q => (default : Vector U (verifierMessageSize (pSpec := pSpec) q.1))⟩⟩
  apply SampleableType.ofFintype

/-- **[CO25, Eq. (55)]** Eager full-table distribution `e` over the decoded verifier message-oracle
family for `Hyb₂`.

Same eager full-table semantics as `D_Sigma.sample`, with the
answer type swapped from `Σ^{ℓ_V(i)}` to the decoded `pSpec.Challenge i`. Realizes
`e ← 𝒰((dom_i → ℳ_{V,i})_{i∈[k]})`. -/
def D_e.sample
    {U : Type} [SpongeUnit U]
    (StmtIn : Type) {n : ℕ} (pSpec : ProtocolSpec n)
    (δ : Nat)
    [HasProverMessageSize pSpec]
    [instSampleable : SampleableType (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)] :
    ProbComp (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id) :=
    OracleReduction.sampleRandomOracleTable _ (instSampleable := instSampleable)

/-! ## Setup: oracle distributions and `SampleableType` bridges -/

/-- **[CO25, Eq. (57)]** Eager full-table distribution `𝒟_IP` (symbol `f`, salted) over the
salted Fiat–Shamir verifier message oracle for `Hyb₃` and `Hyb₄`.

Samples a single full random table `f : (q : Domain) → Range q` once at game start over the
salted domain `dom'_i = StmtIn × Salt × ∏_{j=1}^{mᵢ} ℳ_{P,j}`, with range `ℳ_{V,i}`.
Here `mᵢ` counts prover messages preceding verifier position `i`. In the paper's alternating,
prover-first schedule this specializes to
`dom'_i = {0,1}^≤n × {0,1}^{δ⋆} × ℳ_{P,1} × … × ℳ_{P,i}`.
Per [CO25, §5.8, `Hyb₄`], Hyb₃ and Hyb₄ both sample from this same distribution; the difference
between hybrids lies in the prover/verifier algorithm, not the oracle.

The salt slot of `dom'_i` is the pre-encoded `{0,1}^{δ⋆}`-side, modeled here by the abstract
type `Salt`. The on-sponge `Σ^δ` salt produced by Construction 4.4 is projected via
`SaltCodec.encode = bin` before being used as an oracle key. -/
noncomputable def D_IP_salted.sample
    {n : ℕ} {StmtIn Salt : Type} (pSpec : ProtocolSpec n)
    [VCVCompatible StmtIn] [VCVCompatible Salt]
    [∀ i, VCVCompatible (pSpec.Message i)] [∀ i, VCVCompatible (pSpec.Challenge i)] :
    ProbComp (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :=
  OracleReduction.sampleFiatShamirChallengeTable (Statement := StmtIn × Salt) pSpec

/-- Bridge: `SampleableType` for `eSpec` (Hyb₂ `e`) derived from
granular `VCVCompatible` base-type hypotheses. Eliminates verbose table-sampling hypotheses
at call sites in §5.8 hybrids. -/
noncomputable instance instSampleableTypeDecodedVerifierMessageOracle
    {U : Type} [SpongeUnit U] {n : ℕ} {StmtIn : Type} {pSpec : ProtocolSpec n} {δ : Nat}
    [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Challenge i)]
    [HasProverMessageSize pSpec] :
    SampleableType (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id) := by
  -- Same recipe as `instSampleableTypeEncodedVerifierMessageOracle`; only the answer type differs
  -- (decoded `pSpec.Challenge i` instead of encoded `Vector U (verifierMessageSize i)`).
  letI : Fintype (eSpec (U := U) StmtIn pSpec δ).Domain :=
    (inferInstance : Fintype ((i : pSpec.ChallengeIdx) ×
      (StmtIn × Vector U δ × pSpec.EncodedProverMessagesBefore U i.1.castSucc)))
  letI : DecidableEq (eSpec (U := U) StmtIn pSpec δ).Domain :=
    (inferInstance : DecidableEq ((i : pSpec.ChallengeIdx) ×
      (StmtIn × Vector U δ × pSpec.EncodedProverMessagesBefore U i.1.castSucc)))
  letI : ∀ q : (eSpec (U := U) StmtIn pSpec δ).Domain,
      Fintype ((eSpec (U := U) StmtIn pSpec δ).Range q) := fun q =>
    (inferInstance : Fintype (pSpec.Challenge q.1))
  letI : Fintype (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id) :=
    Fintype.ofEquiv _ ({
      toFun := fun f => ⟨f⟩
      invFun := fun q => q.toFun
      left_inv := fun f => rfl
      right_inv := fun x => by cases x; rfl } :
      ((q : (eSpec (U := U) StmtIn pSpec δ).Domain) →
        (eSpec (U := U) StmtIn pSpec δ).Range q) ≃
        QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)
  -- Every decoded answer type is inhabited via `VCVCompatible (pSpec.Challenge i)`.
  letI : Nonempty (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id) :=
    ⟨⟨fun q => (default : pSpec.Challenge q.1)⟩⟩
  apply SampleableType.ofFintype


end ProtocolSpec

open ProtocolSpec OracleSpec

variable {n : ℕ}

/-- Public DSFS NARG strings are bytes, parsed by a canonical byte serializer. -/
abbrev DSFSNARGString := ByteArray

/-- Salt and typed prover messages before canonical byte serialization. -/
abbrev DSFSTypedNARGString (pSpec : ProtocolSpec n) (U : Type) (δ : Nat) :=
  FiatShamirNARGString pSpec U δ

/-- Malicious prover surface for the Section 5 duplex-sponge games. -/
abbrev MaliciousProver {n : ℕ} {ι : Type} (oSpec : OracleSpec ι)
    (pSpec : ProtocolSpec n) (StmtIn U : Type) [SpongeUnit U] [SpongeSize U]
    (δ : ℕ) :=
  OracleComp (oSpec + duplexSpongeOracle StmtIn U)
    (StmtIn × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)

/-- Oracle computation with an explicit abort outcome. -/
abbrev AbortComp {ι : Type} (σ : OracleSpec ι) := OptionT (OracleComp σ)

/-- Abort-aware sampling from the sponge alphabet. -/
abbrev UnitSampleM (U : Type) [SpongeUnit U] := AbortComp (Unit →ₒ U)

/-- Verifier-message oracle together with unit and uniform-index sampling. -/
abbrev D2SVerifierMessagePlusUnitOracle {κ : Type} {U : Type}
    (verifierMessageSpec : OracleSpec κ) :=
  verifierMessageSpec + ((Unit →ₒ U) + unifSpec)

section TransformTypes

variable {ι : Type} {oSpec : OracleSpec ι} {n : ℕ} {pSpec : ProtocolSpec n}
  {StmtIn : Type} {U : Type} [SpongeUnit U] [SpongeSize U]
  {δ : Nat} [codec : Codec pSpec U]

/-- A Section 5 encoded verifier-message oracle realization with memo state. -/
abbrev GImpl {κ : Type} (verifierMessageSpec : OracleSpec κ) (M : Type) :=
  QueryImpl (gSpec (U := U) StmtIn pSpec δ)
    (StateT M
      (OptionT (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec))))

variable {Salt : Type}

/-- Full reduction from a DSFS prover to a salted canonical FS prover. -/
abbrev D2SAlgoTransform :=
  MaliciousProver oSpec pSpec StmtIn U δ →
    AbortComp (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U)
        (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StmtIn × FSSaltedNARGString pSpec Salt)

/-- Translation of tagged oracle traces used by the Section 5 hybrids. -/
abbrev D2STraceTransform {κ : Type} (verifierMessageSpec : OracleSpec κ) :=
  TaggedQueryLog (oSpec + verifierMessageSpec) →
    UnitSampleM U
      (TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec))

end TransformTypes
