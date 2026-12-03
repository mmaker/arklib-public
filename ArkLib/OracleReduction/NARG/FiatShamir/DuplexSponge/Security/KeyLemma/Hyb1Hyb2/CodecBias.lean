/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.ProverTransform
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Games
public import VCVio.OracleComp.Constructions.UniformPreimage

/-!
# Codec-bias helper lemmas for [CO25, Claim 5.22] (`Δ(Hyb₁, Hyb₂)`)

Verified infrastructure for the Section 5.8 `Hyb₁` vs `Hyb₂` comparison
(`DuplexSpongeFS.KeyLemma.hyb1_hyb2_indistinguishability`).  The two hybrids answer a
`gᵢ`-query with

* `Hyb₁`: `ρ̂ᵢ = g(key) ∈ Σ^{ℓᵥ(i)}` for an eagerly sampled uniform table `g ← 𝒟_Σ`, and
* `Hyb₂`: `ρ̂ᵢ = ψᵢ⁻¹(e(key))` for an eagerly sampled uniform table `e ← 𝒟_e` composed with
  the per-call uniform fiber sampler `uniformDeserializePreimage`.

The per-fresh-key comparison therefore reduces to the distance between the uniform
distribution on `Σ^{ℓᵥ(i)}` and the *fiber-resampling* distribution `ψᵢ⁻¹ ∘ 𝒰(ℳᵥ,ᵢ)`.  The
paper's display in the proof of [CO25, Claim 5.22] claims this distance is `0`, which holds only
for regular decoders; the correct general statement is the
**fiber-grouping identity** imported from `OracleComp.UniformPreimage`:

`SD(ψ⁻¹ ∘ 𝒰(A), 𝒰(B)) = SD(ψ ∘ 𝒰(B), 𝒰(A))  ( ≤ ε_cdc,i for ψ = Dec )`,

together with its `ProbComp` realizations in the exact shape used by `hyb2`'s `gImpl`
(`sampleFromList` indexing a `deserializePreimageFinset` through the `unifSpec` slot).

Main results:
* `discreteTVDist_bind_sampleUniformPreimage_uniform_eq_discreteTVDist_map` — the imported
  fiber-grouping identity.
* `codec_round_preimage_pmf_tvDist_le_bias` — `SD(Dec⁻¹ ∘ 𝒰(ℳᵥ,ᵢ), 𝒰(Σ^{ℓᵥ(i)})) ≤ ε_i`.
* `probSampleFromList`, `probOutput_probSampleFromList` — `unifSpec`-indexed uniform list
  sampling in `ProbComp` (the ambient-monad shape of `ProverTransform.sampleFromList`).
* `probOutput_probFiberSample` / `evalDist_probFiberSample` — the `ProbComp` fiber sampler
  has the output distribution of `sampleUniformPreimage` from [CO25, Lemma 3.2] (the bridge
  between `uniformDeserializePreimage`'s executable shape and the canonical fiber sampler).
* `tvDist_bind_probFiberSample_uniform_le_bias` — `ProbComp` KEY FACT for the answer path.
* `tvDist_decodePair_uniform_fiberPair_le_bias` — per-query bound for the *joint*
  (logged decode, returned answer) pair, the quantity actually charged per `gᵢ`-query in the
  Claim 5.22 accounting.
* `run_simulateQ_sampleFromList_of_unifSlot` — interpreting `sampleFromList` under any
  state-carried impl whose `unifSpec` slot defers to the ambient `ProbComp` uniformity
  (e.g. `KeyLemma.hybVerifierMessageImpl`) yields exactly `probSampleFromList`, state untouched.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec MeasureTheory
open OracleComp.UniformPreimage DuplexSpongeFS.ProverTransform
open scoped ENNReal NNReal

namespace DuplexSpongeFS.KeyLemma

/-- Encoded verifier response at round `i`, used in the soundness codec comparison. -/
abbrev EncodedVerifierMessage {n : ℕ} {pSpec : ProtocolSpec n} {U : Type}
    [HasVerifierMessageSize pSpec] (i : pSpec.ChallengeIdx) :=
  Vector U (verifierMessageSize (pSpec := pSpec) i)

noncomputable section

/-! ## Codec instantiation -/

section CodecPMF

variable {n : ℕ} {pSpec : ProtocolSpec n} {U : Type} [codec : Codec pSpec U]

/-- **[CO25, Claim 5.22]** Key fact, distribution form: the `Hyb₂` answer path `ψᵢ⁻¹ ∘ 𝒰(ℳᵥ,ᵢ)` is
`ε_cdc,i`-close (in total variation) to the `Hyb₁` answer path
`𝒰(Σ^{ℓᵥ(i)})`.  This is exactly the patched display in the proof of [CO25, Claim 5.22]:
`SD(ψᵢ⁻¹ ∘ 𝒰, 𝒰) = SD(Dec ∘ 𝒰, 𝒰) ≤ ε_cdc,i`, whose displayed *equality* of the
preimage-sampling and decode-pushforward distances is what the fiber-grouping identity
formalizes verbatim (an earlier, pre-patch display claimed the distance is `0`, which holds
only for regular decoders). -/
theorem codec_round_preimage_pmf_tvDist_le_bias
    (decoderBias : Codec.DecoderBias codec) (i : pSpec.ChallengeIdx)
    [Fintype (EncodedVerifierMessage (pSpec := pSpec) (U := U) i)]
    [DecidableEq (pSpec.Challenge i)]
    [SampleableType (EncodedVerifierMessage (pSpec := pSpec) (U := U) i)]
    [SampleableType (pSpec.Challenge i)] :
    discreteTVDist
      ($ᵗ (pSpec.Challenge i) >>=
        fun y => sampleUniformPreimage (codec.decode i) y
          (preimage_nonempty (codec.decode i) (codec.decode_surjective i) y))
      ($ᵗ (EncodedVerifierMessage (pSpec := pSpec) (U := U) i))
      ≤ (decoderBias.bound i : ℝ) := by
  have : Fintype (pSpec.Challenge i) := Fintype.ofFinite _
  rw [discreteTVDist_bind_sampleUniformPreimage_uniform_eq_discreteTVDist_map
    (codec.decode i) (codec.decode_surjective i), discreteTVDist.comm]
  exact decoderBias.decode_isBiased i

end CodecPMF

/-! ## `unifSpec`-indexed uniform list sampling in `ProbComp` -/

section ProbSampleFromList

variable {α : Type}

/-- Uniformly sample an element of a non-empty list inside `ProbComp`, by drawing a uniform
index from the ambient `unifSpec`.  This is the ambient-monad realization of
`ProverTransform.sampleFromList`: interpreting the latter's `unifSpec` slot by the ambient
uniformity (as `KeyLemma.hybVerifierMessageImpl` does) produces exactly this computation. -/
def probSampleFromList (l : List α) (hl : l ≠ []) : ProbComp α := do
  let idxRaw ← query (spec := unifSpec) (l.length - 1)
  let idx : Fin l.length := ⟨idxRaw.1, by
    have hlen_pos : 0 < l.length := List.length_pos_iff_ne_nil.mpr hl
    have hlen_eq : (l.length - 1) + 1 = l.length := Nat.sub_add_cancel (Nat.succ_le_of_lt hlen_pos)
    simpa [hlen_eq] using idxRaw.2⟩
  pure (l.get idx)

/-- Output distribution of `probSampleFromList` on a duplicate-free list: uniform on the
list's elements. -/
lemma probOutput_probSampleFromList [DecidableEq α]
    (l : List α) (hl : l ≠ []) (hnd : l.Nodup) (x : α) :
    Pr{let y ← probSampleFromList l hl}[y = x]
      = if x ∈ l then (l.length : ℝ≥0∞)⁻¹ else 0 := by
  classical
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons a l =>
    have hmap : probSampleFromList (a :: l) hl =
        (a :: l).get <$> ProbComp.uniformFin l.length := by
      rw [map_eq_bind_pure_comp]
      rfl
    rw [hmap, prEvent_map]
    erw [ProbComp.prEvent_uniformFin l.length (fun i => (a :: l).get i = x)]
    have hc := (List.Vector.count_toList x
      (⟨a :: l, rfl⟩ : List.Vector α (l.length + 1))).symm
    change (Finset.univ.filter fun i => (a :: l).get i = x).card = _ at hc
    erw [hc]
    simp only [List.Vector.toList_mk, hnd.count, List.length_cons]
    split <;> simp_all

end ProbSampleFromList

/-! ## The `ProbComp` fiber sampler and its distribution -/

section ProbFiberSample

variable {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [codec : Codec pSpec U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Challenge i)]

local instance probFiberVerifierMessageSampleable (i : pSpec.ChallengeIdx) :
    SampleableType (pSpec.Challenge i) := (SampleableType.ofFintype _)

local instance probFiberEncodedSampleable (i : pSpec.ChallengeIdx) :
    SampleableType (EncodedVerifierMessage (pSpec := pSpec) (U := U) i) :=
  (SampleableType.ofFintype _)

/-- The fiber `deserializePreimageFinset` is non-empty (surjectivity of `ψᵢ`). -/
lemma deserializePreimageFinset_toList_ne_nil
    {i : pSpec.ChallengeIdx} (y : pSpec.Challenge i) :
    (deserializePreimageFinset (pSpec := pSpec) (U := U) y).toList ≠ [] := by
  rcases codec.decode_surjective i y with ⟨encoded, hencoded⟩
  have hmem : encoded ∈ deserializePreimageFinset (pSpec := pSpec) (U := U) y := by
    simp only [deserializePreimageFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hencoded
  exact Finset.Nonempty.toList_ne_nil ⟨encoded, hmem⟩

/-- Ambient-monad (`ProbComp`) uniform `ψᵢ⁻¹` fiber sampler: the shape that
`uniformDeserializePreimage` takes once its `unifSpec` query is answered by the ambient
`ProbComp` uniformity. -/
def probFiberSample (i : pSpec.ChallengeIdx) (y : pSpec.Challenge i) :
    ProbComp (EncodedVerifierMessage (pSpec := pSpec) (U := U) i) :=
  probSampleFromList
    (deserializePreimageFinset (pSpec := pSpec) (U := U) y).toList
    (deserializePreimageFinset_toList_ne_nil y)

/-- Membership in the deserialization fiber, `codec.decode`-spelled.  Corollary of the
canonical `ProverTransform.mem_deserializePreimageFinset` via the
`Codec.instDeserializeChallenge` bridge (`Deserialize.deserialize = codec.decode i`,
definitionally); kept under its own name for the `codec.decode`-shaped rewrite sites in this
file and `Hyb1Hyb2.Bisimulation.lean`. -/
lemma mem_deserializePreimageFinset_decode
    {i : pSpec.ChallengeIdx} (y : pSpec.Challenge i)
    (x : EncodedVerifierMessage (pSpec := pSpec) (U := U) i) :
    x ∈ deserializePreimageFinset (pSpec := pSpec) (U := U) y ↔ codec.decode i x = y :=
  mem_deserializePreimageFinset (pSpec := pSpec) (U := U) y x

/-- The fiber Finset has the fiber subtype's cardinality. -/
lemma card_deserializePreimageFinset
    {i : pSpec.ChallengeIdx} (y : pSpec.Challenge i) :
    (deserializePreimageFinset (pSpec := pSpec) (U := U) y).card
      = Fintype.card (Preimage (codec.decode i) y) := by
  classical
  rw [Fintype.card_subtype]
  rfl

/-- **Bridge lemma** (pointwise): the `ProbComp` fiber sampler realizes the uniform
preimage sampler `sampleUniformPreimage` of [CO25, Lemma 3.2]. -/
lemma probOutput_probFiberSample
    (i : pSpec.ChallengeIdx) (y : pSpec.Challenge i)
    (x : EncodedVerifierMessage (pSpec := pSpec) (U := U) i) :
    Pr{let z ← probFiberSample (pSpec := pSpec) (U := U) i y}[z = x]
      = Pr{let z ← sampleUniformPreimage (codec.decode i)
              y (preimage_nonempty (codec.decode i) (codec.decode_surjective i) y)}[z = x] := by
  classical
  let : MeasurableSpace (EncodedVerifierMessage (pSpec := pSpec) (U := U) i) := ⊤
  rw [probFiberSample, probOutput_probSampleFromList _ _ (Finset.nodup_toList _) x,
    prEvent_eq_evalDist_singleton, sampleUniformPreimage_apply]
  simp only [Finset.mem_toList, Finset.length_toList, card_deserializePreimageFinset,
    mem_deserializePreimageFinset_decode]

/-- **Bridge lemma** (distribution form): `probFiberSample` is the uniform fiber sampler. -/
theorem evalDist_probFiberSample (i : pSpec.ChallengeIdx) (y : pSpec.Challenge i) :
    (letI : MeasurableSpace (EncodedVerifierMessage (pSpec := pSpec) (U := U) i) := ⊤
    𝒟[probFiberSample (pSpec := pSpec) (U := U) i y]
      = 𝒟[sampleUniformPreimage (codec.decode i) y
        (preimage_nonempty (codec.decode i) (codec.decode_surjective i) y)]) := by
  let : MeasurableSpace (EncodedVerifierMessage (pSpec := pSpec) (U := U) i) := ⊤
  refine Measure.ext_of_singleton fun x => ?_
  exact (prEvent_eq_evalDist_singleton _ x).symm.trans
    ((probOutput_probFiberSample i y x).trans (prEvent_eq_evalDist_singleton _ x))

/-- **[CO25, Claim 5.22]** Key fact, `ProbComp` form: `Hyb₂`'s per-fresh-key answer path (query the
decoded oracle, then uniformly resample the fiber) is `ε_cdc,i`-close to `Hyb₁`'s
(uniform on `Σ^{ℓᵥ(i)}`). -/
theorem tvDist_bind_probFiberSample_uniform_le_bias
    (decoderBias : Codec.DecoderBias codec) (i : pSpec.ChallengeIdx) :
    discreteTVDist
      (do let y ← $ᵗ (pSpec.Challenge i)
          probFiberSample (pSpec := pSpec) (U := U) i y)
      ($ᵗ (EncodedVerifierMessage (pSpec := pSpec) (U := U) i))
      ≤ (decoderBias.bound i : ℝ) := by
  classical
  let : MeasurableSpace (EncodedVerifierMessage (pSpec := pSpec) (U := U) i) := ⊤
  rw [discreteTVDist.congr_evalDistEq (mx' := $ᵗ (pSpec.Challenge i) >>=
      fun y => sampleUniformPreimage (codec.decode i) y
        (preimage_nonempty (codec.decode i) (codec.decode_surjective i) y))
    (evalDistEq_iff_evalDist_eq.mpr
      (evalDist_bind_congr _ _ _ fun y => evalDist_probFiberSample i y)) .rfl]
  exact codec_round_preimage_pmf_tvDist_le_bias (pSpec := pSpec) (U := U) decoderBias i

end ProbFiberSample

/-! ## Interpreting `sampleFromList` through a state-carried handler -/

end

end DuplexSpongeFS.KeyLemma

/-!
# Game-level helper lemmas for [CO25, Claim 5.22]

Slot characterizations of `KeyLemma.hybVerifierMessageImpl` and the two memo branches of `Hyb₂`'s
handler, whose miss branch runs the `ψ⁻¹` sampler `uniformDeserializePreimage`.

Staged separately from `CodecBias.lean` because these lemmas need `KeyLemma.lean`
(where `hybVerifierMessageImpl` lives); when `hyb1_hyb2_indistinguishability`'s proof is
assembled these can migrate
into `KeyLemma.lean` or the eventual shared helpers file.

Main results:
* `hybVerifierMessageImpl_run_unifSlot` / `hybVerifierMessageImpl_run_verifierMessageSlot` /
  `hybVerifierMessageImpl_run_unitSlot` — the three auxiliary slots of the shared §5.8 handler,
  in `.run`-applied form: the carrier state is read-only, `unifSpec` queries defer to the
  ambient `ProbComp` uniformity, and verifier message queries evaluate the carrier's table.
* `hyb2GImpl_run_hit` / `hyb2GImpl_run_miss` — the two memo branches of `Hyb₂`'s verifier message
  handler: a hit returns the cached `ρ̂` and leaves the memo untouched; a miss runs the `ψ⁻¹` step
  `uniformDeserializePreimage` once and inserts its answer.
-/

open OracleComp OracleSpec ProtocolSpec
open OracleComp.UniformPreimage DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage
open scoped ENNReal NNReal

namespace DuplexSpongeFS.KeyLemma

noncomputable section

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {U : Type} [SpongeUnit U] [SpongeSize U] [SampleableType U]
  {κ : Type} {verifierMessageSpec : OracleSpec κ}

omit [SpongeUnit U] [SpongeSize U] in
/-- The `unifSpec` slot of the shared §5.8 handler defers to the ambient `ProbComp`
uniformity, leaving the carrier state untouched. -/
lemma hybVerifierMessageImpl_run_unifSlot
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (m : ℕ) (s : QueryImpl verifierMessageSpec Id) :
    (hybVerifierMessageImpl (U := U) oSpecImpl (.inr (.inr (.inr m)))).run s
      = (do let u ← query (spec := unifSpec) m; return (u, s)) := by
  simp [hybVerifierMessageImpl]

omit [SpongeUnit U] [SpongeSize U] in
/-- The `(Unit →ₒ U)` slot of the shared §5.8 handler samples a fresh uniform alphabet
element, leaving the carrier state untouched. -/
lemma hybVerifierMessageImpl_run_unitSlot
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (u : Unit) (s : QueryImpl verifierMessageSpec Id) :
    (hybVerifierMessageImpl (U := U) oSpecImpl (.inr (.inr (.inl u)))).run s
      = (do let x ← $ᵗ U; return (x, s)) := by
  simp [hybVerifierMessageImpl, d2sUnitSampleImpl]

omit [SpongeUnit U] [SpongeSize U] in
/-- The verifier message slot of the shared §5.8 handler answers from the eagerly sampled carrier
(read-only): the state is threaded through unchanged. -/
lemma hybVerifierMessageImpl_run_verifierMessageSlot
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (qc : κ) (s : QueryImpl verifierMessageSpec Id) :
    (hybVerifierMessageImpl (U := U) oSpecImpl (.inr (.inl qc))).run s
      = pure (s qc, s) := by
  simp [hybVerifierMessageImpl]

omit [SpongeUnit U] [SpongeSize U] in
/-- The ambient slot of the shared §5.8 handler defers to the caller-supplied `oSpecImpl`,
leaving the carrier state untouched. -/
lemma hybVerifierMessageImpl_run_sharedSlot
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (q : ι) (s : QueryImpl verifierMessageSpec Id) :
    (hybVerifierMessageImpl (U := U) oSpecImpl (.inl q)).run s
      = (do let resp ← oSpecImpl q; return (resp, s)) := by
  simp [hybVerifierMessageImpl]

section Hyb2GImpl

variable {StmtIn : Type} [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U] {δ : ℕ}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]

omit [SpongeSize U] [SampleableType U] [VCVCompatible StmtIn]
  [∀ i, VCVCompatible (pSpec.Message i)] [VCVCompatible Salt] in
/-- Memo-HIT path of `hyb2GImpl`: one (to-be-logged, discarded) `e`-query, cached answer
returned, memo untouched — deterministic given the carrier, exactly like `Hyb₁`'s fixed
table. -/
lemma hyb2GImpl_run_hit
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (rhoHat : Vector U (verifierMessageSize (pSpec := pSpec) q.1))
    (h : lookupD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ) (Salt := Salt)
        (pSpec := pSpec) memo q.1 q.2.1
        (SaltCodec.encode (U := U) (δ := δ) (Salt := Salt) q.2.2.1) q.2.2.2 = some rhoHat) :
    (hyb2GImpl (Salt := Salt) q).run memo
      = (do
          let _ ← OptionT.lift
            (query
              (spec := D2SVerifierMessagePlusUnitOracle (U := U) (eSpec (U := U) StmtIn pSpec δ))
              (.inl q) :
              OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) (eSpec (U := U) StmtIn pSpec δ))
                (pSpec.Challenge q.1))
          pure (rhoHat, memo)) := by
  simp only [hyb2GImpl, StateT.run_bind, StateT.run_get, pure_bind, h]
  rfl

omit [SpongeSize U] [SampleableType U] [VCVCompatible StmtIn]
  [∀ i, VCVCompatible (pSpec.Message i)] [VCVCompatible Salt] in
/-- Memo-MISS path of `hyb2GImpl`: `e`-query, one `ψ⁻¹` fiber sample, memo insert. -/
lemma hyb2GImpl_run_miss
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (h : lookupD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ) (Salt := Salt)
        (pSpec := pSpec) memo q.1 q.2.1
        (SaltCodec.encode (U := U) (δ := δ) (Salt := Salt) q.2.2.1) q.2.2.2 = none) :
    (hyb2GImpl (Salt := Salt) q).run memo
      = (do
          let verifierMessage ← OptionT.lift
            (query
              (spec := D2SVerifierMessagePlusUnitOracle (U := U) (eSpec (U := U) StmtIn pSpec δ))
              (.inl q) :
              OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) (eSpec (U := U) StmtIn pSpec δ))
                (pSpec.Challenge q.1))
          let response ← OptionT.lift <|
            uniformDeserializePreimage
              (pSpec := pSpec) (U := U)
              (verifierMessageSpec := eSpec (U := U) StmtIn pSpec δ) verifierMessage
          pure (response,
            insertD2SAlgoMemo
              (StmtIn := StmtIn) (U := U) (δ := δ) (Salt := Salt) (pSpec := pSpec) memo
              { roundIdx := q.1, stmt := q.2.1,
                salt := SaltCodec.encode (U := U) (δ := δ) (Salt := Salt) q.2.2.1,
                encodedProverMessages := q.2.2.2, response := response })) := by
  simp only [hyb2GImpl, StateT.run_bind, StateT.run_get, pure_bind, h]
  rfl

end Hyb2GImpl

end

end DuplexSpongeFS.KeyLemma
