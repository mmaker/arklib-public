/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Defs
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Games
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.ProverTransform
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.TraceTransform
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.OracleComp.Constructions.SampleableType
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.LoggedRun
public import VCVio.EvalDist.FiniteSupport
import all PolyFun.PFunctor.Handler.Instrumentation
import all Init.Control.State

/-!
# Indistinguishability of hybrids 2 and 3

The `Hyb₂` verifier message carrier is a uniform table `e` over the *encoded* key space
(`eSpec`); the `Hyb₃` carrier is a uniform table `f` over the *decoded* key space
(`fsVerifierMessageOracle (StmtIn × Salt) pSpec`).  This file builds the coupling between the two
eager samples:

- `EKeyParses` / `decodeEKey` — the (injective) partial decoding of `eSpec` keys into salted
  FS keys, via the `φ⁻¹` parse `hybEncodedProverMessagesBefore?` and `SaltCodec.encode`;
- `patchETable f j` — the `e`-table assembled from an `f`-table on decodable keys and an
  independent junk table `j` elsewhere;
- `evalDist_patchETable` — sampling `f` and `j` uniformly and patching yields exactly the
  uniform `e`-table.  Hence `Hyb₂`'s eager `e ← 𝒟_e` may be replaced by
  `f ← 𝒟_IP_salted; j ← 𝒟_e; e := patchETable f j`, coupling the two hybrids' carriers.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
  DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]

noncomputable section

/-- A deterministic query implementation is the dependent function of its answers. -/
private def queryImplFnEquiv {κ : Type} (spec : OracleSpec κ) :
    QueryImpl spec Id ≃ ((q : spec.Domain) → spec.Range q) where
  toFun := QueryImpl.toFun
  invFun := fun f => ⟨f⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

/-! ### Key decoding `eSpec → fsVerifierMessageOracle` -/

/-- The encoded prover prefix of an `eSpec` key parses under `φ⁻¹`
(`hybEncodedProverMessagesBefore?`).  Exactly the keys reachable from `D2SQuery`-issued
`gᵢ`-queries (the §5.4 Item 4(d)/(e) codec-image gate implies this — obligation B). -/
def EKeyParses (q : (eSpec (U := U) StmtIn pSpec δ).Domain) : Prop :=
  (hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U) q.1 q.2.2.2).isSome

instance : DecidablePred (EKeyParses (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ)) :=
  fun q =>
    inferInstanceAs (Decidable
      ((hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U) q.1 q.2.2.2).isSome = true))

/-- Decode a parsing `eSpec` key into the corresponding salted FS key:
`(i, (𝕩, τ̂, α̂)) ↦ (i, ((𝕩, bin τ̂), φ⁻¹ α̂))`. -/
def decodeEKey (q : (eSpec (U := U) StmtIn pSpec δ).Domain)
    (h : EKeyParses (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ) q) :
    (fsVerifierMessageOracle (StmtIn × Salt) pSpec).Domain :=
  ⟨q.1, ((q.2.1, SaltCodec.encode (Salt := Salt) q.2.2.1),
    (hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U) q.1 q.2.2.2).get h)⟩

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [VCVCompatible Salt] [DecidableEq StmtIn] [SpongeSize U] in
/-- `decodeEKey` is injective: round index, statement, salt (by `SaltCodec.encode_injective`)
and the encoded message prefix (by parse-injectivity `hybEncodedProverMessagesBefore?_inj`) are all
determined by the decoded key. -/
theorem decodeEKey_injective
    {q q' : (eSpec (U := U) StmtIn pSpec δ).Domain}
    {h : EKeyParses (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ) q}
    {h' : EKeyParses (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ) q'}
    (heq : decodeEKey (Salt := Salt) q h = decodeEKey (Salt := Salt) q' h') :
    q = q' := by
  obtain ⟨i, stmt, salt, ems⟩ := q
  obtain ⟨i', stmt', salt', ems'⟩ := q'
  simp only [decodeEKey, Sigma.mk.injEq] at heq
  obtain ⟨hi, hrest⟩ := heq
  subst hi
  rw [heq_eq_eq, Prod.mk.injEq, Prod.mk.injEq] at hrest
  obtain ⟨⟨rfl, hsalt⟩, hmsgs⟩ := hrest
  have hτ := SaltCodec.encode_injective hsalt
  subst salt'
  have hems := hybEncodedProverMessagesBefore?_inj (pSpec := pSpec) (U := U) i
    (Option.some_get h).symm
    ((Option.some_get h').symm.trans (congrArg some hmsgs.symm))
  cases hems
  rfl

/-! ### The patched `e`-table -/

/-- Assemble an `eSpec` table from a salted FS table `f` (used on decodable keys, through
`decodeEKey`) and an independent junk table `j` (used on the — never queried — non-parsing
keys). -/
def patchETable
    (f : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (j : QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id) :
    QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id :=
  ⟨fun q =>
    if h : EKeyParses (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ) q then
      f (decodeEKey (Salt := Salt) q h)
    else
      j q⟩

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [VCVCompatible Salt] [DecidableEq StmtIn] [SpongeSize U] in
/-- On a parsing key, the patched table reads `f` at the decoded key. -/
lemma patchETable_apply_parses
    (f : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (j : QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)
    (q : (eSpec (U := U) StmtIn pSpec δ).Domain)
    (h : EKeyParses (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ) q) :
    patchETable (δ := δ) f j q = f (decodeEKey (Salt := Salt) q h) :=
  dite_eq_left h

/-! ### Per-entry log translation `Hyb₂ → Hyb₃` -/

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [VCVCompatible Salt] [DecidableEq StmtIn] in
/-- §5.8 `Hyb₂`→`Hyb₃` per-entry translation on raw wide-spec logs: ambient `oSpec` and
auxiliary entries verbatim; verifier message entries re-keyed through `decodeEKey` (dropped if the
encoded prefix does not parse — such entries never occur in reachable logs, by the step
guard).  The `Hyb₃` raw log of the coupled run is the `filterMap` of the `Hyb₂` raw log
under this translation. -/
def entryTranslate?
    {ι : Type} {oSpec : OracleSpec ι}
    (entry : Sigma (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (eSpec (U := U) StmtIn pSpec δ))) :
    Option (Sigma (oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) :=
  match entry with
  | ⟨.inl q, r⟩ => some ⟨.inl q, r⟩
  | ⟨.inr (.inl k), ρ⟩ =>
      if h : EKeyParses (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ) k then
        some ⟨.inr (.inl (decodeEKey (Salt := Salt) k h)), ρ⟩
      else none
  | ⟨.inr (.inr aux), r⟩ => some ⟨.inr (.inr aux), r⟩

/-! ### The patch lemma: uniform `f` + uniform junk = uniform `e` -/

omit [DecidableEq StmtIn] [SpongeSize U] in
/-- **Carrier coupling (§5.8, obligation A).**  Sampling a uniform salted-FS table `f`, an
independent uniform `eSpec` junk table `j`, and assembling `patchETable f j` yields exactly
the uniform `eSpec` table.  Consequently `Hyb₂`'s eager carrier `e ← 𝒟_e` can be replaced by
the coupled sample `f ← 𝒟_IP_salted; j ← 𝒟_e; e := patchETable f j`, aligning `Hyb₂`'s
`e`-reads on decodable keys with `Hyb₃`'s `f`-reads at the decoded keys.

Proof: split the `e`-table space along `EKeyParses` (`Equiv.piEquivPiSubtypeProd`); the
parsing block is a uniform table reindexed along the injection `decodeEKey`
(`evalDist_uniformSample_pi_comp_injective`), and the junk block is the restriction of an
independent uniform table.  No counting. -/
lemma evalDist_patchETable :
    (letI : MeasurableSpace (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id) := ⊤
    𝒟[(do
      let f ← OracleReduction.sampleFiatShamirChallengeTable (StmtIn × Salt) pSpec
      let j ← $ᵗ (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)
      pure (patchETable (δ := δ) f j) : ProbComp _)]
      = 𝒟[$ᵗ (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)]) := by
  classical
  -- Finiteness of the two key spaces.
  let : Fintype (eSpec (U := U) StmtIn pSpec δ).Domain :=
    (inferInstance : Fintype ((i : pSpec.ChallengeIdx) ×
      (StmtIn × Vector U δ × pSpec.EncodedProverMessagesBefore U i.1.castSucc)))
  let : ∀ k : Fin (n + 1), Fintype (pSpec.MessagesUpTo k) := fun k => by
    let : ∀ i : pSpec.MessageIdxUpTo k, Fintype (pSpec.MessageUpTo k i) :=
      fun i => (inferInstance :
        Fintype (pSpec.Message ⟨i.1.castLE (by omega), i.property⟩))
    infer_instance
  let : Fintype (fsVerifierMessageOracle (StmtIn × Salt) pSpec).Domain := by
    dsimp only [ProtocolSpec.fsVerifierMessageOracle, ProtocolSpec.srVerifierMessageOracle,
      OracleInterface.toOracleSpec, ProtocolSpec.challengeOracleInterfaceSR,
      OracleSpec.toPFunctor, OracleInterface.Query]
    infer_instance
  -- Answer-type instances, phrased over the raw `OracleSpec` function applications.
  let instFinE : ∀ q : (eSpec (U := U) StmtIn pSpec δ).Domain,
      Fintype ((eSpec (U := U) StmtIn pSpec δ : OracleSpec _) q) :=
    fun q => inferInstanceAs (Fintype (pSpec.Challenge q.1))
  let instNeE : ∀ q : (eSpec (U := U) StmtIn pSpec δ).Domain,
      Nonempty ((eSpec (U := U) StmtIn pSpec δ : OracleSpec _) q) :=
    fun q => inferInstanceAs (Nonempty (pSpec.Challenge q.1))
  let instFinF : ∀ k : (fsVerifierMessageOracle (StmtIn × Salt) pSpec).Domain,
      Fintype ((fsVerifierMessageOracle (StmtIn × Salt) pSpec : OracleSpec _) k) :=
    fun k => inferInstanceAs (Fintype (pSpec.Challenge k.1))
  let instNeF : ∀ k : (fsVerifierMessageOracle (StmtIn × Salt) pSpec).Domain,
      Nonempty ((fsVerifierMessageOracle (StmtIn × Salt) pSpec : OracleSpec _) k) :=
    fun k => inferInstanceAs (Nonempty (pSpec.Challenge k.1))
  -- The subtype split of the `e`-key space and its two Pi blocks.
  let PP := {q : (eSpec (U := U) StmtIn pSpec δ).Domain //
    EKeyParses (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ) q}
  let JJ := {q : (eSpec (U := U) StmtIn pSpec δ).Domain //
    ¬ EKeyParses (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ) q}
  let Pi₁ : Type := (y : PP) → (eSpec (U := U) StmtIn pSpec δ : OracleSpec _) y.1
  let Pi₂ : Type := (y : JJ) → (eSpec (U := U) StmtIn pSpec δ : OracleSpec _) y.1
  have : Nonempty Pi₁ := ⟨fun y => Classical.arbitrary _⟩
  have : Nonempty Pi₂ := ⟨fun y => Classical.arbitrary _⟩
  let instSampPi₁ : SampleableType Pi₁ := SampleableType.ofFintype _
  let instSampPi₂ : SampleableType Pi₂ := SampleableType.ofFintype _
  let : MeasurableSpace Pi₁ := ⊤
  let : MeasurableSpace Pi₂ := ⊤
  -- The split equivalence and the reindexing injection.
  let eFun := queryImplFnEquiv (eSpec (U := U) StmtIn pSpec δ)
  let ε : QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id ≃ Pi₁ × Pi₂ :=
    eFun.trans <| Equiv.piEquivPiSubtypeProd
      (EKeyParses (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ))
      (eSpec (U := U) StmtIn pSpec δ)
  let dEmb : PP → (fsVerifierMessageOracle (StmtIn × Salt) pSpec).Domain :=
    fun p => decodeEKey (Salt := Salt) p.1 p.2
  have hdEmb : Function.Injective dEmb := by
    rintro ⟨q, hq⟩ ⟨q', hq'⟩ hpp
    exact Subtype.ext (decodeEKey_injective (Salt := Salt) hpp)
  let restrictF (f : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) : Pi₁ :=
    fun p => f (dEmb p)
  let restrictJ (j : QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id) : Pi₂ := fun p => j p.1
  -- Marginal 1: the `f`-table restricted along `decodeEKey` is a uniform `Pi₁`-table.
  have hmarg₁ :
      𝒟[restrictF <$> OracleReduction.sampleFiatShamirChallengeTable (StmtIn × Salt) pSpec] =
        𝒟[$ᵗ Pi₁] :=
    letI : SampleableType (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :=
      OracleReduction.sampleableTypeFSChallengeOracle
    let eF := queryImplFnEquiv (fsVerifierMessageOracle (StmtIn × Salt) pSpec)
    letI : SampleableType ((k : (fsVerifierMessageOracle (StmtIn × Salt) pSpec).Domain) →
        (fsVerifierMessageOracle (StmtIn × Salt) pSpec) k) :=
      SampleableType.ofEquiv eF
    show _ from by
    let : MeasurableSpace ((p : PP) →
        (fsVerifierMessageOracle (StmtIn × Salt) pSpec) (dEmb p)) := ⊤
    let : SampleableType ((p : PP) →
        (fsVerifierMessageOracle (StmtIn × Salt) pSpec) (dEmb p)) := instSampPi₁
    have hmap := ((SampleableType.map_uniformSample_evalDistEq_of_bijective
      eF.bijective).map (fun g => fun p : PP => g (dEmb p))).evalDist_eq
    have hrestrict := evalDist_uniformSample_pi_comp_injective
      (β := (fsVerifierMessageOracle (StmtIn × Salt) pSpec : OracleSpec _)) dEmb hdEmb
    change 𝒟[(fun a p => eF a (dEmb p)) <$>
      ($ᵗ (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id))] = 𝒟[$ᵗ Pi₁]
    have hsame : 𝒟[$ᵗ ((x : PP) →
        (fsVerifierMessageOracle (StmtIn × Salt) pSpec) (dEmb x))] = 𝒟[$ᵗ Pi₁] := by
      rw [SampleableType.evalDist_uniformSample, SampleableType.evalDist_uniformSample]
      rfl
    simpa only [Functor.map_map, Function.comp_def] using
      (hmap.trans hrestrict).trans hsame
  -- Marginal 2: the `j`-table restricted to the non-parsing keys is a uniform `Pi₂`-table.
  have hmarg₂ : 𝒟[restrictJ <$> ($ᵗ (QueryImpl
      (eSpec (U := U) StmtIn pSpec δ) Id))] = 𝒟[$ᵗ Pi₂] :=
    letI : SampleableType ((k : (eSpec (U := U) StmtIn pSpec δ).Domain) →
        (eSpec (U := U) StmtIn pSpec δ) k) := SampleableType.ofEquiv eFun
    show _ from by
    have hmap := ((SampleableType.map_uniformSample_evalDistEq_of_bijective
      eFun.bijective).map (fun g => fun p : JJ => g p.1)).evalDist_eq
    have hrestrict := evalDist_uniformSample_pi_comp_injective
      (D := JJ) (D' := (eSpec (U := U) StmtIn pSpec δ).Domain)
      (β := (eSpec (U := U) StmtIn pSpec δ : OracleSpec _))
      (fun p : JJ => p.1) Subtype.val_injective
    have hsame : 𝒟[$ᵗ ((x : JJ) → (eSpec (U := U) StmtIn pSpec δ) x.1)] =
        𝒟[$ᵗ Pi₂] := by
      simp only [SampleableType.evalDist_uniformSample]
    change 𝒟[(fun (a : QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)
      (p : JJ) => eFun a p.1) <$>
      ($ᵗ (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id))] = 𝒟[$ᵗ Pi₂]
    simpa only [Function.comp_def, Functor.map_map] using
      (hmap.trans hrestrict).trans hsame
  -- Pointwise: the patched table is the `ε`-recombination of the two blocks.
  have hpatch : ∀ (f : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
      (j : QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id),
      patchETable (δ := δ) f j
        = ε.symm (fun p : PP => f (dEmb p), fun y : JJ => j y.1) := fun _ _ => rfl
  let : MeasurableSpace (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id) := ⊤
  have hnorm : (do
      let f ← OracleReduction.sampleFiatShamirChallengeTable (StmtIn × Salt) pSpec
      let j ← $ᵗ (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)
      pure (patchETable (δ := δ) f j) : ProbComp _) = (do
      let a ← restrictF <$> OracleReduction.sampleFiatShamirChallengeTable (StmtIn × Salt) pSpec
      let b ← restrictJ <$> ($ᵗ (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id))
      pure (ε.symm (a, b))) := by
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    exact bind_congr fun f => bind_congr fun j => congrArg pure (hpatch f j)
  rw [hnorm, ((evalDistEq_iff_evalDist_eq.mpr hmarg₁).bind_left _).evalDist_eq]
  refine (evalDist_bind_congr _ _ _ (fun a =>
    ((evalDistEq_iff_evalDist_eq.mpr hmarg₂).bind_left _).evalDist_eq)).trans ?_
  refine (evalDistEq_iff_forall_prEvent_eq_output.mpr fun e => ?_).evalDist_eq
  simpa only [prEvent_norm] using
    SampleableType.prEvent_uniformSample_pair_of_bijective
      (g := fun (a : Pi₁) (b : Pi₂) => ε.symm (a, b)) ε.symm.bijective (· = e)

/-! ### Auxiliary-slot sampler -/

section Injection

variable {ι : Type} {oSpec : OracleSpec ι}

/-- `ProbComp` realization of the auxiliary `(Unit →ₒ U) + unifSpec` slots, i.e. exactly what
`KeyLemma.hybVerifierMessageImpl` answers those two slots with (fresh alphabet sample / ambient
uniform sample).  Shared by both sides of the `Hyb₂`/`Hyb₃` coupling. -/
def hybAuxSample [SampleableType U] :
    (aux : ((Unit →ₒ U) + unifSpec).Domain) →
      ProbComp (((Unit →ₒ U) + unifSpec).Range aux)
  | .inl _ => ($ᵗ U : ProbComp U)
  | .inr N => (query (spec := unifSpec) N : ProbComp (Fin (N + 1)))

end Injection

variable {ι : Type} {oSpec : OracleSpec ι} {StmtOut : Type}
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

-- Statement shorthands for this file's pinned spellings (see `Security/KeyLemma/README.md`).
-- No notation pins `T_H`/`T_P`: several theorems (incl. the frozen
-- `discreteTVDist_hyb2_hyb3_eq_zero`) bind their
-- own pair, which a file-level capture would silently bypass.  The frozen §HybAssembly
-- claim statement keeps its literal spelling.
local notation "stepInjₚ" => stepInj (oSpec := oSpec) (U := U)
local notation "patchETableₚ" => patchETable (δ := δ) (Salt := Salt)
local notation "DSFSTypedNARGStringₚ" => DSFSTypedNARGString (pSpec := pSpec) (U := U)
local notation "GImplₚ" => GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "CodecBridgeMemo" => d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "D2STraceTransformₚ" => D2STraceTransform (Salt := Salt) (oSpec := oSpec)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "hyb2TraceTranslationₚ" => hyb2TraceTranslation (δ := δ) (Salt := Salt)
  (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)

local notation "filterLogₚ" => filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U)
local notation "CanonicalFSOut" => BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
  (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)
local notation "hybVMsgImplFS" => hybVerifierMessageImpl (oSpec := oSpec) (U := U)
  (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec)
local notation "hybVMsgImplE" => hybVerifierMessageImpl (oSpec := oSpec) (U := U)
  (verifierMessageSpec := eSpec (U := U) StmtIn pSpec δ)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [VCVCompatible Salt] [DecidableEq StmtIn] [SpongeSize U] in
/-- **§5.8 F-glue (`Hyb₂` side).** Applying `Hyb₂`'s line-4 trace map to the filtered,
tagged raw log equals the filtered, tagged `entryTranslate?`-image of that raw log. -/
lemma hyb2TraceTranslation_filter_translate (log : QueryLog (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (eSpec (U := U) StmtIn pSpec δ))) (tag : SourceTag) :
    hyb2TraceTranslationₚ ((filterLogₚ log).map (fun e => (tag, e))) = pure ((filterLogₚ
    (log.filterMap (entryTranslate? (StmtIn := StmtIn) (U := U) (pSpec := pSpec)
    (δ := δ) (Salt := Salt)))).map (fun e => (tag, e))) := by
  rw [hyb2TraceTranslation_eq_filterMap]
  congr 1
  unfold filterD2SVerifierMessagePlusUnitQueryLog
  simp only [List.map_filterMap, List.filterMap_filterMap]
  apply List.filterMap_congr
  rintro ⟨q, r⟩ _
  rcases q with ambient | codec | aux
  · rfl
  · rcases codec with ⟨i, stmt, salt, ems⟩
    cases hparse : hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U) i ems with
    | none => simp [entryTranslate?, EKeyParses, hparse]
    | some msgs =>
      simp only [entryTranslate?, EKeyParses, hparse, decodeEKey, ChallengeIdx, Challenge,
        Option.map_some, add_apply_inl, add_apply_inr, MessageIdx, Message, Option.bind_some,
        Option.isSome_some, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
      erw [Option.get_of_eq_some _ hparse]
      exact ⟨trivial, rfl⟩
  · rcases aux with u | nn <;> rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [VCVCompatible Salt] [DecidableEq StmtIn] [SpongeSize U] in
/-- **§5.8 F-glue, both halves.** `Hyb₂`'s line-4 trace map applied to both tagged,
filtered halves equals the `Hyb₃` trace of the coupled run. -/
lemma hyb2TraceTranslation_append_filter_translate (logP logV : QueryLog (oSpec +
    D2SVerifierMessagePlusUnitOracle (U := U) (eSpec (U := U) StmtIn pSpec δ))) :
    hyb2TraceTranslationₚ
    ((filterLogₚ logP).map (fun e => (SourceTag.prover, e)) ++ (filterLogₚ logV).map
    (fun e => (SourceTag.verifier, e))) = pure ((filterLogₚ
    (logP.filterMap (entryTranslate? (StmtIn := StmtIn) (U := U)
    (pSpec := pSpec) (δ := δ) (Salt := Salt)))).map (fun e => (SourceTag.prover, e)) ++ (filterLogₚ
    (logV.filterMap (entryTranslate? (StmtIn := StmtIn) (U := U)
    (pSpec := pSpec) (δ := δ) (Salt := Salt)))).map (fun e => (SourceTag.verifier, e))) := by
  have hP := hyb2TraceTranslation_filter_translate (Salt := Salt) logP SourceTag.prover
  have hV := hyb2TraceTranslation_filter_translate (Salt := Salt) logV SourceTag.verifier
  rw [hyb2TraceTranslation_eq_filterMap] at hP hV ⊢
  have hP' := congrArg OptionT.run hP
  have hV' := congrArg OptionT.run hV
  simp only [OptionT.run_pure, pure_inj, Option.some.injEq] at hP' hV'
  rw [List.filterMap_append, hP', hV']

/-! ### `Hyb₂` / `Hyb₃` coupling (Claim 5.23) -/

section HybCoupling

open OracleComp.ProgramLogic.Relational

variable [SampleableType U]

omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U] in
lemma hybVerifierMessageImpl_aux_run {κ : Type} {verifierMessageSpec : OracleSpec κ}
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (c : QueryImpl verifierMessageSpec Id)
    (aux : ((Unit →ₒ U) + unifSpec).Domain) :
    ((hybVerifierMessageImpl (oSpec := oSpec) (U := U) (verifierMessageSpec := verifierMessageSpec)
    oSpecImpl) (Sum.inr (Sum.inr aux))).run c
    = (do let a ← hybAuxSample (U := U) aux; pure (a, c)) := by
  cases aux with
  | inl u => cases u; simp [hybVerifierMessageImpl, hybAuxSample, d2sUnitSampleImpl]
  | inr N => rfl

omit [DecidableEq StmtIn] [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible Salt] [SpongeSize U] [VCVCompatible U] in
/-- **§5.8 coupling, shared auxiliary-slot atom.**  One auxiliary `(Unit →ₒ U) + unifSpec`
query, logged through the two hybrid handlers at their respective carriers, produces equal
answers (`hybAuxSample` on both sides), leaves both carriers untouched, and emits log entries
that `entryTranslate?` keeps verbatim.  This is the single source for the aux-slot coupling:
`relTriple_leaf`'s ψ⁻¹-sampler leg consumes it at `aux = Sum.inr N` (the `stepInj`-simulated
`unifSpec` query is definitionally the injected auxiliary query) and `relTriple_step`
consumes it for the auxiliary branch. -/
lemma relTriple_aux_query (oSpecImpl : QueryImpl oSpec ProbComp)
    (f : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (e : QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)
    (aux : ((Unit →ₒ U) + unifSpec).Domain) : RelTriple (loggedRun
    (hybVMsgImplE oSpecImpl) e (liftM (OracleSpec.query
    (spec := oSpec + D2SVerifierMessagePlusUnitOracle (U := U) (eSpec (U := U) StmtIn pSpec δ))
    (Sum.inr (Sum.inr aux))) : OracleComp _ _)) (loggedRun (hybVMsgImplFS oSpecImpl) f (liftM
    (OracleSpec.query
    (spec := oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
    (Sum.inr (Sum.inr aux))) : OracleComp _ _))
    (fun r₂ r₃ => (fun (a : ((Unit →ₒ U) + unifSpec).Range aux)
    (b : ((Unit →ₒ U) + unifSpec).Range aux) => a = b) r₂.1.1 r₃.1.1
    ∧ r₃.1.2 = r₂.1.2.filterMap (entryTranslate? (StmtIn := StmtIn) (U := U)
    (pSpec := pSpec) (δ := δ) (Salt := Salt)) ∧ r₂.2 = e ∧ r₃.2 = f) := by
  refine relTriple_loggedRun_query _ _ ?_
  rw [hybVerifierMessageImpl_aux_run, hybVerifierMessageImpl_aux_run]
  refine relTriple_bind (relTriple_refl _) ?_
  rintro x y rfl
  exact relTriple_pure_pure ⟨rfl, by cases aux <;> rfl, rfl, rfl⟩

omit [VCVCompatible StmtIn] [VCVCompatible Salt] [SpongeSize U] in
/-- **§5.8 `Hyb₂`/`Hyb₃` coupling, `gᵢ`-slot leaf.**  On a *parsing* `gᵢ`-key, and with the
two carriers coupled at that key (`e k = f (φ⁻¹ k)`), one `hyb2GImpl` call and one
`d2sCodecBridgeImplMemo` call — interpreted through `stepInj` and the two hybrid handlers with
logging — produce equal handler outputs (answer and memo), leave both carriers untouched, and
emit raw logs related by `entryTranslate?`.  Both memo branches: on a HIT both sides log exactly
one verifier message entry and return the cached `ρ̂`; on a MISS both sides log one verifier
message entry, run the *same* `ψ⁻¹` preimage sampler on the *equal* verifier message, and insert
the same memo entry. -/
lemma relTriple_leaf (oSpecImpl : QueryImpl oSpec ProbComp)
    (f : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (e : QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)
    (i : pSpec.ChallengeIdx) (stmt : StmtIn) (salt : Vector U δ)
    (ems : pSpec.EncodedProverMessagesBefore U i.1.castSucc) (mb : pSpec.MessagesUpTo i.1.castSucc)
    (hparse : hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U) i ems = some mb)
    (h_e : e ⟨i, (stmt, salt, ems)⟩ = f ⟨i, ((stmt, SaltCodec.encode (Salt := Salt) salt), mb)⟩)
    (m : D2SAlgoMemo StmtIn U δ Salt pSpec) : RelTriple (loggedRun
    (hybVMsgImplE oSpecImpl) e (simulateQ (stepInjₚ (eSpec (U := U) StmtIn pSpec δ))
    (((hyb2GImpl (Salt := Salt) (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ)
    ⟨i, (stmt, salt, ems)⟩).run m).run))) (loggedRun (hybVMsgImplFS oSpecImpl) f
    (simulateQ (stepInjₚ (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
    (((CodecBridgeMemo ⟨i, (stmt, salt, ems)⟩).run m).run))) (fun r₂ r₃ => r₂.1.1 = r₃.1.1
    ∧ r₃.1.2 = r₂.1.2.filterMap (entryTranslate? (StmtIn := StmtIn) (U := U)
    (pSpec := pSpec) (δ := δ) (Salt := Salt)) ∧ r₂.2 = e ∧ r₃.2 = f) := by
  classical
  have hkey : EKeyParses (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ)
      ⟨i, (stmt, salt, ems)⟩ := by
    simp [EKeyParses, hparse]
  have htrans : ∀ (ρ : pSpec.Challenge i),
      entryTranslate? (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ)
        (Salt := Salt) (ι := ι) (oSpec := oSpec)
        ⟨Sum.inr (Sum.inl ⟨i, (stmt, salt, ems)⟩), ρ⟩
      = some ⟨Sum.inr (Sum.inl ⟨i, ((stmt, SaltCodec.encode (Salt := Salt) salt), mb)⟩), ρ⟩ := by
    intro ρ
    simp only [entryTranslate?, dite_eq_left hkey, decodeEKey]
    erw [Option.get_of_eq_some _ hparse]
  -- The verifier message-slot atom on both sides.
  have hvmsg := relTriple_loggedRun_query
    (impl₂ := hybVMsgImplE oSpecImpl) (impl₃ := hybVMsgImplFS oSpecImpl)
    (c₂ := e) (c₃ := f) (R := Eq)
    (tr := entryTranslate? (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ) (Salt := Salt))
    (.inr (.inl ⟨i, (stmt, salt, ems)⟩))
    (.inr (.inl ⟨i, ((stmt, SaltCodec.encode (Salt := Salt) salt), mb)⟩))
    (by
      refine relTriple_pure_pure ⟨h_e, ?_, rfl, rfl⟩
      change entryTranslate? ⟨Sum.inr (Sum.inl ⟨i, (stmt, salt, ems)⟩),
        e ⟨i, (stmt, salt, ems)⟩⟩ = some ⟨Sum.inr
          (Sum.inl ⟨i, ((stmt, SaltCodec.encode (Salt := Salt) salt), mb)⟩),
            f ⟨i, ((stmt, SaltCodec.encode (Salt := Salt) salt), mb)⟩⟩
      erw [htrans, h_e])
  rcases hlookup : lookupD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ) (Salt := Salt)
      (pSpec := pSpec) m i stmt (SaltCodec.encode (Salt := Salt) salt) ems with _ | resp
  · -- Couple the common query and preimage sampler, then insert the shared response.
    let finish (a : Vector U (verifierMessageSize (pSpec := pSpec) i)) :=
      some (a, insertD2SAlgoMemo m
        { roundIdx := i, stmt := stmt, salt := SaltCodec.encode (Salt := Salt) salt,
          encodedProverMessages := ems, response := a })
    have hmiss := relTriple_loggedRun_bind (S := Eq)
      (K₂ := fun ρ => simulateQ (stepInjₚ (eSpec (U := U) StmtIn pSpec δ))
        (uniformDeserializePreimage ρ) >>= fun a => pure (finish a))
      (K₃ := fun ρ => simulateQ (stepInjₚ (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
        (uniformDeserializePreimage ρ) >>= fun a => pure (finish a)) hvmsg (fun ρ ρ' hρ => by
          subst hρ
          -- Couple the shared preimage index directly, then store the same response.
          unfold uniformDeserializePreimage sampleFromList
          simp only [HasQuery.instOfMonadLift_query, simulateQ_bind, simulateQ_pure,
            bind_assoc, pure_bind]
          refine relTriple_loggedRun_bind (R := fun (x : Fin _) (y : Fin _) => x = y) ?_ ?_
          · exact relTriple_aux_query (Salt := Salt) oSpecImpl f e (.inr _)
          · rintro a b rfl
            exact relTriple_loggedRun_pure rfl)
    unfold hyb2GImpl d2sCodecBridgeImplMemo d2sCodecBridgeImpl d2sCodecBridgeParseAndQueryF
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hlookup, hparse]
    convert hmiss using 1
    rfl
  · -- A memo hit still issues the same public query; only the cached response is returned.
    have hhit := relTriple_loggedRun_bind (S := Eq) hvmsg
      (fun _ _ _ => relTriple_loggedRun_pure
        (x := some (resp, m)) (y := some (resp, m)) rfl)
    unfold hyb2GImpl d2sCodecBridgeImplMemo d2sCodecBridgeParseAndQueryF
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hlookup, hparse]
    convert hhit using 1
    rfl

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- **§5.8 coupling, step level.**  One `D2SQuery` dispatch step (`d2sQueryImpl`) run on the two
hybrids' `gᵢ`-realizations under coupled carriers `e = patchETable f j` and a *common* memo and
`D2SQueryState`.  The guard-restricted induction `relTriple_loggedRun_inj_stateT_optionT` only
needs the per-query obligations for `d2sGoodQuery` indices, which
`isQueryBoundP_d2sQueryStep_not_goodQuery` (§5.8 step guard) supplies: the single `gᵢ`-query site
is behind the codec-image gate, so every issued `gᵢ`-key parses. -/
lemma relTriple_step (oSpecImpl : QueryImpl oSpec ProbComp)
    (f : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (j : QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P) (m : D2SAlgoMemo StmtIn U δ Salt pSpec) :
    RelTriple (loggedRun (hybVMsgImplE oSpecImpl) (patchETableₚ f j)
    (simulateQ (stepInjₚ (eSpec (U := U) StmtIn pSpec δ))
    ((((d2sQueryImpl (δ := δ) (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
    (gImpl := hyb2GImpl (Salt := Salt) (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ))
    (auxImpl := ⟨fun a => query
    (spec := D2SVerifierMessagePlusUnitOracle (U := U) (eSpec (U := U) StmtIn pSpec δ))
    (Sum.inr a)⟩) q).run st).run m).run))) (loggedRun (hybVMsgImplFS oSpecImpl) f
    (simulateQ (stepInjₚ (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
    ((((d2sQueryImpl (δ := δ) (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
    (gImpl := CodecBridgeMemo) (auxImpl := ⟨fun a => query
    (spec := D2SVerifierMessagePlusUnitOracle (U := U)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
    (Sum.inr a)⟩) q).run st).run m).run))) (fun r₂ r₃ => r₂.1.1 = r₃.1.1
    ∧ r₃.1.2 = r₂.1.2.filterMap (entryTranslate? (StmtIn := StmtIn) (U := U)
    (pSpec := pSpec) (δ := δ) (Salt := Salt)) ∧ r₂.2 = patchETableₚ f j ∧ r₃.2 = f) := by
  classical
  rw [d2sQueryImpl_run_map, d2sQueryImpl_run_map, simulateQ_map, simulateQ_map,
    loggedRun_map, loggedRun_map]
  refine relTriple_map (relTriple_post_mono
    (R := fun r₂ r₃ => r₂.1.1 = r₃.1.1 ∧ r₃.1.2 = r₂.1.2.filterMap entryTranslate? ∧
      r₂.2 = patchETableₚ f j ∧ r₃.2 = f) ?_ ?_)
  · refine relTriple_loggedRun_inj_stateT_optionT _ _ _ _ _ _ _ _ _
      (d2sGoodQuery (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) ?_ _
      (isQueryBoundP_d2sQueryStep_not_goodQuery (δ := δ) (T_H := T_H) (T_P := T_P)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q st) m
    rintro (gkey | aux) hgood mm
    · obtain ⟨i, stmt, salt, ems⟩ := gkey
      have hsome :
          (hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U) i ems).isSome = true :=
        hgood
      refine relTriple_leaf (Salt := Salt) oSpecImpl f _ i stmt salt ems
        ((hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U) i ems).get hsome)
        (Option.some_get hsome).symm ?_ mm
      exact patchETable_apply_parses (δ := δ) (Salt := Salt) f j ⟨i, (stmt, salt, ems)⟩ hsome
    · refine relTriple_loggedRun_bind
        (R := fun (a : ((Unit →ₒ U) + unifSpec).Range aux)
          (b : ((Unit →ₒ U) + unifSpec).Range aux) => a = b) ?_ ?_
      · exact relTriple_aux_query (Salt := Salt) oSpecImpl f _ aux
      · rintro a b rfl
        exact relTriple_loggedRun_pure (x := some (a, mm)) rfl
  · rintro ⟨⟨o₂, w₂⟩, s₂⟩ ⟨⟨o₃, w₃⟩, s₃⟩ ⟨ho, hw, hs₂, hs₃⟩
    exact ⟨congrArg (fun o => o.bind fun p => p.1.map fun a => (a, p.2)) ho,
      hw, hs₂, hs₃⟩

omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U] in
lemma hybVerifierMessageImpl_oSpec_run {κ : Type} {verifierMessageSpec : OracleSpec κ}
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (c : QueryImpl verifierMessageSpec Id) (qo : ι) :
    ((hybVerifierMessageImpl (oSpec := oSpec) (U := U) (verifierMessageSpec := verifierMessageSpec)
    oSpecImpl) (Sum.inl qo)).run c = (do let a ← oSpecImpl qo; pure (a, c)) := by
  simp [hybVerifierMessageImpl]

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt]
  [DecidableEq StmtIn] [SpongeSize U] [VCVCompatible U] in
/-- **§5.8 coupling, ambient-`oSpec` leaf.**  Ambient queries are answered by the same
caller-supplied `oSpecImpl` on both sides and their log entries translate verbatim. -/
lemma relTriple_leaf_oSpec (oSpecImpl : QueryImpl oSpec ProbComp)
    (f : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (e : QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)
    (qo : ι) {β : Type} (g₂ : (oSpec.Range qo) → β) : RelTriple (loggedRun
    (hybVMsgImplE oSpecImpl) e ((liftM (OracleSpec.query
    (spec := oSpec + D2SVerifierMessagePlusUnitOracle (U := U) (eSpec (U := U) StmtIn pSpec δ))
    (Sum.inl qo)) : OracleComp _ _) >>= fun r => (pure (g₂ r) : OracleComp _ _)))
    (loggedRun (hybVMsgImplFS oSpecImpl) f ((liftM (OracleSpec.query
    (spec := oSpec +
      D2SVerifierMessagePlusUnitOracle (U := U) (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
    (Sum.inl qo)) : OracleComp _ _) >>= fun r => (pure (g₂ r) : OracleComp _ _)))
    (fun r₂ r₃ => r₂.1.1 = r₃.1.1
    ∧ r₃.1.2 = r₂.1.2.filterMap (entryTranslate? (StmtIn := StmtIn) (U := U)
    (pSpec := pSpec) (δ := δ) (Salt := Salt)) ∧ r₂.2 = e ∧ r₃.2 = f) := by
  refine relTriple_loggedRun_bind
    (R := fun (a : oSpec.Range qo) (b : oSpec.Range qo) => a = b) ?_ ?_
  · refine relTriple_loggedRun_query _ _ ?_
    rw [hybVerifierMessageImpl_oSpec_run, hybVerifierMessageImpl_oSpec_run]
    refine relTriple_bind (relTriple_refl _) ?_
    rintro x y rfl
    exact relTriple_pure_pure ⟨rfl, rfl, rfl, rfl⟩
  · rintro a b rfl
    exact relTriple_loggedRun_pure rfl

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- **§5.8 coupling, phase level.**  A whole `d2fRaw` phase (prover half or verifier half) of
`hybridGame`, for an arbitrary wide-DSFS computation `comp`: equal outputs (including the
threaded post-run `D2SQueryState` and memo), `entryTranslate?`-related raw logs, and untouched
carriers. -/
lemma relTriple_phase (oSpecImpl : QueryImpl oSpec ProbComp)
    (f : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (j : QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)
    {α : Type} (comp : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P) (m : D2SAlgoMemo StmtIn U δ Salt pSpec) :
    RelTriple (loggedRun (hybVMsgImplE oSpecImpl) (patchETableₚ f j)
    ((((simulateQ (d2fOuterImpl (T_H := T_H) (T_P := T_P)
    (hyb2GImpl (Salt := Salt) (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ)))
    comp).run st).run m).run)) (loggedRun (hybVMsgImplFS oSpecImpl) f
    ((((simulateQ (d2fOuterImpl (T_H := T_H) (T_P := T_P) (CodecBridgeMemo))
    comp).run st).run m).run)) (fun r₂ r₃ => r₂.1.1 = r₃.1.1
    ∧ r₃.1.2 = r₂.1.2.filterMap (entryTranslate? (StmtIn := StmtIn) (U := U)
    (pSpec := pSpec) (δ := δ) (Salt := Salt)) ∧ r₂.2 = patchETableₚ f j ∧ r₃.2 = f) := by
  refine relTriple_loggedRun_stateT₂_optionT _ _ _ _ _ _ _ (fun _ => True) ?_ comp
    (isQueryBoundP_zero_of_forall_not (fun _ => not_not_intro trivial) comp) st m
  rintro (qo | dsq) - qq mm
  · exact relTriple_leaf_oSpec (Salt := Salt) oSpecImpl f _ qo (fun r => some ((r, qq), mm))
  · exact relTriple_step (T_H := T_H) (T_P := T_P) (Salt := Salt) oSpecImpl f j dsq qq mm

end HybCoupling

/-! ### `Hyb₂` / `Hyb₃` assembly (Claim 5.23)

The public claim needs no sampler assumption: this proof section selects the canonical sampler
derived from `VCVCompatible U`, exactly as `hyb2` and `hyb3` do at their API boundaries. -/

section HybAssembly

open OracleComp.ProgramLogic.Relational

local instance hybAssemblySampleableType : SampleableType U :=
  (SampleableType.ofFintype _)

omit [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible StmtIn] in
/-- **`hybridGame` as a base-monad bind chain.**  Every statement of the Figure 4 skeleton is a
`liftM`-ed base-monad run, so `OptionT.run` of the whole game is the prover-phase run followed by
a `match` on its `Option` result: on prover abort the game HALTS (`pure none` — the halt-on-abort
convention of [CO25, §5.6, proof of Lemma 5.8]); on success the verifier phase runs and returns
its decision as an in-band `Option StmtOut`.  Thus rejection preserves the statement, NARG string,
and trace.  This is the
form the `relTriple_simRun_*` calculus descends through. -/
lemma hybridGame_run_eq
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    {M : Type} [Inhabited M]
    (gImpl : GImplₚ verifierMessageSpec M)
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
              (filterLogₚ pr.2).map
                  (fun e => (SourceTag.prover, e))
                ++ (filterLogₚ vr.2).map
                  (fun e => (SourceTag.verifier, e)))) := by
  rw [hybridGame_run_eq_prover_verifier_bind]
  refine bind_congr fun pr => ?_
  obtain ⟨o, log⟩ := pr
  cases o with
  | none => rfl
  | some p =>
    refine bind_congr fun vr => ?_
    obtain ⟨vo, vlog⟩ := vr
    cases vo <;> rfl

/-- Output relation carried by the two coupled `hybridGame` runs: both abort, or both return the
same statement / output statement / NARG string with `Hyb₂`'s line-4 trace map sending the
`Hyb₂` trace to the `Hyb₃` trace. -/
def hybOutRel (o₂ : Option (StmtIn × Option StmtOut × DSFSTypedNARGStringₚ δ ×
    TaggedQueryLog (oSpec + eSpec (U := U) StmtIn pSpec δ)))
    (o₃ : Option (StmtIn × Option StmtOut × DSFSTypedNARGStringₚ δ ×
    TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec))) : Prop :=
  (o₂ = none ∧ o₃ = none) ∨
    ∃ x so pr tr₂ tr₃, o₂ = some (x, so, pr, tr₂) ∧ o₃ = some (x, so, pr, tr₃) ∧
      hyb2TraceTranslationₚ tr₂ = pure tr₃

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- **§5.8 coupling, game level.**  With the two carriers coupled (`e = patchETable f j`), the
whole Figure 4 skeleton run under `Hyb₂`'s handler and under `Hyb₃`'s handler produces
`hybOutRel`-related outputs and leaves both carriers untouched.  Two applications of
`relTriple_phase` (prover half, then verifier half threading the *shared* memo `tr_i`, which the
prover half proves equal on both sides) plus the unconditional trace identity
`hyb2TraceTranslation_append_filter_translate`. -/
lemma relTriple_hybridGame (oSpecImpl : QueryImpl oSpec ProbComp)
    (f : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (j : QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    RelTriple ((simulateQ (hybVMsgImplE oSpecImpl)
    ((hybridGame (T_H := T_H) (T_P := T_P) (δ := δ) (StmtOut := StmtOut)
    (hyb2GImpl (Salt := Salt) (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ))
    V P).run)).run (patchETableₚ f j)) ((simulateQ (hybVMsgImplFS oSpecImpl)
    ((hybridGame (T_H := T_H) (T_P := T_P) (δ := δ) (StmtOut := StmtOut)
    (CodecBridgeMemo) V P).run)).run f) (fun r₂ r₃ => hybOutRel (Salt := Salt) r₂.1 r₃.1
    ∧ r₂.2 = patchETableₚ f j ∧ r₃.2 = f) := by
  rw [hybridGame_run_eq, hybridGame_run_eq]
  refine relTriple_simRun_bind
    (R := fun a b => a.1 = b.1 ∧ b.2 = a.2.filterMap (entryTranslate? (StmtIn := StmtIn)
      (U := U) (pSpec := pSpec) (δ := δ) (Salt := Salt)))
    (relTriple_post_mono
      (relTriple_phase (T_H := T_H) (T_P := T_P) (Salt := Salt) oSpecImpl f j P default default)
      (by rintro x y ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩)) ?_
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨hval, hlog⟩
  dsimp only at hval hlog
  subst hval
  rcases a1 with _ | t
  · -- Prover abort: both games HALT symmetrically (`pure none` — halt-on-abort convention).
    exact relTriple_simRun_pure (Or.inl ⟨rfl, rfl⟩)
  · refine relTriple_simRun_bind
      (R := fun a b => a.1 = b.1 ∧ b.2 = a.2.filterMap (entryTranslate? (StmtIn := StmtIn)
        (U := U) (pSpec := pSpec) (δ := δ) (Salt := Salt)))
      (relTriple_post_mono
        (relTriple_phase (T_H := T_H) (T_P := T_P) (Salt := Salt) oSpecImpl f j
          (runForwardVerifierWide δ V t.1.1.1 t.1.1.2) t.1.2 t.2)
        (by rintro x y ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩)) ?_
    rintro ⟨c1, c2⟩ ⟨d1, d2⟩ ⟨hval2, hlog2⟩
    dsimp only at hval2 hlog2
    subst hval2
    subst hlog
    subst hlog2
    exact relTriple_simRun_pure (Or.inr ⟨_, _, _, _, _, rfl, rfl,
      hyb2TraceTranslation_append_filter_translate (Salt := Salt) a2 c2⟩)

omit [DecidableEq StmtIn] [SpongeSize U] in
/-- **§5.8 coupling, carrier level (Claim 5.23 head swap).**  `Hyb₂`'s eager `e ← 𝒟_e` and
`Hyb₃`'s eager `f ← 𝒟_IP_salted` are coupled so that `e = patchETable f j` for some junk table
`j`: the coupling samples `(f, j)` jointly, `evalDist_patchETable` gives the `Hyb₂` marginal and
an independent-dummy-sample argument gives the `Hyb₃` marginal. -/
lemma relTriple_hybInit : RelTriple
    (D_e.sample (U := U) StmtIn pSpec δ)
    (D_IP_salted.sample (StmtIn := StmtIn) (Salt := Salt) pSpec)
    (fun e f => ∃ j, e = patchETableₚ f j) := by
  have hcore : RelTriple
      ((do
        let f ← OracleReduction.sampleFiatShamirChallengeTable (StmtIn × Salt) pSpec
        let j ← $ᵗ (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)
        pure (patchETable (δ := δ) f j) : ProbComp _))
      ((do
        let f ← OracleReduction.sampleFiatShamirChallengeTable (StmtIn × Salt) pSpec
        let _ ← $ᵗ (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id)
        pure f : ProbComp _))
      (fun e f => ∃ j, e = patchETableₚ f j) := by
    refine relTriple_bind (relTriple_refl _) ?_
    rintro f f' hf
    subst hf
    refine relTriple_bind (relTriple_refl _) ?_
    rintro j j' hj
    subst hj
    exact relTriple_pure_pure ⟨j, rfl⟩
  refine relTriple_of_evalDistEq_left (evalDistEq_iff_evalDist_eq.mpr ?_).symm
    (relTriple_of_evalDistEq_right (evalDistEq_iff_evalDist_eq.mpr ?_) hcore)
  · exact evalDist_patchETable (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ)
      (Salt := Salt)
  · let : MeasurableSpace (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) := ⊤
    refine (evalDist_bind_congr _ _ (fun f => pure f) fun f =>
      OracleComp.evalDist_bind_const _ _).trans ?_
    rw [bind_pure]
    exact SampleableType.evalDist_uniformSample_inst_irrel _ _

omit [SpongeSize U] in
/-- **[CO25, Claim 5.23]**
`Δ(Hyb_2, Hyb_3) = 0`. The paper distinguishes encoded vs. decoded query format only;
distributions are identical (`φ_i` injective). Stated as exact equality (= 0), matching
the paper's "perfect indistinguishability" wording.

**Proof [CO25, §5.8, Claim 5.23].**  Couple the two carriers (`e := patchETable f j`,
`relTriple_hybInit`), run the coupled Figure 4 skeleton (`relTriple_hybridGame`: equal outputs,
`entryTranslate?`-related raw logs), and observe that `Hyb₂`'s line-4 map `φ⁻¹` sends the `Hyb₂`
trace exactly to `Hyb₃`'s (identity-mapped) trace.  Every step is a relational triple with the
equality postcondition, so the two output distributions coincide. -/
theorem discreteTVDist_hyb2_hyb3_eq_zero
    {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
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
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) :
    discreteTVDist
      (hyb2 (δ := δ) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (Salt := Salt)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver)
      (hyb3 (δ := δ) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (Salt := Salt)
        (pSpec := pSpec) (U := U) oSpecImpl V maliciousProver) = 0 := by
  refine discreteTVDist.eq_zero_of_evalDistEq (evalDistEq_of_relTriple_eqRel ?_)
  unfold hyb2 hyb3 hybridGameDist
  refine relTriple_bind (relTriple_hybInit (Salt := Salt)) ?_
  rintro e f ⟨j, rfl⟩
  rw [stateT_run'_eq_map, stateT_run'_eq_map]
  refine relTriple_bind
    (relTriple_map (f := Prod.fst) (g := Prod.fst)
      (relTriple_post_mono
        (relTriple_hybridGame (T_H := T_H) (T_P := T_P) (Salt := Salt)
          oSpecImpl f j V maliciousProver)
        (fun _ _ h => h.1))) ?_
  rintro o₂ o₃ (⟨rfl, rfl⟩ | ⟨x, so, pr, tr₂, tr₃, rfl, rfl, htr⟩)
  · exact relTriple_pure_pure rfl
  · have h₂ : runHybridTraceMap (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
        (U := U) (Salt := Salt)
        (hyb2TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) tr₂ = pure (some tr₃) := by
      unfold runHybridTraceMap
      rw [htr]
      simp only [OptionT.run_pure, simulateQ_pure]
    have h₃ : runHybridTraceMap (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
        (U := U) (Salt := Salt)
        (hyb3TraceTranslation (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U)) tr₃ = pure (some tr₃) := by
      unfold runHybridTraceMap hyb3TraceTranslation
      simp only [OptionT.run_pure, simulateQ_pure]
    dsimp only
    rw [h₂, h₃]
    simp only [pure_bind]
    exact relTriple_pure_pure rfl

end HybAssembly

end

end DuplexSpongeFS.KeyLemma
