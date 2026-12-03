/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.LazySampling
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.ProgramLogic.Relational.LoggedRun

/-!
# The `Hyb₁.₅ ≡𝒟 lazy-Hyb₂` bisimulation ([CO25, Claim 5.22], obligation (D))

This file proves the exact distributional equality between
* the `Hyb₁.₅` game — `hybridGameDist` over the `gSpec` surface with the lazily-caching
  fiber-of-uniform handler `hybFiberCacheImpl` and the pass-through `gᵢ`-realization
  `hyb1GImpl` (inner state `PUnit`), post-processed by `hyb1TraceTranslation`; and
* the lazy `Hyb₂` game — `hybridGameDist` over the `eSpec` surface with the lazily-caching
  uniform handler `hybVerifierMessageCacheImpl` and the memoized realization `hyb2GImpl`
  (inner state `D2SAlgoMemo`), post-processed by `hyb2TraceTranslation`,

which is exactly the `hBisim` hypothesis of
`hyb1_hyb2_indistinguishability_of_verifier_bisim_budget`
(`Hyb1Hyb2/Reduction.lean`).

The proof is a relational bisimulation with the joint coupling invariant `hyb12Rel`
(`Hyb₂`'s memo mirrors `Hyb₁.₅`'s `gSpec` cache; `Hyb₂`'s `eSpec` cache is its
entry-wise decode) threaded through the phase-level induction
`relTriple_loggedRun_stateT₂_optionT_of_rel_proj`.  The two raw query logs are related by
the projection pair (`hyb1BisimProj`, `hyb2BisimProj`): auxiliary-slot entries — including
`Hyb₂`'s in-game `ψ⁻¹` unit-sampling, which `Hyb₁.₅` performs *inside* its handler — are
dropped, and the surviving verifier message entries are identified through the per-entry decode
`gToELogEntry` (the log half `hyb1TraceTranslation_eq_hyb2TraceTranslation_map` then makes the two
line-4 traces literally equal).
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open OracleComp.UniformPreimage DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage
open OracleComp.ProgramLogic.Relational

namespace DuplexSpongeFS.KeyLemma

noncomputable section

section Projections

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U]
  [codec : Codec pSpec U]
  {δ : Nat}

/-- Raw-log projection for the `Hyb₁.₅` (wide `gSpec`) side: drop the auxiliary
`(Unit →ₒ U) + unifSpec` entries, keep `oSpec` entries verbatim and decode verifier message entries
via `gToELogEntry`, landing in the filtered `oSpec + eSpec` entry type. -/
def hyb1BisimProj (e : (t : (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
    (gSpec (U := U) StmtIn pSpec δ)).Domain) × (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
    (gSpec (U := U) StmtIn pSpec δ)).Range t) :
    Option ((t : (oSpec + eSpec (U := U) StmtIn pSpec δ).Domain) ×
    (oSpec + eSpec (U := U) StmtIn pSpec δ).Range t) :=
  match e with
  | ⟨.inl q, r⟩ => some (gToELogEntry (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
      (U := U) (δ := δ) ⟨.inl q, r⟩)
  | ⟨.inr (.inl q), r⟩ => some (gToELogEntry (oSpec := oSpec) (StmtIn := StmtIn)
      (pSpec := pSpec) (U := U) (δ := δ) ⟨.inr q, r⟩)
  | ⟨.inr (.inr _), _⟩ => none

/-- Raw-log projection for the lazy-`Hyb₂` (wide `eSpec`) side: drop the auxiliary
`(Unit →ₒ U) + unifSpec` entries (in particular the in-game `ψ⁻¹` unit-sampling), keep the
rest. -/
def hyb2BisimProj (e : (t : (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
    (eSpec (U := U) StmtIn pSpec δ)).Domain) × (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
    (eSpec (U := U) StmtIn pSpec δ)).Range t) :
    Option ((t : (oSpec + eSpec (U := U) StmtIn pSpec δ).Domain) ×
    (oSpec + eSpec (U := U) StmtIn pSpec δ).Range t) :=
  match e with
  | ⟨.inl q, r⟩ => some ⟨.inl q, r⟩
  | ⟨.inr (.inl q), r⟩ => some ⟨.inr q, r⟩
  | ⟨.inr (.inr _), _⟩ => none

omit [SpongeSize U] in
/-- `hyb2BisimProj` is exactly the per-entry function of
`filterD2SVerifierMessagePlusUnitQueryLog` on the `eSpec` side. -/
lemma filterMap_hyb2BisimProj (log : QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
    (eSpec (U := U) StmtIn pSpec δ))) :
    log.filterMap (hyb2BisimProj (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
    (U := U) (δ := δ)) =
      filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log := by
  refine List.filterMap_congr fun e _ => ?_
  obtain ⟨q, r⟩ := e
  rcases q with q | q | q <;> rfl

omit [SpongeSize U] in
/-- `hyb1BisimProj` is the `gSpec`-side filter followed by the per-entry decode. -/
lemma filterMap_hyb1BisimProj (log : QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
    (gSpec (U := U) StmtIn pSpec δ))) :
    log.filterMap (hyb1BisimProj (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
    (U := U) (δ := δ)) =
      (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log).map
        (gToELogEntry (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) := by
  rw [filterD2SVerifierMessagePlusUnitQueryLog, List.map_filterMap]
  refine List.filterMap_congr fun e _ => ?_
  obtain ⟨q, r⟩ := e
  rcases q with q | q | q <;> rfl

end Projections

section Invariant

variable {n : ℕ} {pSpec : ProtocolSpec n}
  {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]

noncomputable local instance bisimulationSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

/-- **The Claim 5.22 coupling invariant** between the `Hyb₁.₅` handler cache and the
lazy-`Hyb₂` memo/cache pair:
* `Hyb₂`'s `tr_i` memo stores exactly the entries of `Hyb₁.₅`'s `gSpec` cache
  (`lookupD2SAlgoMemo` at the binarized key agrees with the cache), and
* `Hyb₂`'s `eSpec` cache is the entry-wise decode of `Hyb₁.₅`'s cache. -/
def hyb12Rel (p₂ : PUnit.{1} × (gSpec (U := U) StmtIn pSpec δ).QueryCache)
    (p₃ : D2SAlgoMemo StmtIn U δ Salt pSpec × (eSpec (U := U) StmtIn pSpec δ).QueryCache) : Prop :=
  ∀ q : (gSpec (U := U) StmtIn pSpec δ).Domain,
    lookupD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ) (Salt := Salt) (pSpec := pSpec)
        p₃.1 q.1 q.2.1 (SaltCodec.encode (U := U) (δ := δ) (Salt := Salt) q.2.2.1) q.2.2.2
      = p₂.2 q ∧
    p₃.2 q = (p₂.2 q).map
      (fun (v : Vector U (verifierMessageSize (pSpec := pSpec) q.1)) =>
        (Deserialize.deserialize v : pSpec.Challenge q.1))

omit [SpongeSize U] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Challenge i)]
  [∀ i, VCVCompatible (pSpec.Message i)] in
/-- The invariant holds at the initial states (empty caches, empty memo). -/
lemma hyb12Rel_init : hyb12Rel (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ) (Salt := Salt)
    (PUnit.unit, ∅) (([] : D2SAlgoMemo StmtIn U δ Salt pSpec), ∅) := by
  unfold hyb12Rel
  refine fun q => ⟨rfl, rfl⟩


end Invariant

section StepCoupling

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]

noncomputable local instance stepCouplingSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

-- NOTE (integration/claims-5.8): this file's own copy of `stepInj` (ported from the
-- claim/5_23 track) was deleted at integration; `Hyb2Hyb3Indistinguishability.stepInj`,
-- identical and
-- now transitively imported, serves all uses.

variable {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

-- Statement shorthands for this section's pinned spellings;
-- see `Security/KeyLemma/README.md`.
local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "stepInjₚ" => stepInj (oSpec := oSpec) (U := U)
local notation "hyb12Relₚ" => hyb12Rel (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ)
  (Salt := Salt)
local notation "lookupMemoₚ" => lookupD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ)
  (Salt := Salt) (pSpec := pSpec)
local notation "insertMemoₚ" => insertD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ)
  (Salt := Salt) (pSpec := pSpec)
local notation "encodeSaltₚ" => SaltCodec.encode (U := U) (δ := δ) (Salt := Salt)
local notation "deserPreFinₚ" => deserializePreimageFinset (pSpec := pSpec) (U := U)
local notation "hyb1BisimProjₚ" => hyb1BisimProj (oSpec := oSpec) (StmtIn := StmtIn)
  (pSpec := pSpec) (U := U) (δ := δ)
local notation "hyb2BisimProjₚ" => hyb2BisimProj (oSpec := oSpec) (StmtIn := StmtIn)
  (pSpec := pSpec) (U := U) (δ := δ)
local notation "d2fOuterImplₚ" => d2fOuterImpl (T_H := T_H) (T_P := T_P) (oSpec := oSpec)
local notation "hyb2GImplₚ" => hyb2GImpl (Salt := Salt) (StmtIn := StmtIn) (U := U)
  (pSpec := pSpec) (δ := δ)
local notation "hyb1GImplₚ" => hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "GImplₚ" => GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U] in
/-- `d2fOuterImpl` on the ambient slot: a single wide query, states untouched. -/
lemma d2fOuterImpl_inl_run {κ : Type} {verifierMessageSpec : OracleSpec κ} {M : Type}
    (gImpl : GImplₚ verifierMessageSpec M) (qo : ι) (st : QState) (m : M) :
    (((d2fOuterImplₚ gImpl (.inl qo)).run st).run m).run = (liftM (OracleSpec.query
    (spec := oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
    (Sum.inl qo)) : OracleComp _ _) >>= fun r => pure (some ((r, st), m)) := rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U] in
/-- `d2fOuterImpl` on the duplex-sponge slot: the compiled narrow `d2sQueryImpl` step,
injected into the wide spec by `stepInj`. -/
lemma d2fOuterImpl_inr_run {κ : Type} {verifierMessageSpec : OracleSpec κ} {M : Type}
    (gImpl : GImplₚ verifierMessageSpec M) (dsq : (duplexSpongeOracle StmtIn U).Domain)
    (st : QState) (m : M) : (((d2fOuterImplₚ gImpl (.inr dsq)).run st).run m).run
    = simulateQ (stepInjₚ verifierMessageSpec) ((((d2sQueryImpl (δ := δ) (T_H := T_H) (T_P := T_P)
    (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (gImpl := gImpl) (auxImpl := ⟨fun aux =>
    query (spec := D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
    (Sum.inr aux)⟩) dsq).run st).run m).run) := rfl

/-! ### Fiber-pick vocabulary

Both handlers realize the `ψ⁻¹` fiber draw as a `unifSpec` index into
`(deserializePreimageFinset y).toList`; `fiberPick` names the picked element so the two
sides' values can be identified after coupling the index draws. -/

/-- The element of the `ψ⁻¹`-fiber list picked by a `unifSpec` answer. -/
def fiberPick (i : pSpec.ChallengeIdx) (y : pSpec.Challenge i)
    (u : Fin (((deserPreFinₚ y).toList.length - 1) + 1)) :
    Vector U (verifierMessageSize (pSpec := pSpec) i) :=
  (deserPreFinₚ y).toList.get
    ⟨u.1, by
      have hpos : 0 < (deserPreFinₚ y).toList.length :=
        List.length_pos_iff_ne_nil.mpr
          (deserializePreimageFinset_toList_ne_nil (pSpec := pSpec) (U := U) y)
      have := u.2
      omega⟩

local notation "fiberPickₚ" => fiberPick (pSpec := pSpec) (U := U)

omit [SpongeUnit U] [SpongeSize U] [∀ i, VCVCompatible (pSpec.Message i)] [DecidableEq U] in
/-- The fiber pick decodes to the verifier message it was drawn for. -/
lemma deserialize_fiberPick (i : pSpec.ChallengeIdx) (y : pSpec.Challenge i)
    (u : Fin (((deserPreFinₚ y).toList.length - 1) + 1)) :
    (Deserialize.deserialize (fiberPickₚ i y u) : pSpec.Challenge i) = y := by
  have hmem : fiberPickₚ i y u
      ∈ (deserPreFinₚ y).toList :=
    List.get_mem _ _
  rw [Finset.mem_toList] at hmem
  exact (mem_deserializePreimageFinset_decode (pSpec := pSpec) (U := U) y _).mp hmem

omit [SpongeUnit U] [SpongeSize U] [∀ i, VCVCompatible (pSpec.Message i)] [DecidableEq U] in
/-- `probFiberSample` as an explicit index draw plus pick. -/
lemma probFiberSample_eq_fiberPick (i : pSpec.ChallengeIdx) (y : pSpec.Challenge i) :
    probFiberSample (pSpec := pSpec) (U := U) i y = (query (spec := unifSpec)
    ((deserPreFinₚ y).toList.length - 1) : ProbComp _) >>= fun u => pure (fiberPickₚ i y u) := rfl

section LeafCoupling

variable (oSpecImpl : QueryImpl oSpec ProbComp)

/-- Shorthand for the two wide specs of the coupling. -/
local notation "WideG" => oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
  (gSpec (U := U) StmtIn pSpec δ)
local notation "WideE" => oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
  (eSpec (U := U) StmtIn pSpec δ)

omit [VCVCompatible StmtIn] [SpongeSize U] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Left-side `gᵢ`-leaf, fully run: one handler call at the verifier message slot plus its log
entry. -/
private lemma loggedRun_hyb1GImpl_gSlot (gq : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (c₂ : (gSpec (U := U) StmtIn pSpec δ).QueryCache) (m₂ : PUnit.{1}) :
    loggedRun (hybFiberCacheImpl (U := U) oSpecImpl) c₂
    (simulateQ (stepInjₚ (gSpec (U := U) StmtIn pSpec δ)) (((hyb1GImplₚ gq).run m₂).run))
    = ((hybFiberCacheImpl (U := U) oSpecImpl (.inr (.inl gq))).run c₂) >>= fun r =>
    pure ((some (r.1, m₂), [⟨Sum.inr (Sum.inl gq), r.1⟩]), r.2) := by
  simp only [hyb1GImpl, StateT.run_lift, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
    Option.elimM, Option.elim_some, bind_assoc, pure_bind, simulateQ_bind, simulateQ_query,
    simulateQ_pure, HasQuery.instOfMonadLift_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map,
    loggedRun_bind, loggedRun_query, loggedRun_pure, map_pure, List.append_nil, stepInj]

omit [VCVCompatible StmtIn] [SpongeSize U] [∀ i, VCVCompatible (pSpec.Message i)]
  [VCVCompatible Salt] in
/-- Right-side `gᵢ`-leaf on a memo hit, fully run. -/
private lemma loggedRun_hyb2GImpl_gSlot_hit (gq : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (c₃ : (eSpec (U := U) StmtIn pSpec δ).QueryCache) (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (rhoHat : Vector U (verifierMessageSize (pSpec := pSpec) gq.1))
    (hmemo : lookupMemoₚ memo gq.1 gq.2.1 (encodeSaltₚ gq.2.2.1) gq.2.2.2 = some rhoHat) :
    loggedRun (hybVerifierMessageCacheImpl (U := U) oSpecImpl) c₃
    (simulateQ (stepInjₚ (eSpec (U := U) StmtIn pSpec δ)) (((hyb2GImplₚ gq).run memo).run))
    = ((hybVerifierMessageCacheImpl (U := U) oSpecImpl (.inr (.inl gq))).run c₃) >>= fun r =>
    pure ((some (rhoHat, memo), [⟨Sum.inr (Sum.inl gq), r.1⟩]), r.2) := by
  rw [hyb2GImpl_run_hit (Salt := Salt) gq memo rhoHat hmemo]
  simp only [OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, Option.elimM,
    Option.elim_some, bind_assoc, pure_bind, simulateQ_bind, simulateQ_query,
    simulateQ_pure, HasQuery.instOfMonadLift_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map,
    stepInj, loggedRun_bind, loggedRun_query, loggedRun_pure, map_pure, List.append_nil]
  rfl

omit [VCVCompatible StmtIn] [SpongeSize U] [∀ i, VCVCompatible (pSpec.Message i)]
  [VCVCompatible Salt] in
/-- Right-side `gᵢ`-leaf on a memo miss, fully run: verifier message-slot handler call, `unifSpec`
handler call for the `ψ⁻¹` index, memo insert. -/
private lemma loggedRun_hyb2GImpl_gSlot_miss (gq : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (c₃ : (eSpec (U := U) StmtIn pSpec δ).QueryCache) (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (hmemo : lookupMemoₚ memo gq.1 gq.2.1 (encodeSaltₚ gq.2.2.1) gq.2.2.2 = none) :
    loggedRun (hybVerifierMessageCacheImpl (U := U) oSpecImpl) c₃
    (simulateQ (stepInjₚ (eSpec (U := U) StmtIn pSpec δ)) (((hyb2GImplₚ gq).run memo).run))
    = ((hybVerifierMessageCacheImpl (U := U) oSpecImpl (.inr (.inl gq))).run c₃) >>= fun r =>
    ((hybVerifierMessageCacheImpl (U := U) oSpecImpl
      (.inr (.inr (.inr ((deserPreFinₚ r.1).toList.length - 1))))).run r.2) >>= fun r' =>
    pure ((some (fiberPickₚ gq.1 r.1 r'.1, insertMemoₚ memo
    ⟨gq.1, gq.2.1, encodeSaltₚ gq.2.2.1, gq.2.2.2, fiberPickₚ gq.1 r.1 r'.1⟩),
    [⟨Sum.inr (Sum.inl gq), r.1⟩, ⟨Sum.inr (Sum.inr (Sum.inr
    ((deserPreFinₚ r.1).toList.length - 1))), r'.1⟩]), r'.2) := by
  rw [hyb2GImpl_run_miss (Salt := Salt) gq memo hmemo]
  simp only [uniformDeserializePreimage, sampleFromList, OptionT.run_bind, OptionT.run_lift,
    OptionT.run_pure, Option.elimM, Option.elim_some, bind_assoc, pure_bind, simulateQ_bind,
    simulateQ_query, simulateQ_pure, HasQuery.instOfMonadLift_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map,
    stepInj, loggedRun_bind, loggedRun_query, loggedRun_pure, map_pure, List.append_nil,
    List.cons_append, List.nil_append]
  refine bind_congr fun rr => ?_
  rw [map_bind]
  refine bind_congr fun r' => ?_
  rw [map_pure]
  rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeSize U]
  [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Message i)] [VCVCompatible Salt]
  [DecidableEq StmtIn] [DecidableEq U] in
/-- Distinct `gSpec` keys have distinct memo keys (salt binarization is injective). -/
private lemma memoKey_ne_of_ne {q q' : (gSpec (U := U) StmtIn pSpec δ).Domain} (hq : q' ≠ q) :
    (⟨q.1, q.2.1, encodeSaltₚ q.2.2.1, q.2.2.2⟩ :
      D2SAlgoMemoKey StmtIn U Salt pSpec) ≠
        ⟨q'.1, q'.2.1, encodeSaltₚ q'.2.2.1, q'.2.2.2⟩ := by
  intro h
  apply hq
  obtain ⟨i, stmt, salt, msgs⟩ := q
  obtain ⟨i', stmt', salt', msgs'⟩ := q'
  dsimp only at h
  obtain ⟨h, htail⟩ := Sigma.mk.inj_iff.mp h
  cases h
  have htail' : (stmt, encodeSaltₚ salt, msgs) = (stmt', encodeSaltₚ salt', msgs') :=
    eq_of_heq htail
  have hsalt : salt = salt' := SaltCodec.encode_injective (congrArg (fun t => t.2.1) htail')
  have hstmt := congrArg Prod.fst htail'
  have hmsgs := congrArg (fun t => t.2.2) htail'
  dsimp only at hstmt hmsgs
  subst stmt'; subst salt'; subst msgs'
  rfl

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
omit [∀ i, VCVCompatible (pSpec.Challenge i)] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] in
/-- **Invariant preservation on a coupled fresh draw**: caching `v` on the `Hyb₁.₅` side and
`(y, memoized v)` on the lazy-`Hyb₂` side (with `ψ v = y`) re-establishes `hyb12Rel`. -/
lemma hyb12Rel_update (m₂ : PUnit.{1}) (c₂ : (gSpec (U := U) StmtIn pSpec δ).QueryCache)
    (memo : D2SAlgoMemo StmtIn U δ Salt pSpec) (c₃ : (eSpec (U := U) StmtIn pSpec δ).QueryCache)
    (hR : hyb12Relₚ (m₂, c₂) (memo, c₃)) (q : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (hc : c₂ q = none) (y : pSpec.Challenge q.1)
    (v : Vector U (verifierMessageSize (pSpec := pSpec) q.1))
    (hdec : (Deserialize.deserialize v : pSpec.Challenge q.1) = y) : hyb12Relₚ
    (m₂, c₂.cacheQuery q v) (insertMemoₚ memo ⟨q.1, q.2.1, encodeSaltₚ q.2.2.1,
    q.2.2.2, v⟩, c₃.cacheQuery q y) := by
  unfold hyb12Rel at hR ⊢
  intro q'
  dsimp only
  by_cases hq : q' = q
  · subst hq
    have hmiss : lookupMemoₚ memo q'.1 q'.2.1
        (encodeSaltₚ q'.2.2.1) q'.2.2.2 = none :=
      (hR q').1.trans hc
    refine ⟨?_, ?_⟩
    · erw [@QueryCache.cacheQuery_self _ _ _]
      classical
      rw [lookupD2SAlgoMemo_eq_dlookup] at hmiss
      simp [insertD2SAlgoMemo, lookupD2SAlgoMemo_eq_dlookup, hmiss,
        D2SAlgoMemoEntry.toSigma]
      rfl
    · erw [@QueryCache.cacheQuery_self _ _ _, @QueryCache.cacheQuery_self _ _ _]; rw [← hdec]
      rfl
  · refine ⟨?_, ?_⟩
    · erw [@QueryCache.cacheQuery_of_ne _ _ _ _ _ _ _ hq]
      classical
      erw [insertD2SAlgoMemo, lookupD2SAlgoMemo_eq_dlookup, List.map_append,
        List.dlookup_append]
      simp only [List.map_cons, List.map_nil, D2SAlgoMemoEntry.toSigma,
        List.dlookup, memoKey_ne_of_ne hq, ↓reduceDIte, Option.or_none]
      rw [← lookupD2SAlgoMemo_eq_dlookup]
      exact (hR q').1
    · erw [@QueryCache.cacheQuery_of_ne _ _ _ c₃ _ _ y hq]
      erw [@QueryCache.cacheQuery_of_ne _ _ _ c₂ _ _ v hq]
      exact (hR q').2

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
omit [SpongeSize U] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- **The `gᵢ`-slot leaf coupling**: at `hyb12Rel`-related states, the `Hyb₁.₅` and
lazy-`Hyb₂` realizations of one `gᵢ`-query couple exactly — identical answers, projected
logs equal, invariant re-established. -/
theorem relTriple_gSlot (gq : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (m₂ : PUnit.{1}) (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (c₂ : (gSpec (U := U) StmtIn pSpec δ).QueryCache)
    (c₃ : (eSpec (U := U) StmtIn pSpec δ).QueryCache) (hR : hyb12Relₚ (m₂, c₂) (memo, c₃)) :
    RelTriple (loggedRun (hybFiberCacheImpl (U := U) oSpecImpl) c₂
    (simulateQ (stepInjₚ (gSpec (U := U) StmtIn pSpec δ)) (((hyb1GImplₚ gq).run m₂).run)))
    (loggedRun (hybVerifierMessageCacheImpl (U := U) oSpecImpl) c₃
    (simulateQ (stepInjₚ (eSpec (U := U) StmtIn pSpec δ)) (((hyb2GImplₚ gq).run memo).run)))
    (LoggedRunProjPost₁ (hyb12Relₚ) (hyb1BisimProjₚ) (hyb2BisimProjₚ)) := by
  rw [loggedRun_hyb1GImpl_gSlot]
  rcases hc : c₂ gq with _ | v
  · -- coupled fresh draw
    have hmiss : lookupMemoₚ memo gq.1 gq.2.1
        (encodeSaltₚ gq.2.2.1) gq.2.2.2 = none :=
      (hR gq).1.trans hc
    have hc₃ : c₃ gq = none := by
      have h := (hR gq).2
      dsimp only at h
      rw [hc] at h
      exact h
    rw [loggedRun_hyb2GImpl_gSlot_miss oSpecImpl gq c₃ memo hmiss]
    simp only [hybFiberCacheImpl_run_verifierMessageSlot_none oSpecImpl gq c₂ hc,
      hybVerifierMessageCacheImpl_run_verifierMessageSlot_none oSpecImpl gq c₃ hc₃,
      probFiberSample_eq_fiberPick, hybVerifierMessageCacheImpl_run_unifSlot,
      bind_assoc, pure_bind]
    refine relTriple_bind (relTriple_refl _) ?_
    intro y y' hy
    subst hy
    refine relTriple_bind (relTriple_refl _) ?_
    intro u u' hu
    subst hu
    refine relTriple_pure_pure ⟨?_, ?_⟩
    · simp only [List.filterMap, hyb1BisimProj, hyb2BisimProj, gToELogEntry,
        deserialize_fiberPick]
      rfl
    · exact Or.inr ⟨_, _, _, rfl, rfl,
        hyb12Rel_update m₂ c₂ memo c₃ hR gq hc y _ (deserialize_fiberPick gq.1 y u)⟩
  · -- coupled cache/memo hit
    have hhit : lookupMemoₚ memo gq.1 gq.2.1
        (encodeSaltₚ gq.2.2.1) gq.2.2.2 = some v :=
      (hR gq).1.trans hc
    have hc₃ := (hR gq).2
    dsimp only at hc₃
    rw [hc] at hc₃
    rw [loggedRun_hyb2GImpl_gSlot_hit oSpecImpl gq c₃ memo v hhit,
      hybFiberCacheImpl_run_verifierMessageSlot_some oSpecImpl gq c₂ v hc,
      hybVerifierMessageCacheImpl_run_verifierMessageSlot_some oSpecImpl gq c₃ _ hc₃]
    simp only [pure_bind]
    refine relTriple_pure_pure ⟨?_, ?_⟩
    · simp only [List.filterMap, hyb1BisimProj, hyb2BisimProj, gToELogEntry]
      rfl
    · exact Or.inr ⟨v, m₂, memo, rfl, rfl, hR⟩

omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U] in
/-- Auxiliary-slot query of the step tower, fully run under any wide handler: one handler
call at the injected auxiliary slot plus its log entry, inner state untouched. -/
private lemma loggedRun_stepInj_auxQuery {κ : Type} (cs : OracleSpec κ) {σ M : Type}
    (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) cs) (StateT σ ProbComp))
    (c : σ) (m : M) (aux : ((Unit →ₒ U) + unifSpec).Domain) : loggedRun impl c
    (simulateQ (stepInjₚ cs)
    (((show StateT M (OptionT (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U) cs)))
    ((D2SVerifierMessagePlusUnitOracle (U := U) cs).Range (Sum.inr aux)) from
    query (spec := D2SVerifierMessagePlusUnitOracle (U := U) cs) (Sum.inr aux)).run m).run))
    = (impl (.inr (.inr aux))).run c >>= fun r =>
    pure ((some (r.1, m), [⟨Sum.inr (Sum.inr aux), r.1⟩]), r.2) := by
  change loggedRun impl c (simulateQ (stepInjₚ cs)
    ((liftM (OracleSpec.query (spec := D2SVerifierMessagePlusUnitOracle (U := U) cs)
      (Sum.inr aux)) : OracleComp _ _) >>= fun a => pure (some (a, m)))) = _
  simp only [simulateQ_bind, simulateQ_spec_query, stepInj, loggedRun_bind,
    loggedRun_query, bind_assoc, pure_bind, simulateQ_pure, loggedRun_pure, map_pure]
  rfl

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] [VCVCompatible Salt] in
omit [SpongeSize U] in
/-- **Auxiliary-slot leaf coupling**: the `(Unit →ₒ U) + unifSpec` slots behave identically
under the two handlers — fresh uniform draws, caches untouched — and their log entries are
dropped by both projections. -/
theorem relTriple_auxSlot (aux : ((Unit →ₒ U) + unifSpec).Domain)
    (m₂ : PUnit.{1}) (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (c₂ : (gSpec (U := U) StmtIn pSpec δ).QueryCache)
    (c₃ : (eSpec (U := U) StmtIn pSpec δ).QueryCache) (hR : hyb12Relₚ (m₂, c₂) (memo, c₃)) :
    RelTriple (loggedRun (hybFiberCacheImpl (U := U) oSpecImpl) c₂
    (simulateQ (stepInjₚ (gSpec (U := U) StmtIn pSpec δ))
    (((show StateT PUnit (OptionT (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U)
    (gSpec (U := U) StmtIn pSpec δ)))) ((D2SVerifierMessagePlusUnitOracle (U := U)
    (gSpec (U := U) StmtIn pSpec δ)).Range (Sum.inr aux)) from
    query (spec := D2SVerifierMessagePlusUnitOracle (U := U)
    (gSpec (U := U) StmtIn pSpec δ)) (Sum.inr aux)).run m₂).run)))
    (loggedRun (hybVerifierMessageCacheImpl (U := U) oSpecImpl) c₃
    (simulateQ (stepInjₚ (eSpec (U := U) StmtIn pSpec δ))
    (((show StateT (D2SAlgoMemo StmtIn U δ Salt pSpec)
    (OptionT (OracleComp (D2SVerifierMessagePlusUnitOracle (U := U)
      (eSpec (U := U) StmtIn pSpec δ))))
    ((D2SVerifierMessagePlusUnitOracle (U := U) (eSpec (U := U) StmtIn pSpec δ)).Range
      (Sum.inr aux)) from
    query (spec := D2SVerifierMessagePlusUnitOracle (U := U)
    (eSpec (U := U) StmtIn pSpec δ)) (Sum.inr aux)).run memo).run))) (LoggedRunProjPost₁ (hyb12Relₚ)
    (hyb1BisimProjₚ) (hyb2BisimProjₚ)) := by
  rw [loggedRun_stepInj_auxQuery, loggedRun_stepInj_auxQuery,
    hybFiberCacheImpl_eq_cacheImpl_offVerifierMessage (U := U) oSpecImpl _
      (fun _ h => by cases h)]
  cases aux <;>
    simp only [hybVerifierMessageCacheImpl_run_unitSlot,
      hybVerifierMessageCacheImpl_run_unifSlot, bind_assoc, pure_bind]
  all_goals
    refine relTriple_bind (relTriple_refl _) ?_
    intro a b hab
    subst hab
    refine relTriple_pure_pure ⟨?_, Or.inr ⟨_, _, _, rfl, rfl, hR⟩⟩
    simp only [List.filterMap, hyb1BisimProj, hyb2BisimProj]

omit [VCVCompatible Salt] in
omit [VCVCompatible StmtIn] in
/-- **Ambient-slot leaf coupling** (phase level): `oSpec` queries defer to the shared
`oSpecImpl` on both sides, caches untouched, log entries forwarded verbatim by both
projections. -/
theorem relTriple_oSpecSlot (qo : ι) (st : QState)
    (m₂ : PUnit.{1}) (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (c₂ : (gSpec (U := U) StmtIn pSpec δ).QueryCache)
    (c₃ : (eSpec (U := U) StmtIn pSpec δ).QueryCache) (hR : hyb12Relₚ (m₂, c₂) (memo, c₃)) :
    RelTriple
    (loggedRun (hybFiberCacheImpl (U := U) oSpecImpl) c₂ ((((d2fOuterImplₚ (hyb1GImplₚ)
    (.inl qo)).run st).run m₂).run)) (loggedRun (hybVerifierMessageCacheImpl (U := U) oSpecImpl) c₃
    ((((d2fOuterImplₚ (hyb2GImplₚ) (.inl qo)).run st).run memo).run)) (LoggedRunProjPost (hyb12Relₚ)
    (hyb1BisimProjₚ) (hyb2BisimProjₚ)) := by
  simp only [d2fOuterImpl_inl_run, loggedRun_bind, loggedRun_query, bind_assoc, pure_bind,
    loggedRun_pure, map_pure, List.append_nil]
  rw [
    hybFiberCacheImpl_eq_cacheImpl_offVerifierMessage (U := U) oSpecImpl _
      (fun _ h => by cases h)]
  simp only [hybVerifierMessageCacheImpl_run_sharedSlot, bind_assoc, pure_bind]
  refine relTriple_bind (relTriple_refl _) ?_
  intro a b hab
  subst hab
  refine relTriple_pure_pure ⟨?_, Or.inr ⟨_, _, _, _, rfl, rfl, hR⟩⟩
  simp only [List.filterMap, hyb1BisimProj, hyb2BisimProj, gToELogEntry]

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- **Duplex-sponge-slot step coupling**: one full compiled `D2SQuery` step (the common
`d2sQueryStep` branch tree interpreted by the two `gᵢ`-realizations, injected wide, logged
and handled) couples under `hyb12Rel`. -/
theorem relTriple_duplexSlot (dsq : (duplexSpongeOracle StmtIn U).Domain) (st : QState)
    (m₂ : PUnit.{1}) (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (c₂ : (gSpec (U := U) StmtIn pSpec δ).QueryCache)
    (c₃ : (eSpec (U := U) StmtIn pSpec δ).QueryCache) (hR : hyb12Relₚ (m₂, c₂) (memo, c₃)) :
    RelTriple
    (loggedRun (hybFiberCacheImpl (U := U) oSpecImpl) c₂ ((((d2fOuterImplₚ (hyb1GImplₚ)
    (.inr dsq)).run st).run m₂).run)) (loggedRun (hybVerifierMessageCacheImpl (U := U) oSpecImpl) c₃
    ((((d2fOuterImplₚ (hyb2GImplₚ) (.inr dsq)).run st).run memo).run)) (LoggedRunProjPost
    (hyb12Relₚ) (hyb1BisimProjₚ) (hyb2BisimProjₚ)) := by
  rw [d2fOuterImpl_inr_run, d2fOuterImpl_inr_run]
  rw [d2sQueryImpl_run_map, d2sQueryImpl_run_map, simulateQ_map, simulateQ_map,
    loggedRun_map, loggedRun_map]
  let aux₂ : QueryImpl ((Unit →ₒ U) + unifSpec)
      (StateT PUnit.{1} (OptionT (OracleComp
        (D2SVerifierMessagePlusUnitOracle (U := U) (gSpec (U := U) StmtIn pSpec δ))))) :=
    ⟨fun aux => query (spec := D2SVerifierMessagePlusUnitOracle (U := U)
      (gSpec (U := U) StmtIn pSpec δ)) (Sum.inr aux)⟩
  let aux₃ : QueryImpl ((Unit →ₒ U) + unifSpec)
      (StateT (D2SAlgoMemo StmtIn U δ Salt pSpec) (OptionT (OracleComp
        (D2SVerifierMessagePlusUnitOracle (U := U) (eSpec (U := U) StmtIn pSpec δ))))) :=
    ⟨fun aux => query (spec := D2SVerifierMessagePlusUnitOracle (U := U)
      (eSpec (U := U) StmtIn pSpec δ)) (Sum.inr aux)⟩
  let impl₂ := hyb1GImplₚ + aux₂
  let impl₃ := hyb2GImplₚ + aux₃
  let core₂ := loggedRun (hybFiberCacheImpl (U := U) oSpecImpl) c₂
    (simulateQ (stepInjₚ (gSpec (U := U) StmtIn pSpec δ))
      ((simulateQ impl₂ (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U) dsq).run st).run)).run m₂).run)
  let core₃ := loggedRun (hybVerifierMessageCacheImpl (U := U) oSpecImpl) c₃
    (simulateQ (stepInjₚ (eSpec (U := U) StmtIn pSpec δ))
      ((simulateQ impl₃ (((d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U) dsq).run st).run)).run memo).run)
  have hcore : RelTriple core₂ core₃
      (LoggedRunProjPost₁ (hyb12Relₚ) (hyb1BisimProjₚ) (hyb2BisimProjₚ)) := by
    exact relTriple_loggedRun_inj_stateT_optionT_of_rel_proj
      impl₂ impl₃
      (stepInjₚ (gSpec (U := U) StmtIn pSpec δ))
      (stepInjₚ (eSpec (U := U) StmtIn pSpec δ))
      (hybFiberCacheImpl (U := U) oSpecImpl)
      (hybVerifierMessageCacheImpl (U := U) oSpecImpl)
      (hyb1BisimProjₚ)
      (hyb2BisimProjₚ)
      (hyb12Relₚ)
      (fun t => by
        rcases t with gq | aux
        · exact fun n₂ n₃ d₂ d₃ hR' => relTriple_gSlot oSpecImpl gq n₂ n₃ d₂ d₃ hR'
        · exact fun n₂ n₃ d₂ d₃ hR' => relTriple_auxSlot oSpecImpl aux n₂ n₃ d₂ d₃ hR')
      _ m₂ memo c₂ c₃ hR
  refine relTriple_map (relTriple_post_mono hcore ?_)
  rintro ⟨⟨o₂, w₂⟩, s₂⟩ ⟨⟨o₃, w₃⟩, s₃⟩ ⟨hw, hval⟩
  dsimp only at hw hval ⊢
  refine ⟨hw, ?_⟩
  rcases hval with ⟨h₂, h₃⟩ | ⟨v, n₂, n₃, h₂, h₃, hR'⟩
  · subst h₂; subst h₃
    exact Or.inl ⟨rfl, rfl⟩
  · subst h₂; subst h₃
    cases v with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some p => exact Or.inr ⟨p.1, p.2, n₂, n₃, rfl, rfl, hR'⟩

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- **Phase-level coupling**: any wide-DSFS computation compiled through the two
`gᵢ`-realizations, logged and handled from `hyb12Rel`-related states, produces
projection-related logs and (on the non-abort branch) identical values with the invariant
re-established. -/
theorem relTriple_hybPhase {α : Type}
    (comp : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) (st : QState)
    (m₂ : PUnit.{1}) (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (c₂ : (gSpec (U := U) StmtIn pSpec δ).QueryCache)
    (c₃ : (eSpec (U := U) StmtIn pSpec δ).QueryCache) (hR : hyb12Relₚ (m₂, c₂) (memo, c₃)) :
    RelTriple
    (loggedRun (hybFiberCacheImpl (U := U) oSpecImpl) c₂ ((((simulateQ (d2fOuterImplₚ
    (hyb1GImplₚ)) comp).run st).run m₂).run))
    (loggedRun (hybVerifierMessageCacheImpl (U := U) oSpecImpl) c₃ ((((simulateQ (d2fOuterImplₚ
    (hyb2GImplₚ)) comp).run st).run memo).run)) (LoggedRunProjPost (hyb12Relₚ) (hyb1BisimProjₚ)
    (hyb2BisimProjₚ)) :=
  relTriple_loggedRun_stateT₂_optionT_of_rel_proj
    (d2fOuterImplₚ
      (hyb1GImplₚ))
    (d2fOuterImplₚ
      (hyb2GImplₚ))
    (hybFiberCacheImpl (U := U) oSpecImpl)
    (hybVerifierMessageCacheImpl (U := U) oSpecImpl)
    (hyb1BisimProjₚ)
    (hyb2BisimProjₚ)
    (hyb12Relₚ)
    (fun t => by
      rcases t with qo | dsq
      · exact fun q n₂ n₃ d₂ d₃ hR' => relTriple_oSpecSlot oSpecImpl qo q n₂ n₃ d₂ d₃ hR'
      · exact fun q n₂ n₃ d₂ d₃ hR' => relTriple_duplexSlot oSpecImpl dsq q n₂ n₃ d₂ d₃ hR')
    comp st m₂ memo c₂ c₃ hR

end LeafCoupling

end StepCoupling

section GameAssembly

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

noncomputable local instance gameAssemblySampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

/-- Output relation of the two coupled game runs: both halt, or both return the same
statement / output / NARG string with **equal line-4 traces**. -/
def hyb12OutRel (o₂ : Option (StmtIn × Option StmtOut ×
    DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
    TaggedQueryLog (oSpec + gSpec (U := U) StmtIn pSpec δ)))
    (o₃ : Option (StmtIn × Option StmtOut ×
    DSFSTypedNARGString (pSpec := pSpec) (U := U) δ ×
    TaggedQueryLog (oSpec + eSpec (U := U) StmtIn pSpec δ))) : Prop :=
  (o₂ = none ∧ o₃ = none) ∨
    ∃ x so pr tr₂ tr₃, o₂ = some (x, so, pr, tr₂) ∧ o₃ = some (x, so, pr, tr₃) ∧
      hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U) tr₂
        = hyb2TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U) tr₃

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [VCVCompatible Salt] [DecidableEq StmtIn] in
omit [SpongeSize U] in
/-- The two tagged combined traces have equal line-4 images whenever the per-phase raw logs
are projection-related. -/
private lemma hyb1_hyb2_traceTranslation_of_projEq
    (plog₂ vlog₂ : QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
    (gSpec (U := U) StmtIn pSpec δ)))
    (plog₃ vlog₃ : QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
    (eSpec (U := U) StmtIn pSpec δ)))
    (hp : plog₂.filterMap (hyb1BisimProj (oSpec := oSpec) (StmtIn := StmtIn)
    (pSpec := pSpec) (U := U) (δ := δ))
    = plog₃.filterMap (hyb2BisimProj (oSpec := oSpec) (StmtIn := StmtIn)
    (pSpec := pSpec) (U := U) (δ := δ)))
    (hv : vlog₂.filterMap (hyb1BisimProj (oSpec := oSpec) (StmtIn := StmtIn)
    (pSpec := pSpec) (U := U) (δ := δ))
    = vlog₃.filterMap (hyb2BisimProj (oSpec := oSpec) (StmtIn := StmtIn)
    (pSpec := pSpec) (U := U) (δ := δ))) :
    hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (pSpec := pSpec) (U := U)
    ((filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) plog₂).map
    (fun e => (SourceTag.prover, e))
    ++ (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) vlog₂).map
    (fun e => (SourceTag.verifier, e)))
    = hyb2TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (pSpec := pSpec) (U := U)
    ((filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) plog₃).map
    (fun e => (SourceTag.prover, e))
    ++ (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) vlog₃).map
    (fun e => (SourceTag.verifier, e))) := by
  rw [filterMap_hyb1BisimProj, filterMap_hyb2BisimProj] at hp hv
  rw [hyb1TraceTranslation_eq_hyb2TraceTranslation_map (Salt := Salt)]
  congr 1
  rw [List.map_append, List.map_map, List.map_map, ← hp, ← hv,
    List.map_map, List.map_map]
  rfl

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- **Game-level coupling**: the two full hybrid games, run under their lazily-caching
handlers from `hyb12Rel`-related initial states, produce `hyb12OutRel`-related outputs. -/
theorem relTriple_codec_switch_hybrid_game (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (c₂ : (gSpec (U := U) StmtIn pSpec δ).QueryCache)
    (c₃ : (eSpec (U := U) StmtIn pSpec δ).QueryCache)
    (hR : hyb12Rel (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ) (Salt := Salt)
    (default, c₂) (default, c₃)) :
    RelTriple ((simulateQ (hybFiberCacheImpl (U := U) oSpecImpl)
    ((hybridGame (T_H := T_H) (T_P := T_P) (δ := δ) (StmtOut := StmtOut)
    (hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)) V P).run)).run c₂)
    ((simulateQ (hybVerifierMessageCacheImpl (U := U) oSpecImpl)
    ((hybridGame (T_H := T_H) (T_P := T_P) (δ := δ) (StmtOut := StmtOut)
    (hyb2GImpl (Salt := Salt) (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ))
    V P).run)).run c₃)
    (fun r₂ r₃ => hyb12OutRel (Salt := Salt) (StmtOut := StmtOut) r₂.1 r₃.1) := by
  rw [hybridGame_run_eq_prover_verifier_bind, hybridGame_run_eq_prover_verifier_bind]
  refine relTriple_simRunJ_bind
    (J := fun r₂ r₃ => LoggedRunProjPost
      (hyb12Rel (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ) (Salt := Salt))
      (hyb1BisimProj (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
        (δ := δ))
      (hyb2BisimProj (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
        (δ := δ)) (r₂.1, r₂.2) (r₃.1, r₃.2))
    (relTriple_hybPhase oSpecImpl P default default default c₂ c₃ hR) ?_
  rintro ⟨o₂, w₂⟩ ⟨o₃, w₃⟩ s₂ s₃ ⟨hw, hval⟩
  dsimp only at hw hval
  rcases hval with ⟨h₂, h₃⟩ | ⟨v, q, n₂, n₃, h₂, h₃, hR'⟩
  · subst h₂; subst h₃
    exact relTriple_simRunJ_pure (Or.inl ⟨rfl, rfl⟩)
  · subst h₂; subst h₃
    dsimp only at hR' ⊢
    refine relTriple_simRunJ_bind
      (J := fun r₂ r₃ => LoggedRunProjPost
        (hyb12Rel (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ) (Salt := Salt))
        (hyb1BisimProj (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          (δ := δ))
        (hyb2BisimProj (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          (δ := δ)) (r₂.1, r₂.2) (r₃.1, r₃.2))
      (relTriple_hybPhase oSpecImpl
        (runForwardVerifierWide δ V v.1 v.2) q n₂ n₃ s₂ s₃ hR') ?_
    rintro ⟨vo₂, vw₂⟩ ⟨vo₃, vw₃⟩ t₂ t₃ ⟨hvw, hvval⟩
    dsimp only at hvw hvval
    rcases hvval with ⟨g₂, g₃⟩ | ⟨vv, vq, p₂, p₃, g₂, g₃, _⟩
    · subst g₂; subst g₃
      exact relTriple_simRunJ_pure (Or.inr ⟨v.1, none, v.2, _, _, rfl, rfl,
        hyb1_hyb2_traceTranslation_of_projEq (Salt := Salt) w₂ vw₂ w₃ vw₃ hw hvw⟩)
    · subst g₂; subst g₃
      exact relTriple_simRunJ_pure (Or.inr ⟨v.1, vv, v.2, _, _, rfl, rfl,
        hyb1_hyb2_traceTranslation_of_projEq (Salt := Salt) w₂ vw₂ w₃ vw₃ hw hvw⟩)

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- **[CO25, Claim 5.22]** Obligation (D): the exact `Hyb₁.₅ ≡𝒟 lazy-Hyb₂` bisimulation —
the `hBisim` hypothesis of `hyb1_hyb2_indistinguishability_of_verifier_bisim_budget`. -/
theorem evalDist_fiber_hybrid_eq_codec_hybrid (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ) :
    (letI : MeasurableSpace (Option (BasicFiatShamirGameOutput (oSpec := oSpec)
      (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := ⊤
    𝒟[hybridGameDist (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
    (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
    (init := (pure ∅ : ProbComp (gSpec (U := U) StmtIn pSpec δ).QueryCache))
    (impl := hybFiberCacheImpl (U := U) oSpecImpl) (gImpl := hyb1GImpl) V maliciousProver
    (hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
    (pSpec := pSpec) (U := U))]
    = 𝒟[hybridGameDist (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
    (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
    (init := (pure ∅ : ProbComp (eSpec (U := U) StmtIn pSpec δ).QueryCache))
    (impl := hybVerifierMessageCacheImpl (U := U) oSpecImpl)
    (gImpl := hyb2GImpl (Salt := Salt) (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ))
    V maliciousProver (hyb2TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec)
    (StmtIn := StmtIn) (pSpec := pSpec) (U := U))]) := by
  refine evalDistEq_iff_evalDist_eq.mp (evalDistEq_of_relTriple_eqRel ?_)
  unfold hybridGameDist
  refine relTriple_bind
    (R := fun (a : (gSpec (U := U) StmtIn pSpec δ).QueryCache)
      (b : (eSpec (U := U) StmtIn pSpec δ).QueryCache) => a = ∅ ∧ b = ∅)
    (relTriple_pure_pure ⟨rfl, rfl⟩) ?_
  rintro s₂ s₃ ⟨rfl, rfl⟩
  rw [stateT_run'_eq_map, stateT_run'_eq_map]
  refine relTriple_bind
    (relTriple_map (f := Prod.fst) (g := Prod.fst)
      (relTriple_codec_switch_hybrid_game (T_H := T_H) (T_P := T_P) (Salt := Salt)
        oSpecImpl V maliciousProver ∅ ∅ (hyb12Rel_init (δ := δ)))) ?_
  rintro o₂ o₃ (⟨rfl, rfl⟩ | ⟨x, so, pr, tr₂, tr₃, rfl, rfl, htr⟩)
  · exact relTriple_pure_pure rfl
  · have h23 : runHybridTraceMap (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
        (U := U) (Salt := Salt)
        (hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U)) tr₂
      = runHybridTraceMap (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
        (U := U) (Salt := Salt)
        (hyb2TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U)) tr₃ := by
      unfold runHybridTraceMap
      rw [htr]
    dsimp only
    rw [h23]
    refine relTriple_bind (relTriple_refl _) ?_
    rintro a b hab
    subst hab
    cases a <;> exact relTriple_pure_pure rfl

end GameAssembly

end

end DuplexSpongeFS.KeyLemma
