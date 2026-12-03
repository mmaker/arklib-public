/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.CodecBias
public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-!
# Lazy sampling of the §5.8 eager verifier message-oracle carriers ([CO25, Claim 5.22], step 1)

The §5.8 hybrid games `Hyb₁`/`Hyb₂` sample their verifier message-oracle carrier **eagerly**: a full
uniform answer table (`𝒟_Σ` resp. `𝒟_e`) is drawn once at initialization and then read
through the 4-slot handler `hybVerifierMessageImpl`.  The per-query coupling argument of
Claim 5.22 instead needs the **lazy** view, where each fresh verifier message key is sampled
uniformly on first use and cached.

This file proves the exact equivalence between the two views for the shared handler:

* `hybVerifierMessageCacheImpl` — the lazily-sampling counterpart of
  `hybVerifierMessageImpl` read from a uniform table `$ᵗ (QueryImpl verifierMessageSpec Id)`,
  carrying a partial `QueryCache` instead of a full table.
* `evalDist_uniformTable_simulateQ_hybVerifierMessageImpl_run'_completeTable` — the
  cache-parametrized induction: eagerly sampling a uniform table conditioned to extend a
  partial cache `c` (i.e. `completeTable c g` for uniform `g`) is distributionally identical
  to running lazily from cache `c`.  Structure mirrors
  `VCVio…RandomOracle.EagerTable.evalDist_simulateQ_randomOracle_run'_eq_tableExtending`,
  generalized to a dependent-range spec and to the three probabilistic pass-through slots
  of the §5.8 handler.
* `evalDist_hybVerifierMessageInit_bind_run'_eq_cacheImpl` — the empty-cache corollary in the
  exact `init >>= run'` shape used by `hybridGameDist`.

The keystone marginalization fact is VCVio's `evalDist_bind_bind_update_dependent`.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open OracleComp.UniformPreimage DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage

namespace DuplexSpongeFS.KeyLemma

noncomputable section

variable {ι : Type} {oSpec : OracleSpec ι}
  {U : Type} [SampleableType U]
  {κ : Type} {verifierMessageSpec : OracleSpec κ}

/-- Lazily-sampling counterpart of `hybVerifierMessageImpl` at the uniform full-table distribution
(`$ᵗ (QueryImpl verifierMessageSpec Id)`).  Instead of reading an eagerly sampled table
from the carrier state, it maintains a partial `QueryCache`: repeat verifier message queries are
answered from the cache, fresh ones are sampled uniformly on demand and inserted.  The three
auxiliary slots (ambient `oSpec`, `(Unit →ₒ U)` alphabet sampling, `unifSpec`) are handled
exactly as in `hybVerifierMessageImpl`, leaving the cache untouched. -/
def hybVerifierMessageCacheImpl
    [DecidableEq verifierMessageSpec.Domain]
    [∀ t : verifierMessageSpec.Domain, SampleableType (verifierMessageSpec.Range t)]
    (oSpecImpl : QueryImpl oSpec ProbComp) :
    QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (StateT verifierMessageSpec.QueryCache ProbComp) :=
  ⟨fun q =>
    match q with
    | .inl qShared => do
        let resp ← StateT.lift <| oSpecImpl qShared
        pure resp
    | .inr (.inl qVMsg) => do
        let c ← get
        match c qVMsg with
        | some u => pure u
        | none => do
            let u ← StateT.lift <| ($ᵗ (verifierMessageSpec.Range qVMsg) : ProbComp _)
            modify fun c' => c'.cacheQuery qVMsg u
            pure u
    | .inr (.inr (.inl qUnit)) => do
        let resp ← StateT.lift <| d2sUnitSampleImpl (U := U) qUnit
        pure resp
    | .inr (.inr (.inr qUnif)) => do
        let resp ← StateT.lift <|
          (show ProbComp (unifSpec.Range qUnif) from query (spec := unifSpec) qUnif)
        pure resp⟩

section SlotLemmas

variable [DecidableEq verifierMessageSpec.Domain]
  [∀ t : verifierMessageSpec.Domain, SampleableType (verifierMessageSpec.Range t)]
  (oSpecImpl : QueryImpl oSpec ProbComp)

/-- Ambient slot of the lazy handler: defer to `oSpecImpl`, cache untouched. -/
lemma hybVerifierMessageCacheImpl_run_sharedSlot (q : ι) (c : verifierMessageSpec.QueryCache) :
    (hybVerifierMessageCacheImpl (U := U) oSpecImpl (.inl q)).run c
      = (do let resp ← oSpecImpl q; return (resp, c)) := by
  simp [hybVerifierMessageCacheImpl]

/-- `(Unit →ₒ U)` slot of the lazy handler: fresh uniform alphabet element, cache
untouched. -/
lemma hybVerifierMessageCacheImpl_run_unitSlot (u : Unit) (c : verifierMessageSpec.QueryCache) :
    (hybVerifierMessageCacheImpl (U := U) (verifierMessageSpec := verifierMessageSpec) oSpecImpl
        (.inr (.inr (.inl u)))).run c
      = (do let x ← $ᵗ U; return (x, c)) := by
  simp [hybVerifierMessageCacheImpl, d2sUnitSampleImpl]

/-- `unifSpec` slot of the lazy handler: defer to the ambient `ProbComp` uniformity, cache
untouched. -/
lemma hybVerifierMessageCacheImpl_run_unifSlot (m : ℕ) (c : verifierMessageSpec.QueryCache) :
    (hybVerifierMessageCacheImpl (U := U) (verifierMessageSpec := verifierMessageSpec) oSpecImpl
        (.inr (.inr (.inr m)))).run c
      = (do let u ← query (spec := unifSpec) m; return (u, c)) := by
  simp [hybVerifierMessageCacheImpl]

/-- verifier message slot of the lazy handler, cache hit: answer from the cache, no sampling, cache
untouched. -/
lemma hybVerifierMessageCacheImpl_run_verifierMessageSlot_some (qc : κ)
    (c : verifierMessageSpec.QueryCache) (u : verifierMessageSpec.Range qc) (h : c qc = some u) :
    (hybVerifierMessageCacheImpl (U := U) oSpecImpl (.inr (.inl qc))).run c
      = pure (u, c) := by
  simp only [hybVerifierMessageCacheImpl, StateT.run_bind, StateT.run_get, pure_bind, h]
  rfl

/-- verifier message slot of the lazy handler, cache miss: one fresh uniform sample, inserted into
the cache. -/
lemma hybVerifierMessageCacheImpl_run_verifierMessageSlot_none (qc : κ)
    (c : verifierMessageSpec.QueryCache) (h : c qc = none) :
    (hybVerifierMessageCacheImpl (U := U) oSpecImpl (.inr (.inl qc))).run c
      = (do
          let u ← ($ᵗ (verifierMessageSpec.Range qc) : ProbComp _)
          pure (u, c.cacheQuery qc u)) := by
  simp only [hybVerifierMessageCacheImpl, StateT.run_bind, StateT.run_get, StateT.run_lift,
    StateT.run_pure, pure_bind, bind_assoc, h]
  exact bind_congr fun u => rfl

end SlotLemmas

section EagerLazy

/-- A state-independent probabilistic step commutes with the eagerly sampled table: swap the
two independent draws, then apply the per-outcome equivalence. -/
private lemma evalDist_bind_uniform_pass_through {T ρ α : Type} [SampleableType T]
    [MeasurableSpace α]
    (A : ProbComp ρ) (F : T → ρ → ProbComp α) (G : ρ → ProbComp α)
    (h : ∀ r : ρ, 𝒟[do let g ← $ᵗ T; F g r] = 𝒟[G r]) :
    𝒟[do let g ← $ᵗ T; let r ← A; F g r] = 𝒟[do let r ← A; G r] := by
  rw [OracleComp.evalDist_bind_bind_swap]
  exact evalDist_bind_congr _ _ _ h

variable (oSpecImpl : QueryImpl oSpec ProbComp)
  [DecidableEq verifierMessageSpec.Domain] [Finite verifierMessageSpec.Domain]
  [∀ t : verifierMessageSpec.Domain, SampleableType (verifierMessageSpec.Range t)]
  [SampleableType (QueryImpl verifierMessageSpec Id)]

/-- **Eager uniform-table sampling equals lazy caching — cache-parametrized form.**

Running `oa` under the eager §5.8 handler against a uniform table conditioned to extend the
partial cache `c` (i.e. `completeTable c g` for a uniformly drawn full table `g`) yields the
same output distribution as running `oa` under the lazy handler starting from cache `c`.

The cache is generalized so the verifier message-slot miss case can recurse through
`Function.update`; fresh on-demand draws are absorbed into the eager table by the
dependent-table law `evalDist_bind_bind_update_dependent`. -/
theorem evalDist_uniformTable_simulateQ_hybVerifierMessageImpl_run'_completeTable
    {α : Type} [MeasurableSpace α]
    (oa : OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) α)
    (c : verifierMessageSpec.QueryCache) :
    𝒟[do
      let g ← $ᵗ (QueryImpl verifierMessageSpec Id)
      (simulateQ (hybVerifierMessageImpl (U := U) oSpecImpl) oa).run' ⟨completeTable c g⟩]
      = 𝒟[(simulateQ (hybVerifierMessageCacheImpl (U := U) oSpecImpl) oa).run' c] := by
  classical
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact OracleComp.evalDist_bind_const _ _
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
        map_bind]
      rcases t with qS | qC | qU | qN
      · -- ambient `oSpec` slot: pass through, swap with the table sample
        simp only [hybVerifierMessageImpl_run_sharedSlot,
          hybVerifierMessageCacheImpl_run_sharedSlot, bind_assoc, pure_bind]
        exact evalDist_bind_uniform_pass_through (oSpecImpl qS) _ _ fun r => ih r c
      · -- verifier message slot: table read vs cache lookup
        rcases hc : c qC with _ | u
        · -- cache miss: fresh on-demand draw, absorbed by marginalization
          have hval : ∀ g : QueryImpl verifierMessageSpec Id, completeTable c g qC = g qC := by
            intro g
            simp [completeTable, hc]
          simp only [hybVerifierMessageImpl_run_verifierMessageSlot,
            hybVerifierMessageCacheImpl_run_verifierMessageSlot_none oSpecImpl qC c hc,
            bind_assoc, pure_bind, hval]
          let : SampleableType ((d : verifierMessageSpec.Domain) → verifierMessageSpec.Range d) :=
            SampleableType.ofEquiv ({
              toFun := QueryImpl.toFun
              invFun := fun g => ⟨g⟩
              left_inv := fun g => by cases g; rfl
              right_inv := fun g => rfl } :
              QueryImpl verifierMessageSpec Id ≃
                ((d : verifierMessageSpec.Domain) → verifierMessageSpec.Range d))
          let : ∀ d, MeasurableSpace (verifierMessageSpec.Range d) := fun _ => ⊤
          have hmarg := evalDist_bind_bind_update_dependent (R := verifierMessageSpec.Range) qC
            ($ᵗ (verifierMessageSpec.Range qC))
            ($ᵗ ((d : verifierMessageSpec.Domain) → verifierMessageSpec.Range d))
            SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample
            (fun g' => (simulateQ (hybVerifierMessageImpl (U := U) oSpecImpl)
              (k (g' qC))).run' ⟨completeTable c g'⟩)
          have hbridge :
              𝒟[do
                let g ← $ᵗ (QueryImpl verifierMessageSpec Id)
                (simulateQ (hybVerifierMessageImpl (U := U) oSpecImpl)
                  (k (g qC))).run' ⟨completeTable c g⟩] =
              𝒟[do
                let g ← $ᵗ ((d : verifierMessageSpec.Domain) → verifierMessageSpec.Range d)
                (simulateQ (hybVerifierMessageImpl (U := U) oSpecImpl)
                  (k (g qC))).run' ⟨completeTable c g⟩] := by
            change _ = 𝒟[do
              let g ← QueryImpl.toFun <$> ($ᵗ (QueryImpl verifierMessageSpec Id))
              (simulateQ (hybVerifierMessageImpl (U := U) oSpecImpl)
                (k (g qC))).run' ⟨completeTable c g⟩]
            rw [bind_map_left]
          refine hbridge.trans ?_
          refine hmarg.symm.trans ?_
          refine evalDist_bind_congr _ _ _ fun u => ?_
          have hstate : ∀ g : (d : verifierMessageSpec.Domain) → verifierMessageSpec.Range d,
              completeTable c (Function.update g qC u) = completeTable (c.cacheQuery qC u) g :=
            fun g =>
              (completeTable_update_of_none c g hc u).symm.trans
                (completeTable_cacheQuery c g qC u).symm
          simp only [Function.update_self, hstate]
          have hbridge' :
              𝒟[do
                let g ← $ᵗ ((d : verifierMessageSpec.Domain) → verifierMessageSpec.Range d)
                (simulateQ (hybVerifierMessageImpl (U := U) oSpecImpl)
                  (k u)).run' ⟨completeTable (c.cacheQuery qC u) g⟩] =
              𝒟[do
                let g ← $ᵗ (QueryImpl verifierMessageSpec Id)
                (simulateQ (hybVerifierMessageImpl (U := U) oSpecImpl)
                  (k u)).run' ⟨completeTable (c.cacheQuery qC u) g⟩] := by
            change 𝒟[do
              let g ← QueryImpl.toFun <$> ($ᵗ (QueryImpl verifierMessageSpec Id))
              (simulateQ (hybVerifierMessageImpl (U := U) oSpecImpl)
                (k u)).run' ⟨completeTable (c.cacheQuery qC u) g⟩] = _
            rw [bind_map_left]
          exact hbridge'.trans (ih u (c.cacheQuery qC u))
        · -- cache hit: deterministic on both sides
          have hval : ∀ g : QueryImpl verifierMessageSpec Id, completeTable c g qC = u := by
            intro g
            simp [completeTable, hc]
          simp only [hybVerifierMessageImpl_run_verifierMessageSlot,
            hybVerifierMessageCacheImpl_run_verifierMessageSlot_some oSpecImpl qC c u hc,
            pure_bind, hval]
          exact ih u c
      · -- `(Unit →ₒ U)` slot: pass through
        simp only [hybVerifierMessageImpl_run_unitSlot, hybVerifierMessageCacheImpl_run_unitSlot,
          bind_assoc, pure_bind]
        exact evalDist_bind_uniform_pass_through ($ᵗ U) _ _ fun r => ih r c
      · -- `unifSpec` slot: pass through
        simp only [hybVerifierMessageImpl_run_unifSlot, hybVerifierMessageCacheImpl_run_unifSlot,
          bind_assoc, pure_bind]
        exact evalDist_bind_uniform_pass_through (query (spec := unifSpec) qN) _ _
          fun r => ih r c

/-- **Eager uniform-table sampling equals lazy caching**, in the `init >>= run'` shape used
by `hybridGameDist`: sampling the full carrier uniformly and running eagerly is
distributionally identical to running lazily from the empty cache. -/
theorem evalDist_hybVerifierMessageInit_bind_run'_eq_cacheImpl
    {α : Type} [MeasurableSpace α]
    (oa : OracleComp (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec) α) :
    𝒟[do
      let g ← $ᵗ (QueryImpl verifierMessageSpec Id)
      (simulateQ (hybVerifierMessageImpl (U := U) oSpecImpl) oa).run' g]
      = 𝒟[(simulateQ (hybVerifierMessageCacheImpl (U := U) oSpecImpl) oa).run' ∅] := by
  have h := evalDist_uniformTable_simulateQ_hybVerifierMessageImpl_run'_completeTable
    (U := U) oSpecImpl oa ∅
  simpa only [completeTable_empty] using h

end EagerLazy

end

/-! ### Game-level transport

The `[SampleableType U]` instances inside `KeyLemma.hyb1`/`hyb2` are resolved from
`[VCVCompatible U]` (via `VCVCompatible.instSampleableType`), so this section deliberately
does **not** bind a separate `[SampleableType U]` variable: the definitional connectors
(`hyb1_eq_hybridGameDist`, `hyb2_eq_hybridGameDist`) hold by `rfl` only when both sides
elaborate with the identical instance terms. -/

noncomputable section GameLevel

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {κ : Type} {verifierMessageSpec : OracleSpec κ}

local instance gameLevelSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

local instance gameLevelSampleableTypeVerifierMessage (i : pSpec.ChallengeIdx) :
    SampleableType (pSpec.Challenge i) :=
  (SampleableType.ofFintype _)

omit [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- **Eager uniform-table sampling equals lazy caching, at the `hybridGameDist` level.**

A §5.8 hybrid game whose verifier message carrier is the eagerly sampled uniform table
(`$ᵗ (QueryImpl verifierMessageSpec Id)`, read through `hybVerifierMessageImpl`) has the same
distribution as the identical game run over the lazily-sampling `hybVerifierMessageCacheImpl`
from the empty cache.  This is `evalDist_hybVerifierMessageInit_bind_run'_eq_cacheImpl`
transported through `hybridGameDist`'s trace-map postprocessing (which is common to both
sides). -/
theorem evalDist_hybridGameDist_uniform_eq_cacheImpl
    {T_H : Type} {T_P : Type}
    [LawfulTraceNablaImpl T_H T_P StmtIn U]
    {M : Type} [Inhabited M]
    (oSpecImpl : QueryImpl oSpec ProbComp)
    [DecidableEq verifierMessageSpec.Domain] [Finite verifierMessageSpec.Domain]
    [∀ t : verifierMessageSpec.Domain, SampleableType (verifierMessageSpec.Range t)]
    [SampleableType (QueryImpl verifierMessageSpec Id)]
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ)
    (traceMap : D2STraceTransform (Salt := Salt) (oSpec := oSpec)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) verifierMessageSpec) :
    (letI : MeasurableSpace (Option (BasicFiatShamirGameOutput (oSpec := oSpec)
      (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := ⊤
    𝒟[hybridGameDist
        (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U)
        (init := $ᵗ (QueryImpl verifierMessageSpec Id))
        (impl := hybVerifierMessageImpl (U := U) oSpecImpl)
        gImpl V P traceMap]
      = 𝒟[hybridGameDist
          (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
          (pSpec := pSpec) (U := U)
          (init := (pure ∅ : ProbComp verifierMessageSpec.QueryCache))
          (impl := hybVerifierMessageCacheImpl (U := U) oSpecImpl)
          gImpl V P traceMap]) := by
  let : MeasurableSpace (Option (BasicFiatShamirGameOutput (oSpec := oSpec)
    (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := ⊤
  simp only [hybridGameDist, pure_bind]
  rw [← bind_assoc]
  refine ((evalDistEq_iff_evalDist_eq.mpr ?_).bind_left _).evalDist_eq
  let : MeasurableSpace (Option (StmtIn × Option StmtOut × DSFSTypedNARGString pSpec U δ ×
    TaggedQueryLog (oSpec + verifierMessageSpec))) := ⊤
  exact evalDist_hybVerifierMessageInit_bind_run'_eq_cacheImpl (U := U) oSpecImpl _

/-! ### `Fintype`/`DecidableEq`/`SampleableType` bridges for the `gSpec`/`eSpec` surfaces

TC search does not see through `toOracleSpec` (not reducible), so the sigma-type instances
on the unfolded domain/range forms are re-exposed at the `gSpec`/`eSpec` heads.  Mirrors the
`letI` dances inside `instSampleableTypeEncodedVerifierMessageOracle` /
`instSampleableTypeDecodedVerifierMessageOracle` (Defs.lean), packaged as instances so that the
lazy-handler statements below elaborate without manual plumbing. -/

instance instFintypeGSpecDomain :
    Fintype ((gSpec (U := U) StmtIn pSpec δ).Domain) :=
  inferInstanceAs (Fintype ((i : pSpec.ChallengeIdx) ×
    (StmtIn × Vector U δ × pSpec.EncodedProverMessagesBefore U i.1.castSucc)))

instance instDecidableEqGSpecDomain :
    DecidableEq ((gSpec (U := U) StmtIn pSpec δ).Domain) :=
  inferInstanceAs (DecidableEq ((i : pSpec.ChallengeIdx) ×
    (StmtIn × Vector U δ × pSpec.EncodedProverMessagesBefore U i.1.castSucc)))

noncomputable instance instSampleableTypeGSpecRange
    (t : (gSpec (U := U) StmtIn pSpec δ).Domain) :
    SampleableType ((gSpec (U := U) StmtIn pSpec δ).Range t) :=
  probFiberEncodedSampleable (pSpec := pSpec) (U := U) t.1

instance instFintypeESpecDomain :
    Fintype ((eSpec (U := U) StmtIn pSpec δ).Domain) :=
  inferInstanceAs (Fintype ((i : pSpec.ChallengeIdx) ×
    (StmtIn × Vector U δ × pSpec.EncodedProverMessagesBefore U i.1.castSucc)))

instance instDecidableEqESpecDomain :
    DecidableEq ((eSpec (U := U) StmtIn pSpec δ).Domain) :=
  inferInstanceAs (DecidableEq ((i : pSpec.ChallengeIdx) ×
    (StmtIn × Vector U δ × pSpec.EncodedProverMessagesBefore U i.1.castSucc)))

noncomputable instance instSampleableTypeESpecRange
    (t : (eSpec (U := U) StmtIn pSpec δ).Domain) :
    SampleableType ((eSpec (U := U) StmtIn pSpec δ).Range t) :=
  inferInstanceAs (SampleableType (pSpec.Challenge t.1))

/-! ### `Hyb₁`/`Hyb₂` in lazy form -/

/-- The `Hyb₁` `gᵢ`-realization, as a named definition (verbatim the anonymous `let gImpl`
inside `KeyLemma.hyb1`): forward each `gSpec` query straight into the verifier message slot of the
exposed oracle; trivial inner state `M := PUnit`. -/
def hyb1GImpl :
    GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      (gSpec (U := U) StmtIn pSpec δ) PUnit :=
  ⟨fun q =>
    StateT.lift <|
      OptionT.lift <|
        (show OracleComp
            (D2SVerifierMessagePlusUnitOracle (U := U) (gSpec (U := U) StmtIn pSpec δ))
            (Vector U (verifierMessageSize (pSpec := pSpec) q.1)) from
          query
            (spec := D2SVerifierMessagePlusUnitOracle (U := U) (gSpec (U := U) StmtIn pSpec δ))
            (.inl q))⟩

variable {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  (oSpecImpl : QueryImpl oSpec ProbComp)
  (V : Verifier oSpec StmtIn StmtOut pSpec)
  (maliciousProver : MaliciousProver oSpec pSpec StmtIn U δ)

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- `hyb1` is `hybridGameDist` at the eager uniform `gSpec` carrier with the named
`gᵢ`-realization `hyb1GImpl`. -/
lemma hyb1_eq_hybridGameDist :
    hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
      (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
      oSpecImpl V maliciousProver
    = hybridGameDist (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U)
        (init := D_Sigma.sample (U := U) StmtIn pSpec δ)
        (impl := hybVerifierMessageImpl (U := U) oSpecImpl)
        (gImpl := hyb1GImpl) V maliciousProver
        (hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U)) := rfl

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- **`Hyb₁`, lazily sampled**: `hyb1`'s eagerly sampled uniform `gSpec` carrier can be
replaced by the lazily-caching handler from the empty cache. -/
theorem evalDist_hyb1_eq_cacheImpl :
    (letI : MeasurableSpace (Option (BasicFiatShamirGameOutput (oSpec := oSpec)
      (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := ⊤
    𝒟[hyb1 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
        oSpecImpl V maliciousProver]
      = 𝒟[hybridGameDist (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
          (pSpec := pSpec) (U := U)
          (init := (pure ∅ : ProbComp (gSpec (U := U) StmtIn pSpec δ).QueryCache))
          (impl := hybVerifierMessageCacheImpl (U := U) oSpecImpl)
          (gImpl := hyb1GImpl) V maliciousProver
          (hyb1TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
            (pSpec := pSpec) (U := U))]) := by
  rw [hyb1_eq_hybridGameDist (U := U) oSpecImpl V maliciousProver]
  have hDS : D_Sigma.sample (U := U) StmtIn pSpec δ
      = $ᵗ (QueryImpl (gSpec (U := U) StmtIn pSpec δ) Id) := rfl
  rw [hDS]
  exact evalDist_hybridGameDist_uniform_eq_cacheImpl (U := U) oSpecImpl
    hyb1GImpl V maliciousProver _

omit [VCVCompatible Salt] in
/-- `hyb2` is `hybridGameDist` at the eager uniform `eSpec` carrier with the named
memoized `gᵢ`-realization `hyb2GImpl`. -/
lemma hyb2_eq_hybridGameDist :
    hyb2 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
      (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
      oSpecImpl V maliciousProver
    = hybridGameDist (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U)
        (init := D_e.sample (U := U) StmtIn pSpec δ)
        (impl := hybVerifierMessageImpl (U := U) oSpecImpl)
        (gImpl := hyb2GImpl (Salt := Salt) (StmtIn := StmtIn) (U := U)
          (pSpec := pSpec) (δ := δ))
        V maliciousProver
        (hyb2TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U)) := rfl

omit [VCVCompatible Salt] in
/-- **`Hyb₂`, lazily sampled**: `hyb2`'s eagerly sampled uniform `eSpec` carrier can be
replaced by the lazily-caching handler from the empty cache (the `D2SAlgoMemo` inner state
of `hyb2GImpl` is untouched). -/
theorem evalDist_hyb2_eq_cacheImpl :
    (letI : MeasurableSpace (Option (BasicFiatShamirGameOutput (oSpec := oSpec)
      (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt))) := ⊤
    𝒟[hyb2 (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut) (pSpec := pSpec) (U := U)
        oSpecImpl V maliciousProver]
      = 𝒟[hybridGameDist (δ := δ) (Salt := Salt) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
          (pSpec := pSpec) (U := U)
          (init := (pure ∅ : ProbComp (eSpec (U := U) StmtIn pSpec δ).QueryCache))
          (impl := hybVerifierMessageCacheImpl (U := U) oSpecImpl)
          (gImpl := hyb2GImpl (Salt := Salt) (StmtIn := StmtIn) (U := U)
            (pSpec := pSpec) (δ := δ))
          V maliciousProver
          (hyb2TraceTranslation (δ := δ) (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
            (pSpec := pSpec) (U := U))]) := by
  rw [hyb2_eq_hybridGameDist (U := U) oSpecImpl V maliciousProver]
  have hDe : D_e.sample (U := U) StmtIn pSpec δ
      = $ᵗ (QueryImpl (eSpec (U := U) StmtIn pSpec δ) Id) := rfl
  rw [hDe]
  exact evalDist_hybridGameDist_uniform_eq_cacheImpl (U := U) oSpecImpl
    (hyb2GImpl (Salt := Salt) (StmtIn := StmtIn) (U := U) (pSpec := pSpec) (δ := δ))
    V maliciousProver _

/-! ### The `Hyb_{1.5}` handler: lazy caching with fiber-of-uniform fresh draws

Intermediate between lazy `Hyb₁` and lazy `Hyb₂` (successor roadmap step 2): same `gSpec`
game surface and cache state as `hybVerifierMessageCacheImpl`, but a cache miss draws
`ψᵢ⁻¹(𝒰(ℳ_{V,i}))` (a uniform decoded verifier message, then a uniform fiber preimage) instead of
`𝒰(Σ^{ℓ_V(i)})`.  Per fresh key this is the `Hyb₂` answer law; per-query the two handlers
are `ε_cdc,i`-close (`tvDist_run_verifierMessageSlot_cacheImpl_fiberCacheImpl_le`), and off the
verifier message slot they agree definitionally. -/

/-- Lazily-caching `gSpec` handler whose fresh draws are fiber-of-uniform (`Hyb_{1.5}`):
cache miss at key `t` draws `y ← 𝒰(ℳ_{V,t.1})` then `ρ̂ ← ψ⁻¹(y)` uniformly on the decode
fiber, caches and returns `ρ̂`.  All other slots as `hybVerifierMessageCacheImpl`. -/
def hybFiberCacheImpl (oSpecImpl : QueryImpl oSpec ProbComp) :
    QueryImpl
      (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) (gSpec (U := U) StmtIn pSpec δ))
      (StateT (gSpec (U := U) StmtIn pSpec δ).QueryCache ProbComp) :=
  ⟨fun q =>
    match q with
    | .inl qShared => do
        let resp ← StateT.lift <| oSpecImpl qShared
        pure resp
    | .inr (.inl qVMsg) => do
        let c ← get
        match c qVMsg with
        | some u => pure u
        | none => do
            let y ← StateT.lift <| ($ᵗ (pSpec.Challenge qVMsg.1) : ProbComp _)
            let u ← StateT.lift <|
              probFiberSample (pSpec := pSpec) (U := U) qVMsg.1 y
            modify fun c' => c'.cacheQuery qVMsg u
            pure u
    | .inr (.inr (.inl qUnit)) => do
        let resp ← StateT.lift <| d2sUnitSampleImpl (U := U) qUnit
        pure resp
    | .inr (.inr (.inr qUnif)) => do
        let resp ← StateT.lift <|
          (show ProbComp (unifSpec.Range qUnif) from query (spec := unifSpec) qUnif)
        pure resp⟩

section FiberHandler

variable (oSpecImpl : QueryImpl oSpec ProbComp)

omit [SpongeSize U] [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- Off the verifier message slot, the `Hyb_{1.5}` handler agrees with the lazy `Hyb₁` handler
definitionally. -/
lemma hybFiberCacheImpl_eq_cacheImpl_offVerifierMessage
    (q : (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
      (gSpec (U := U) StmtIn pSpec δ)).Domain)
    (hq : ∀ qVMsg, q ≠ .inr (.inl qVMsg)) :
    hybFiberCacheImpl (U := U) oSpecImpl q
      = hybVerifierMessageCacheImpl (U := U) oSpecImpl q := by
  rcases q with qS | qC | qU | qN
  · rfl
  · exact absurd rfl (hq qC)
  · rfl
  · rfl

omit [SpongeSize U] [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- verifier message slot of the `Hyb_{1.5}` handler, cache hit: answer from the cache. -/
lemma hybFiberCacheImpl_run_verifierMessageSlot_some
    (qc : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (c : (gSpec (U := U) StmtIn pSpec δ).QueryCache)
    (u : (gSpec (U := U) StmtIn pSpec δ).Range qc) (h : c qc = some u) :
    (hybFiberCacheImpl (U := U) oSpecImpl (.inr (.inl qc))).run c
      = pure (u, c) := by
  simp only [hybFiberCacheImpl, StateT.run_bind, StateT.run_get, pure_bind, h]
  rfl

omit [SpongeSize U] [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- verifier message slot of the `Hyb_{1.5}` handler, cache miss: one uniform decoded verifier
message, one uniform fiber preimage, inserted into the cache. -/
lemma hybFiberCacheImpl_run_verifierMessageSlot_none
    (qc : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (c : (gSpec (U := U) StmtIn pSpec δ).QueryCache) (h : c qc = none) :
    (hybFiberCacheImpl (U := U) oSpecImpl (.inr (.inl qc))).run c
      = (do
          let y ← ($ᵗ (pSpec.Challenge qc.1) : ProbComp _)
          let u ← probFiberSample (pSpec := pSpec) (U := U) qc.1 y
          pure (u, c.cacheQuery qc u)) := by
  simp only [hybFiberCacheImpl, StateT.run_bind, StateT.run_get, StateT.run_lift,
    pure_bind, bind_assoc, h]
  exact bind_congr fun y => bind_congr fun u => rfl

omit [SpongeSize U] [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Message i)] in
/-- **Per-query cost of moving from uniform to fiber-of-uniform fresh draws**: at any cache
state and verifier message key `t`, the lazy `Hyb₁` handler and the `Hyb_{1.5}` handler are
`ε_cdc,t.1`-close (hit: identical; miss: data-processing over the [CO25, Claim 5.22] KEY
FACT `tvDist_bind_probFiberSample_uniform_le_bias`). -/
theorem tvDist_run_verifierMessageSlot_cacheImpl_fiberCacheImpl_le
    (decoderBias : Codec.DecoderBias codec)
    (t : (gSpec (U := U) StmtIn pSpec δ).Domain)
    (c : (gSpec (U := U) StmtIn pSpec δ).QueryCache) :
    discreteTVDist
      ((hybVerifierMessageCacheImpl (U := U) oSpecImpl (.inr (.inl t))).run c)
      ((hybFiberCacheImpl (U := U) oSpecImpl (.inr (.inl t))).run c)
      ≤ (decoderBias.bound t.1 : ℝ) := by
  rcases hc : c t with _ | u
  · -- cache miss: both sides are their base draw followed by the SAME pair-continuation
    rw [hybVerifierMessageCacheImpl_run_verifierMessageSlot_none oSpecImpl t c hc,
      hybFiberCacheImpl_run_verifierMessageSlot_none oSpecImpl t c hc,
      ← bind_assoc]
    refine le_trans (discreteTVDist.bind_le _ _ _) ?_
    refine le_of_eq_of_le (discreteTVDist.comm _ _) ?_
    exact tvDist_bind_probFiberSample_uniform_le_bias (pSpec := pSpec) (U := U)
      decoderBias t.1
  · -- cache hit: identical deterministic answers
    rw [hybVerifierMessageCacheImpl_run_verifierMessageSlot_some oSpecImpl t c u hc,
      hybFiberCacheImpl_run_verifierMessageSlot_some oSpecImpl t c u hc]
    rw [discreteTVDist.self]
    positivity

end FiberHandler

end GameLevel

end DuplexSpongeFS.KeyLemma
