/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Security.PrivateCoins
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.KnowledgeSoundness
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.StdTraceUnfold
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.InitialObject
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.SpongeSteps

/-!
# Private sampling in the DSFS reduction

The main lemma is parametric in ambient oracles. We carry private sampling through an
extra ambient slot internally, then erase that slot before supplying logs to the extractor.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace QueryImpl

variable {ι κ ν : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}

/-- Move the private slot into the ambient side of a two-slot public interface. -/
def moveCoins : QueryImpl (c + (a + b)) (OracleComp ((c + a) + b)) := ⟨fun
  | .inl q => query (spec := (c + a) + b) (Sum.inl (Sum.inl q))
  | .inr (.inl q) => query (spec := (c + a) + b) (Sum.inl (Sum.inr q))
  | .inr (.inr q) => query (spec := (c + a) + b) (Sum.inr q)⟩

end QueryImpl

namespace OracleSpec.QueryLog

variable {ι κ ν : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}

/-- Reindex one entry to the layout used by the internal DSFS games. -/
def moveCoinsEntry : Sigma (c + (a + b)) → Sigma ((c + a) + b)
  | ⟨.inl q, r⟩ => ⟨.inl (.inl q), r⟩
  | ⟨.inr (.inl q), r⟩ => ⟨.inl (.inr q), r⟩
  | ⟨.inr (.inr q), r⟩ => ⟨.inr q, r⟩

/-- Remove the private entries after reindexing a chronological log. -/
theorem eraseLeft_moveCoins (log : QueryLog (c + (a + b))) :
    eraseLeft (log.map moveCoinsEntry) = log.snd := by
  rw [eraseLeft, QueryLog.snd, List.filterMap_map]
  apply List.filterMap_congr
  rintro ⟨q | (q | q), r⟩ _ <;> rfl

/-- Deleting the private entries leaves the second component unchanged. -/
theorem snd_eraseLeft (log : QueryLog ((c + a) + b)) :
    log.eraseLeft.snd = log.snd := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    rcases e with ⟨(q | q) | q, r⟩ <;> simp_all [eraseLeft, QueryLog.snd]

/-- The first component keeps only the ambient queries after erasing the private slot. -/
theorem fst_eraseLeft (log : QueryLog ((c + a) + b)) :
    log.eraseLeft.fst = log.fst.snd := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    rcases e with ⟨(q | q) | q, r⟩ <;> simp_all [eraseLeft, QueryLog.fst, QueryLog.snd]

end OracleSpec.QueryLog

namespace OracleComp

variable {ι κ ν α : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}

/-- Move the private queries into the internal DSFS ambient slot. -/
def moveCoins (p : OracleComp (c + (a + b)) α) : OracleComp ((c + a) + b) α :=
  simulateQ QueryImpl.moveCoins p

/-- Regrouping the handlers together with the queries preserves all oracle effects. -/
theorem simulateQ_moveCoins {m : Type → Type} [Monad m] [LawfulMonad m]
    (hc : QueryImpl c m) (ha : QueryImpl a m) (hb : QueryImpl b m)
    (p : OracleComp (c + (a + b)) α) :
    simulateQ ((hc + ha) + hb) p.moveCoins = simulateQ (hc + (ha + hb)) p := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q | q) <;> simp [QueryImpl.moveCoins]

/-- Record the same chronological entries after regrouping the queries. -/
theorem withQueryLog_moveCoins (p : OracleComp (c + (a + b)) α) :
    p.moveCoins.withQueryLog =
      (fun z => (z.1, z.2.map QueryLog.moveCoinsEntry)) <$> p.withQueryLog.moveCoins := by
  apply withQueryLog_simulateQ_of_query QueryImpl.moveCoins QueryLog.moveCoinsEntry
  rintro (q | q | q) <;> simp [QueryImpl.moveCoins, QueryLog.moveCoinsEntry, withQueryLog_query]

end OracleComp

namespace TaggedQueryLog

variable {ι κ ν : Type} {a : OracleSpec ι} {b : OracleSpec κ} {c : OracleSpec ν}

/-- Remove the leading oracle slot in the ambient interface while preserving source tags. -/
def eraseLeft (log : TaggedQueryLog ((c + a) + b)) : TaggedQueryLog (a + b) :=
  log.filterMap fun (tag, entry) => match entry with
    | ⟨.inl (.inr q), r⟩ => some (tag, ⟨.inl q, r⟩)
    | ⟨.inl (.inl _), _⟩ => none
    | ⟨.inr q, r⟩ => some (tag, ⟨.inr q, r⟩)

@[simp] theorem eraseLeft_cons (tag : SourceTag) (entry : Sigma ((c + a) + b))
    (xs : TaggedQueryLog ((c + a) + b)) :
    eraseLeft ((tag, entry) :: xs) = match entry with
    | ⟨.inl (.inr q), r⟩ => (tag, ⟨.inl q, r⟩) :: eraseLeft xs
    | ⟨.inl (.inl _), _⟩ => eraseLeft xs
    | ⟨.inr q, r⟩ => (tag, ⟨.inr q, r⟩) :: eraseLeft xs := by
  rcases entry with ⟨(q | q) | q, r⟩ <;> rfl

@[simp] theorem eraseLeft_nil : eraseLeft ([] : TaggedQueryLog ((c + a) + b)) = [] := rfl

@[simp] theorem eraseLeft_append (xs ys : TaggedQueryLog ((c + a) + b)) :
    (xs ++ ys).eraseLeft = xs.eraseLeft ++ ys.eraseLeft := List.filterMap_append

@[simp] theorem proverLog_eraseLeft (xs : TaggedQueryLog ((c + a) + b)) :
    xs.eraseLeft.proverLog = xs.proverLog.eraseLeft := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨tag, ⟨(q | q) | q, r⟩⟩
    all_goals cases tag <;> simp_all [eraseLeft, proverLog, QueryLog.eraseLeft]

@[simp] theorem verifierLog_eraseLeft (xs : TaggedQueryLog ((c + a) + b)) :
    xs.eraseLeft.verifierLog = xs.verifierLog.eraseLeft := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨tag, ⟨(q | q) | q, r⟩⟩
    all_goals cases tag <;> simp_all [eraseLeft, verifierLog, QueryLog.eraseLeft]

/-- Tagging and deleting a private slot commute. -/
theorem eraseLeft_tag (tag : SourceTag) (log : QueryLog ((c + a) + b)) :
    eraseLeft (log.map (tag, ·)) = log.eraseLeft.map (tag, ·) := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    rcases e with ⟨(q | q) | q, r⟩ <;>
      simp_all [eraseLeft, QueryLog.eraseLeft]

end TaggedQueryLog

namespace DuplexSpongeFS.PrivateCoins

open Hyb0Hyb1 TraceTransform DSTraceStorage

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type} [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n} {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [codec : Codec pSpec U] [∀ i, Fintype (pSpec.Message i)]
  {δ : ℕ} {T_H T_P Salt : Type} [SaltCodec U δ Salt]
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

section

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- Removing private draws leaves the sponge trace unchanged. -/
theorem dsTraceOfLog_eraseLeft
    (log : TaggedQueryLog ((unifSpec + oSpec) + duplexSpongeOracle StmtIn U)) :
    dsTraceOfLog log.eraseLeft.untagged = dsTraceOfLog log.untagged := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    rcases e with ⟨tag, ⟨(q | q) | q, r⟩⟩ <;>
      simp_all [TaggedQueryLog.eraseLeft, TaggedQueryLog.untagged, dsTraceOfLog]

omit [DecidableEq StmtIn] [SpongeUnit U] [SpongeSize U] in
private theorem eraseLeft_newEntries (tag : SourceTag)
    (st st' : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    (stdTraceNewFSEntries (oSpec := unifSpec + oSpec) (Salt := Salt) tag st st').eraseLeft =
      stdTraceNewFSEntries (oSpec := oSpec) (Salt := Salt) tag st st' := by
  unfold stdTraceNewFSEntries TaggedQueryLog.eraseLeft
  rw [List.filterMap_filterMap]
  congr 1
  funext e
  split <;> rfl

/-- Trace conversion commutes with deleting the temporary private-sampling entries. -/
theorem stdTraceScan_eraseLeft
    (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (dsTrΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace) (depthBound : ℕ)
    (log : TaggedQueryLog ((unifSpec + oSpec) + duplexSpongeOracle StmtIn U))
    (st : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    stdTraceScan (Salt := Salt) dsTrace dsTrΔ h_trΔ depthBound log.eraseLeft st =
      (fun r => (r.1, r.2.eraseLeft)) <$>
        stdTraceScan (Salt := Salt) dsTrace dsTrΔ h_trΔ depthBound log st := by
  induction log generalizing st with
  | nil => rfl
  | cons e log ih =>
    rcases e with ⟨tag, ⟨(q | q) | q, r⟩⟩
    · simpa [TaggedQueryLog.eraseLeft_cons, stdTraceScan, stdTraceStep, map_bind] using ih st
    · simp [TaggedQueryLog.eraseLeft_cons, stdTraceScan, stdTraceStep, ih]
    · rcases q with q | q | q
      · simpa [TaggedQueryLog.eraseLeft_cons, stdTraceScan, stdTraceStep, map_bind] using ih st
      · simp only [TaggedQueryLog.eraseLeft_cons, stdTraceScan, stdTraceStep,
          bind_assoc, pure_bind, map_bind, map_pure]
        refine bind_congr fun st' => ?_
        rw [ih]
        simp only [bind_map_left, TaggedQueryLog.eraseLeft_append, eraseLeft_newEntries]
      · simpa [TaggedQueryLog.eraseLeft_cons, stdTraceScan, stdTraceStep, map_bind] using ih st

/-- D2STrace cannot expose the prover's private sampling history through its translated log. -/
theorem d2sTraceSalted_eraseLeft
    (log : TaggedQueryLog ((unifSpec + oSpec) + duplexSpongeOracle StmtIn U)) :
    d2sTraceSalted (pSpec := pSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
      (Salt := Salt) log.eraseLeft =
      TaggedQueryLog.eraseLeft <$>
        d2sTraceSalted (pSpec := pSpec) (δ := δ) (T_H := T_H) (T_P := T_P) (Salt := Salt) log := by
  rw [d2sTraceSalted_eq_scan, d2sTraceSalted_eq_scan, dsTraceOfLog_eraseLeft]
  erw [stdTraceScan_eraseLeft]
  simp only [bind_map_left, map_bind, map_pure]


omit [DecidableEq StmtIn] [DecidableEq U] [∀ i, Fintype (pSpec.Message i)] in
/-- Adding private sampling to the ambient interface does not change the DSFS verifier. -/
theorem runForwardVerifierWide_insertLeft {StmtOut : Type}
    (V : Verifier oSpec StmtIn StmtOut pSpec) (x : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    runForwardVerifierWide δ (V.liftOracles (targetSpec := unifSpec + oSpec)) x π =
      (runForwardVerifierWide δ V x π).insertLeft := by
  have hh {α : Type} (X : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) α) :
      (KeyLemma.hashWide (oSpec := oSpec) X).insertLeft =
        KeyLemma.hashWide (oSpec := unifSpec + oSpec) X := by
    unfold KeyLemma.hashWide insertLeft
    simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1
  have hp {α : Type} (X : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
      (KeyLemma.permWide (oSpec := oSpec) (StmtIn := StmtIn) X).insertLeft =
        KeyLemma.permWide (oSpec := unifSpec + oSpec) (StmtIn := StmtIn) X := by
    unfold KeyLemma.permWide insertLeft
    simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1
  rw [KeyLemma.runForwardVerifierWide_eq_ambientWide,
    KeyLemma.runForwardVerifierWide_eq_ambientWide]
  simp only [insertLeft, simulateQ_bind] at hh hp ⊢
  rw [hh]
  refine bind_congr fun sponge => ?_
  rw [hp]
  refine bind_congr fun sponge => ?_
  rw [← InitialObject.rounds_eq_existing, ← InitialObject.rounds_eq_existing,
    KeyLemma.narrowWide_liftM_perm, KeyLemma.narrowWide_liftM_perm, hp]
  refine bind_congr fun result => ?_
  simp only [Verifier.liftOracles, OptionT.run_mk, KeyLemma.ambientWide,
    liftComp_def, ← QueryImpl.simulateQ_compose]
  congr 1


omit [DecidableEq StmtIn] [DecidableEq U] [∀ i, Fintype (pSpec.Message i)] in
/-- The adaptive soundness experiment is unchanged by the internal sampling-slot routing. -/
theorem soundnessExp_moveCoins {StmtOut : Type}
    [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, VCVCompatible (pSpec.Challenge i)]
    (V : Verifier oSpec StmtIn StmtOut pSpec) (impl : QueryImpl oSpec ProbComp)
    (P : OracleComp (unifSpec + (oSpec + duplexSpongeOracle StmtIn U))
      (StmtIn × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)) :
    adaptiveNARGSoundnessExp (DuplexSpongeOracleFamily.sample StmtIn U)
      (DuplexSpongeOracleFamily.withOracle (QueryImpl.id' unifSpec + impl))
      ((V.liftOracles (targetSpec := unifSpec + oSpec)).duplexSpongeFiatShamir δ).toNARG
      (liftCompRight P.moveCoins) =
    adaptiveNARGSoundnessExp (DuplexSpongeOracleFamily.sample StmtIn U)
      (DuplexSpongeOracleFamily.withOracle impl)
      (V.duplexSpongeFiatShamir δ).toNARG P := by
  rw [adaptiveNARGSoundnessExp_eq, adaptiveNARGSoundnessExp_eq]
  simp only [liftCompRight, QueryImpl.addLift_def, QueryImpl.simulateQ_add_liftComp_right,
    Verifier.toNARG, Verifier.duplexSpongeFiatShamir_verify, Fin.cons_zero, OptionT.run_mk]
  let ambient : QueryImpl oSpec (StateT (DuplexSpongeOracleFamily StmtIn U) ProbComp) :=
    ⟨fun q => StateT.lift (impl q)⟩
  let coins : QueryImpl unifSpec (StateT (DuplexSpongeOracleFamily StmtIn U) ProbComp) :=
    ⟨fun q => StateT.lift ((QueryImpl.id' unifSpec) q)⟩
  have hImpl : DuplexSpongeOracleFamily.withOracle (StartType := StmtIn) (U := U) impl =
      ambient + DuplexSpongeOracleFamily.answer (StartType := StmtIn) (U := U) := by
    ext q : 1
    cases q <;> simp [DuplexSpongeOracleFamily.withOracle, ambient]
  have hImpl' : DuplexSpongeOracleFamily.withOracle (StartType := StmtIn) (U := U)
      (QueryImpl.id' unifSpec + impl) =
      (coins + ambient) + DuplexSpongeOracleFamily.answer (StartType := StmtIn) (U := U) := by
    ext q : 1
    rcases q with (q | q) | q <;> simp [DuplexSpongeOracleFamily.withOracle, ambient, coins]
  simp only [hImpl, hImpl', QueryImpl.liftTarget_self, simulateQ_moveCoins,
    runForwardVerifierWide_insertLeft, simulateQ_insertLeft]
  rfl

end
end DuplexSpongeFS.PrivateCoins

namespace DuplexSpongeFS.PrivateCoins

open TraceTransform DSTraceStorage

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn WitIn : Type}
  [VCVCompatible StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [codec : Codec pSpec U] [∀ i, VCVCompatible (pSpec.Message i)]
  [∀ i, VCVCompatible (pSpec.Challenge i)]
  {δ : ℕ} {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

section

noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)
noncomputable local instance (i : pSpec.ChallengeIdx) : SampleableType (pSpec.Challenge i) :=
  (SampleableType.ofFintype _)

/-- Construction 6.3 with the supplied SR extractor and stateless ambient handler.
This proof-level view uses the ideal `dsfsNARGExtractor` and `Fintype`-derived samplers; it
does not provide an executable state-restoration extractor. -/
noncomputable def dsfsSRExtractor (impl : QueryImpl oSpec ProbComp)
    (E : Extractor.StateRestoration oSpec StmtIn WitIn Unit pSpec (Salt := Salt))
    (x : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (trP trV : QueryLog (oSpec + duplexSpongeOracle StmtIn U)) : OptionT ProbComp WitIn :=
  OptionT.mk (simulateQ (impl + d2sPrivateImpl (U := U))
    (dsfsNARGExtractor (T_H := T_H) (T_P := T_P) (dsfsSRBaseExtractor E) x π trP trV).run)

omit [DecidableEq U] [VCVCompatible StmtIn] [SpongeUnit U] [SpongeSize U] codec in
/-- Delegating to the SR extractor uses ambient queries and its own private coins only. -/
private theorem eval_dsfsSRBaseExtractor (impl : QueryImpl oSpec ProbComp)
    (E : Extractor.StateRestoration oSpec StmtIn WitIn Unit pSpec (Salt := Salt))
    (x : StmtIn) (π : FSSaltedNARGString pSpec Salt)
    (trP trV : QueryLog (oSpec + srVerifierMessageOracle (StmtIn × Salt) pSpec)) :
    simulateQ (impl + d2sPrivateImpl (U := U)) (dsfsSRBaseExtractor E x π trP trV).run =
      simulateQ (QueryImpl.id' unifSpec + impl)
        (CanonicalFS.fsSRDelegatingExtractor E x π trP trV).run := by
  rw [dsfsSRBaseExtractor_run]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  cases q with
  | inl q => simp [dsfsSRExtractionRoute, d2sPrivateImpl]
  | inr q => simp [dsfsSRExtractionRoute]


omit [VCVCompatible StmtIn] in
/-- Separate trace-translation sampling from the delegated SR extraction. -/
theorem dsfsSRExtractor_run (impl : QueryImpl oSpec ProbComp)
    (E : Extractor.StateRestoration oSpec StmtIn WitIn Unit pSpec (Salt := Salt))
    (x : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (trP trV : QueryLog (oSpec + duplexSpongeOracle StmtIn U)) :
    (dsfsSRExtractor (T_H := T_H) (T_P := T_P) impl E x π trP trV).run = (do
      let translated ← simulateQ (ProverTransform.d2sUnitSampleImpl (U := U))
        (d2sTraceSalted (δ := δ) (T_H := T_H) (T_P := T_P) (Salt := Salt)
          (trP.map (SourceTag.prover, ·) ++ trV.map (SourceTag.verifier, ·))).run
      let log := translated.getD []
      simulateQ (QueryImpl.id' unifSpec + impl)
        (CanonicalFS.fsSRDelegatingExtractor E x (SaltCodec.encode π.1, π.2)
          log.proverLog log.verifierLog).run) := by
  have hSample {α : Type} (c : OracleComp (Unit →ₒ U) α) :
      simulateQ (impl + d2sPrivateImpl (U := U))
        (liftComp c (oSpec + ((Unit →ₒ U) + unifSpec))) =
        simulateQ (ProverTransform.d2sUnitSampleImpl (U := U)) c := by
    rw [show liftComp c (oSpec + ((Unit →ₒ U) + unifSpec)) =
      liftComp (liftComp c ((Unit →ₒ U) + unifSpec)) _ from by
        simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
        rfl]
    rw [QueryImpl.simulateQ_add_liftComp_right]
    exact QueryImpl.simulateQ_add_liftComp_left _ _ c
  unfold dsfsSRExtractor dsfsNARGExtractor dsfsNonRewindingExtractor
  simp only [OptionT.run_mk, OptionT.run_bind, OptionT.run_lift,
    Option.elimM, Option.elim_some, bind_assoc, pure_bind, Fin.cons_zero,
    simulateQ_bind, hSample, eval_dsfsSRBaseExtractor]


omit [VCVCompatible StmtIn] in
/-- The chosen extractor ignores private draws carried through the temporary ambient slot. -/
theorem dsfsSRExtractor_eraseLeft (impl : QueryImpl oSpec ProbComp)
    (E : Extractor.StateRestoration oSpec StmtIn WitIn Unit pSpec (Salt := Salt))
    (x : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (trP trV : QueryLog ((unifSpec + oSpec) + duplexSpongeOracle StmtIn U)) :
    dsfsSRExtractor (T_H := T_H) (T_P := T_P) (QueryImpl.id' unifSpec + impl)
      (Verifier.StateRestoration.addPrivateCoinsExtractor (Salt := Salt) E) x π trP trV =
    dsfsSRExtractor (T_H := T_H) (T_P := T_P) impl E x π
      trP.eraseLeft trV.eraseLeft := by
  apply OptionT.ext
  rw [dsfsSRExtractor_run, dsfsSRExtractor_run]
  rw [← TaggedQueryLog.eraseLeft_tag, ← TaggedQueryLog.eraseLeft_tag,
    ← TaggedQueryLog.eraseLeft_append, d2sTraceSalted_eraseLeft]
  simp only [OptionT.run_map, simulateQ_map, bind_map_left]
  apply bind_congr
  intro translated
  cases translated with
  | none =>
    simp only [Option.getD_none, Option.map_none]
    exact QueryImpl.simulateQ_add_liftComp_right _ _ _
  | some log =>
    simp only [Option.getD_some, Option.map_some,
      TaggedQueryLog.proverLog_eraseLeft, TaggedQueryLog.verifierLog_eraseLeft,
      CanonicalFS.fsSRDelegatingExtractor, Verifier.StateRestoration.addPrivateCoinsExtractor,
      QueryLog.snd_eraseLeft, QueryLog.fst_eraseLeft, OptionT.run_mk, liftCompRight]
    exact QueryImpl.simulateQ_add_liftComp_right _ _ _


/-- Routing the prover's private samples through the ambient slot preserves its KS experiment. -/
theorem knowledgeSoundnessExp_moveCoins {StmtOut : Type}
    (V : Verifier oSpec StmtIn StmtOut pSpec) (impl : QueryImpl oSpec ProbComp)
    (E : Extractor.StateRestoration oSpec StmtIn WitIn Unit pSpec (Salt := Salt))
    (P : OracleComp (unifSpec + (oSpec + duplexSpongeOracle StmtIn U))
      (StmtIn × DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)) :
    adaptiveNARGKnowledgeSoundnessExp (DuplexSpongeOracleFamily.sample StmtIn U)
      (DuplexSpongeOracleFamily.withOracle (QueryImpl.id' unifSpec + impl))
      ((V.liftOracles (targetSpec := unifSpec + oSpec)).duplexSpongeFiatShamir δ).toNARG
      (liftNARGExtractor (dsfsSRExtractor (T_H := T_H) (T_P := T_P)
        (QueryImpl.id' unifSpec + impl)
        (Verifier.StateRestoration.addPrivateCoinsExtractor (Salt := Salt) E)))
      (liftCompRight P.moveCoins) =
    adaptiveNARGKnowledgeSoundnessExp (DuplexSpongeOracleFamily.sample StmtIn U)
      (DuplexSpongeOracleFamily.withOracle impl)
      (V.duplexSpongeFiatShamir δ).toNARG
      (liftNARGExtractor (dsfsSRExtractor (T_H := T_H) (T_P := T_P) impl E)) P := by
  rw [adaptiveNARGKnowledgeSoundnessExp_liftComp,
    adaptiveNARGKnowledgeSoundnessExp_liftNARGExtractor]
  let ambient : QueryImpl oSpec (StateT (DuplexSpongeOracleFamily StmtIn U) ProbComp) :=
    ⟨fun q => StateT.lift (impl q)⟩
  let coins : QueryImpl unifSpec (StateT (DuplexSpongeOracleFamily StmtIn U) ProbComp) :=
    ⟨fun q => StateT.lift ((QueryImpl.id' unifSpec) q)⟩
  have hImpl : DuplexSpongeOracleFamily.withOracle (StartType := StmtIn) (U := U) impl =
      ambient + DuplexSpongeOracleFamily.answer (StartType := StmtIn) (U := U) := by
    ext q : 1
    cases q <;> simp [DuplexSpongeOracleFamily.withOracle, ambient]
  have hImpl' : DuplexSpongeOracleFamily.withOracle (StartType := StmtIn) (U := U)
      (QueryImpl.id' unifSpec + impl) =
      (coins + ambient) + DuplexSpongeOracleFamily.answer (StartType := StmtIn) (U := U) := by
    ext q : 1
    rcases q with (q | q) | q <;> simp [DuplexSpongeOracleFamily.withOracle, ambient, coins]
  have hErase (log : QueryLog (oSpec + duplexSpongeOracle StmtIn U)) :
      (log.insertLeft (c := unifSpec)).eraseLeft = log := by
    rw [QueryLog.insertLeft, QueryLog.eraseLeft, List.filterMap_map]
    refine (List.filterMap_congr (g := some) ?_).trans List.filterMap_some
    rintro ⟨q | q, r⟩ _ <;> rfl
  simp only [NARG.Verifier.runWithLog, Verifier.toNARG,
    Verifier.duplexSpongeFiatShamir_verify, Fin.cons_zero,
    OptionT.run_mk, runForwardVerifierWide_insertLeft, withQueryLog_insertLeft,
    withQueryLog_moveCoins, bind_map_left, simulateQ_bind,
    simulateQ_pure, QueryImpl.addLift_def, QueryImpl.liftTarget_self,
    QueryImpl.simulateQ_add_liftComp_right, hImpl, hImpl',
    simulateQ_moveCoins, simulateQ_insertLeft]
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure,
    map_bind, bind_map_left, pure_bind, bind_assoc,
    dsfsSRExtractor_eraseLeft, QueryLog.eraseLeft_moveCoins]
  apply bind_congr
  intro state
  apply bind_congr
  intro proverResult
  apply bind_congr
  intro verifierResult
  simp only [QueryLog.publicQueries, hErase]



end
end DuplexSpongeFS.PrivateCoins
