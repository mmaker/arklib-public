/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.CanonicalKernel
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.SharedLeftCoup
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Permutation.RetainedExecution

/-!
# The canonical game and the completed ghost

The canonical `Hyb₁` game and the completed ghost experiment have the same unnormalized measure
on good outputs. With the ghost/real coupling, `Δ(Hyb₀, Hyb₁)` is at most the canonical bad-event
probability ([CO25, Claim 5.21]).
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec OracleComp.ProgramLogic.Relational MeasureTheory
open OracleComp.Subdistribution
open scoped ENNReal

open OracleComp.ProgramLogic.Relational

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Partial
noncomputable section

/-- Guarding a native query agrees with the total face normalizer; both reject an abort. -/
lemma restrict_step {ι κ M C E : Type} {src : OracleSpec ι} {mid : OracleSpec κ}
    (inner : QueryImpl src (StateT M (OptionT (OracleComp mid))))
    (outer : QueryImpl mid (StateT C ProbComp)) (idle : QueryImpl src ProbComp)
    (emit : SourceTag → QueryLog mid → List E) (good : State M C E → Prop)
    [DecidablePred good] (dead : ∀ c l phase, ¬good ⟨none,c,l,phase⟩)
    (q : src.Domain) (s : State M C E) :
    (letI : MeasurableSpace (src.Range q × State M C E) := ⊤;
      𝒟[restrictPartial ((handler inner outer emit q).run s) (fun z => good z.2)] =
      𝒟[retain ((CanonicalObserver.handler inner outer idle emit q).run s)
        (fun z => good z.2) id]) := by
  let : MeasurableSpace (src.Range q × State M C E) := ⊤
  refine evalDist_eq_of_run_eq _ _ (evalDistEq_iff_evalDist_eq.mpr ?_)
  let : MeasurableSpace (Option (src.Range q × State M C E)) := ⊤
  rcases s with ⟨live,cache,log,phase⟩
  cases live with
  | none =>
    simp only [handler, CanonicalObserver.handler, StateT.run_mk,
      restrictPartial, failure_bind, OptionT.run_failure, retain, OptionT.run_mk,
      map_bind, map_pure, id_eq, dead, ite_false]
    exact (OracleComp.evalDist_bind_const (idle q) (pure none)).symm
  | some m =>
    simp only [handler, CanonicalObserver.handler, StateT.run_mk,
      restrictPartial, OptionT.run_bind, OptionT.run_mk, Option.elimM,
      retain, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    apply evalDist_bind_congr
    rintro ⟨⟨result,fragment⟩,carrier⟩
    cases result with
    | none =>
      simp only [finish, Option.map_none, Option.elim_none,
        bind_assoc, pure_bind, Function.comp_apply, id_eq, dead, ite_false]
      exact (OracleComp.evalDist_bind_const (idle q) (pure none)).symm
    | some result =>
      by_cases accepted : good ⟨some result.2,carrier,log ++ emit phase fragment,phase⟩ <;>
        simp [finish, accepted]

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Partial
namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Partial
noncomputable section
universe v

/-- The prover and verifier phases on one shared state; an abort short-circuits. -/
def twoPhase {ι S A B : Type} {spec : OracleSpec ι} {m : Type → Type v} [Monad m]
    (impl : QueryImpl spec (StateT S m)) (flip : S → S)
    (P : OracleComp spec A) (Q : A → OracleComp spec B) : StateT S m (A × B) :=
  StateT.mk fun s => do
    let first ← (simulateQ impl P).run s
    let last ← (simulateQ impl (Q first.1)).run (flip first.2)
    pure ((first.1,last.1),last.2)

/-- A local kernel law on supported states, together with the phase readout law, lifts to both
phases. -/
lemma twoPhase_intertwine
    {ι S T A B : Type} {spec : OracleSpec ι} {m : Type → Type v}
    [Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]
    [MonadAttach m] [LawfulMonadAttach m]
    (source : QueryImpl spec (StateT S m)) (target : QueryImpl spec (StateT T m))
    (kernel : S → m T) (invariant : S → Prop)
    (closed : ∀ q s, invariant s → ∀ z ∈ support ((source q).run s), invariant z.2)
    (step : ∀ q s, invariant s →
      (letI : MeasurableSpace (spec.Range q × T) := ⊤;
        𝒟[(source q).run s >>= fun z => kernel z.2 >>= fun t => pure (z.1,t)] =
        𝒟[kernel s >>= fun t => (target q).run t]))
    (flipS : S → S) (flipT : T → T)
    (flip_closed : ∀ s, invariant s → invariant (flipS s))
    (flip_kernel : ∀ s, invariant s →
      (letI : MeasurableSpace T := ⊤; 𝒟[kernel (flipS s)] = 𝒟[flipT <$> kernel s]))
    (P : OracleComp spec A) (Q : A → OracleComp spec B) (s : S) (hs : invariant s) :
    (letI : MeasurableSpace ((A × B) × T) := ⊤;
      𝒟[(twoPhase source flipS P Q).run s >>= fun z => kernel z.2 >>= fun t => pure (z.1,t)] =
      𝒟[kernel s >>= fun t => (twoPhase target flipT P Q).run t]) := by
  let : MeasurableSpace T := ⊤
  let : MeasurableSpace (A × T) := ⊤
  let : MeasurableSpace (A × S) := ⊤
  let : MeasurableSpace (B × T) := ⊤
  let : MeasurableSpace ((A × B) × T) := ⊤
  have whole {C : Type} (X : OracleComp spec C) (s : S) (hs : invariant s) :=
    simulateQ_intertwine_of_invariant source target kernel invariant closed
      (fun q s hs => evalDistEq_iff_evalDist_eq.mpr (step q s hs)) X s hs
  simp only [twoPhase, StateT.run_mk, bind_assoc]
  calc
    _ = 𝒟[(simulateQ source P).run s >>= fun first => kernel first.2 >>= fun t =>
        (simulateQ target (Q first.1)).run (flipT t) >>= fun last =>
          pure ((first.1,last.1),last.2)] := by
      apply evalDist_bind_congr_ae _ _ _ Measurable.of_discrete Measurable.of_discrete
      apply evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete
      intro first supported
      have hf := simulateQ_run_preservesInv source invariant closed P s hs _ supported
      have phaseLaw := ((evalDistEq_iff_evalDist_eq.mpr (flip_kernel first.2 hf)).bind_left
        (fun t => (simulateQ target (Q first.1)).run t)).evalDist_eq
      have h := (whole (Q first.1) (flipS first.2) (flip_closed first.2 hf)).trans phaseLaw
      have mapped := ((evalDistEq_iff_evalDist_eq.mpr h).map
        (fun last : B × T => ((first.1,last.1),last.2))).evalDist_eq
      simpa only [bind_map_left, map_bind, map_pure, bind_assoc, pure_bind,
        map_eq_bind_pure_comp, Function.comp_def] using mapped
    _ = _ := by
      have h := ((evalDistEq_iff_evalDist_eq.mpr (whole P s hs)).bind_left
        (fun first : A × T => (simulateQ target (Q first.1)).run (flipT first.2) >>= fun last =>
          pure ((first.1,last.1),last.2))).evalDist_eq
      simpa only [bind_assoc, pure_bind] using h

/-- The deterministic phase switch preserves the terminal-good restriction. -/
lemma guarded_twoPhase {ι S A B : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT S (OptionT ProbComp)))
    (good : S → Prop) [DecidablePred good]
    (absorbing : ∀ q s, ¬good s → ∀ z ∈ support ((impl q).run s), ¬good z.2)
    (flip : S → S) (flip_good : ∀ s, good (flip s) ↔ good s)
    (P : OracleComp spec A) (Q : A → OracleComp spec B) (s : S) (hs : good s) :
    (letI : MeasurableSpace ((A × B) × S) := ⊤;
      𝒟[(twoPhase (guardedPartialHandler impl good) flip P Q).run s] =
      𝒟[restrictPartial ((twoPhase impl flip P Q).run s) (fun z => good z.2)]) := by
  let : MeasurableSpace (A × S) := ⊤
  let : MeasurableSpace ((A × B) × S) := ⊤
  have first := (guardedPartial_run_measure impl good absorbing P s)
  rw [ite_eq_left hs, ← restrictPartial_measure] at first
  simp only [twoPhase, StateT.run_mk]
  calc
    _ = 𝒟[(simulateQ (guardedPartialHandler impl good) P).run s >>= fun first =>
        restrictPartial ((simulateQ impl (Q first.1)).run (flip first.2)) (fun z => good z.2) >>=
          fun last => pure ((first.1,last.1),last.2)] := by
      apply evalDist_bind_congr_ae _ _ _ Measurable.of_discrete Measurable.of_discrete
      apply evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete
      intro first supported
      have accepted := simulateQ_run_preservesInv (guardedPartialHandler impl good) good
        (fun q st _ z hz => restrictPartial_good ((impl q).run st) (fun z => good z.2) hz)
        P s hs _ supported
      have last := guardedPartial_run_measure impl good absorbing (Q first.1) (flip first.2)
      rw [ite_eq_left ((flip_good first.2).mpr accepted), ← restrictPartial_measure] at last
      exact ((evalDistEq_iff_evalDist_eq.mpr last).bind_left _).evalDist_eq
    _ = 𝒟[restrictPartial ((simulateQ impl P).run s) (fun z => good z.2) >>= fun first =>
        restrictPartial ((simulateQ impl (Q first.1)).run (flip first.2) >>=
          fun last => pure ((first.1,last.1),last.2)) (fun z => good z.2)] := by
      refine (((evalDistEq_iff_evalDist_eq.mpr first).bind_left _).evalDist_eq).trans ?_
      apply evalDist_bind_congr
      intro first
      simp only [restrictPartial, bind_assoc]
      apply evalDist_bind_congr
      intro last
      by_cases h : good last.2 <;> simp [h]
    _ = _ := by
      apply restrictPartial_bind
      intro first _ rejected last supported
      obtain ⟨z,hz,heq⟩ := (mem_support_bind_iff _ _ _).mp supported
      have eq := (mem_support_pure_iff _ _).mp heq
      subst eq
      exact simulateQ_run_preservesInv impl (fun s => ¬good s) absorbing (Q first.1)
        (flip first.2) (fun hg => rejected ((flip_good first.2).mp hg)) _ hz

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Partial

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Native
open DuplexSpongeFS DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.TraceTransform DuplexSpongeFS.Backtrack
open DuplexSpongeFS.KeyLemma.Hyb0Hyb1
open ProtocolSpec OracleComp.ProgramLogic.Relational
noncomputable section

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} [VCVCompatible StmtIn]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local instance instSampleableUCanonicalGame : SampleableType U := (SampleableType.ofFintype _)
local notation "GSpec" => gSpec (U := U) StmtIn pSpec δ
local notation "Source" => oSpec + duplexSpongeOracle StmtIn U
local notation "QS" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Memo" => QS × PUnit
local notation "Cache" => QueryCache (gSpec (U := U) StmtIn pSpec δ)
local notation "Entry" => SourceTag × Sigma (oSpec + GSpec)
local notation "CS" => State Memo Cache Entry
local notation "NARG" => DSFSTypedNARGString pSpec U δ

attribute [local instance] Classical.propDecidable

lemma partial_guard_eq (impl : QueryImpl oSpec ProbComp) (q : (Source).Domain) (s : CS) :
    (letI : MeasurableSpace ((Source).Range q × CS) := ⊤;
      𝒟[restrictPartial ((partialImpl impl q).run s) (fun z => ¬canonicalBad z.2)] =
      𝒟[retain ((canonicalImpl impl q).run s) (fun z => ¬canonicalBad z.2) id]) :=
  Partial.restrict_step sourceImpl (hybVerifierMessageCacheImpl (U := U) impl)
    (idle impl) emit (fun s => ¬canonicalBad s) (fun _ _ _ => by simp [canonicalBad]) q s

local notation "GS" => GhostState oSpec StmtIn pSpec U δ T_H T_P

def partialReadout (s : GS) : OptionT ProbComp CS :=
  maskedKernel completionReadout (fun s => ¬canonicalBad s) s

def partialGuard (impl : QueryImpl oSpec ProbComp) :
    QueryImpl Source (StateT CS (OptionT ProbComp)) :=
  ⟨fun q => StateT.mk fun s =>
    restrictPartial ((partialImpl impl q).run s) (fun z => ¬canonicalBad z.2)⟩

lemma partialReadout_step (hnd : NondegenerateRounds pSpec)
    (impl : QueryImpl oSpec ProbComp) (q : (Source).Domain) (s : GS)
    (reachable : GhostReachable s) :
    (letI : MeasurableSpace ((Source).Range q × CS) := ⊤;
      𝒟[(liftedHandler (ghostImpl impl) q).run s >>= fun z =>
        partialReadout z.2 >>= fun t => pure (z.1,t)] =
      𝒟[partialReadout s >>= fun t => (partialGuard impl q).run t]) := by
  let : MeasurableSpace ((Source).Range q × CS) := ⊤
  have localLaw := masked_kernel (ghostImpl impl) (canonicalImpl impl) completionReadout
    (fun s => ¬ghostBad s) (fun s => ¬canonicalBad s)
    (fun s t ht => not_congr (completionReadout_bad ht))
    (fun q s bad z hz good => good (ghostBad_mono impl s q (not_not.mp bad) z hz)) q s
    (fun good => evalDistEq_iff_evalDist_eq.mpr
      (completionReadout_step_clean hnd impl q s reachable good))
  exact localLaw.trans (evalDist_bind_congr _ _ _ (fun t => (partial_guard_eq impl q t).symm))

local notation "RawOut" => StmtIn × Option StmtOut × NARG × List Entry

def partialRead (r : ((StmtIn × NARG) × Option StmtOut) × CS) : Option RawOut × CS :=
  (some (r.1.1.1,if r.2.live.isSome then r.1.2 else none,r.1.1.2,r.2.log),r.2)

def partialGame (impl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) : OptionT ProbComp (Option RawOut × CS) :=
  partialRead <$> (Partial.twoPhase (partialImpl impl) flip P
    (fun a => runForwardVerifierWide δ V a.1 a.2)).run init

/-- On good final states, the `OptionT` execution is the native experiment; both abort cases
are bad. -/
lemma partialGame_eq_native_good (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    (letI : MeasurableSpace (Option RawOut × CS) := ⊤;
      𝒟[restrictPartial (partialGame (T_H := T_H) (T_P := T_P) impl V P)
        (fun z => ¬canonicalBad z.2)] =
      𝒟[retain (nativeGame (T_H := T_H) (T_P := T_P) impl V P)
        (fun z => ¬canonicalBad z.2) id]) := by
  let : MeasurableSpace (Option RawOut × CS) := ⊤
  refine evalDist_eq_of_run_eq _ _ (evalDistEq_iff_evalDist_eq.mpr ?_)
  let : MeasurableSpace (Option (Option RawOut × CS)) := ⊤
  have equal : (restrictPartial (partialGame (T_H := T_H) (T_P := T_P) impl V P)
        (fun z => ¬canonicalBad z.2)).run =
      (retain (nativeGame (T_H := T_H) (T_P := T_P) impl V P)
        (fun z => ¬canonicalBad z.2) id).run := by
    simp only [restrictPartial, partialGame, Partial.twoPhase, StateT.run_mk,
      OptionT.run_bind, Option.elimM,
      partial_run, init, nativeGame, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply, retain, OptionT.run_mk]
    apply bind_congr
    intro pr
    cases hp : pr.1.1 with
    | none => simp [Partial.finish, hp, finish, canonicalBad]
    | some first =>
      simp only [Partial.finish, hp, Option.map_some, Option.elim_some,
        finish, flip, List.nil_append]
      rw [partial_run]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      apply bind_congr
      intro vr
      cases hv : vr.1.1 with
      | none => simp [Partial.finish, hv, canonicalBad]
      | some last =>
        simp only [Partial.finish, hv, Option.map_some, Option.elim_some,
          partialRead, Option.getD_some]
        by_cases good : ¬canonicalBad (⟨some last.2,vr.2,
            emit .prover pr.1.2 ++ emit .verifier vr.1.2,.verifier⟩ : CS) <;>
          simp [good]
  exact congrArg evalDist equal

/-- Lifting the base monad preserves the two-phase law. -/
lemma lifted_twoPhase {A B : Type} (impl : QueryImpl oSpec ProbComp)
    (P : OracleComp Source A) (Q : A → OracleComp Source B) (s : GS) :
    (letI : MeasurableSpace ((A × B) × GS) := ⊤;
      𝒟[(Partial.twoPhase (liftedHandler (ghostImpl impl))
        (fun s => {s with phase := .verifier}) P Q).run s] =
      𝒟[(OptionT.lift ((Partial.twoPhase (ghostImpl impl)
        (fun s => {s with phase := .verifier}) P Q).run s))]) := by
  let : MeasurableSpace (A × GS) := ⊤
  let : MeasurableSpace (B × GS) := ⊤
  let : MeasurableSpace ((A × B) × GS) := ⊤
  simp only [Partial.twoPhase, StateT.run_mk, OptionT.evalDist_lift,
    evalDist_bind_of_discrete, lifted_run_measure, evalDist_pure]

/-- Successful native steps extend the trace, so badness persists. -/
lemma partialBad_mono (impl : QueryImpl oSpec ProbComp) (q : (Source).Domain)
    (s : CS) (bad : canonicalBad s) {z : (Source).Range q × CS}
    (hz : z ∈ support ((partialImpl impl q).run s)) : canonicalBad z.2 := by
  rcases s with ⟨live, cache, log, phase⟩
  cases live with
  | none => simp [partialImpl, Partial.handler] at hz
  | some memo =>
    rcases memo with ⟨qs, memo⟩
    change some z ∈ support (Partial.finish emit phase log <$>
      loggedRun (hybVerifierMessageCacheImpl (U := U) impl) cache
        (((sourceImpl q).run (qs, memo)).run)) at hz
    rw [support_map] at hz
    obtain ⟨r, hr, eq⟩ := hz
    have native := mem_support_of_mem_support_loggedRun
      (hybVerifierMessageCacheImpl (U := U) impl) cache _ hr
    rcases q with ambient | ds
    · rw [source_ambient] at native
      obtain ⟨a, -, ha⟩ := (mem_support_bind_iff _ _ _).mp native
      have ha := (mem_support_pure_iff _ _).mp ha
      simp only [Partial.finish, ha, Option.map_some] at eq
      have eq := Option.some.inj eq
      subst z
      exact bad
    · have before : BadEventDS.E qs.trace := bad
      rw [source_ds, support_map] at native
      obtain ⟨raw, hraw, heq⟩ := native
      have literal := support_simulateQ_subset (stepInj (oSpec := oSpec) (U := U) GSpec) _ hraw
      cases raw with
      | none => simp [Partial.finish, ← heq] at eq
      | some pair =>
        rcases pair with ⟨answer, qs'⟩
        simp only [Option.map_some] at heq
        simp only [Partial.finish, ← heq, Option.map_some] at eq
        have eq := Option.some.inj eq
        subst z
        change BadEventDS.E qs'.trace
        rw [d2sQueryStep_trace_append ds qs _ literal answer qs' rfl]
        exact E_mono_append _ _ before

omit [∀ i, VCVCompatible (pSpec.Message i)] in
lemma partialReadout_flip (s : GS) :
    partialReadout ({s with phase := .verifier} : GS) = flip <$> partialReadout s := by
  apply OptionT.ext
  simp only [partialReadout, maskedKernel, retain, OptionT.run_mk,
    completionReadout_flip, OptionT.run_map, Functor.map_map]
  congr 1
  funext t
  by_cases accepted : ¬canonicalBad t <;> simp [flip, canonicalBad] at accepted ⊢ <;>
    simp [accepted,flip]

omit [∀ i, VCVCompatible (pSpec.Message i)] in
lemma canonical_init_good : ¬canonicalBad (init : CS) := by
  apply (not_congr (completionReadout_bad (s := (ghostInit : GS)) (t := (init : CS))
    (by rw [completionReadout_init]; simp))).mpr
  exact not_ghostBad_ghostInit

omit [∀ i, VCVCompatible (pSpec.Message i)] in
lemma partialReadout_init : partialReadout (ghostInit : GS) = pure (init : CS) := by
  apply OptionT.ext
  simp [partialReadout, maskedKernel, retain, completionReadout_init, canonical_init_good]

/-- The partial readout of a ghost execution has zero mass on bad histories, so it absorbs any
later continuation. -/
lemma partialReadout_twoPhase (hnd : NondegenerateRounds pSpec)
    (impl : QueryImpl oSpec ProbComp) {A B : Type}
    (P : OracleComp Source A) (Q : A → OracleComp Source B) :
    (letI : MeasurableSpace ((A × B) × CS) := ⊤;
      𝒟[(Partial.twoPhase (liftedHandler (ghostImpl impl))
          (fun s => {s with phase := .verifier}) P Q).run (ghostInit : GS) >>= fun z =>
        partialReadout z.2 >>= fun t => pure (z.1,t)] =
      𝒟[(Partial.twoPhase (partialGuard impl) flip P Q).run (init : CS)]) := by
  let : MeasurableSpace ((A × B) × CS) := ⊤
  let : MeasurableSpace CS := ⊤
  have whole := Partial.twoPhase_intertwine (liftedHandler (ghostImpl impl))
    (partialGuard impl) partialReadout GhostReachable
    (fun q s hs z hz => GhostReachable.step hs impl q z
      (by simpa only [liftedHandler, StateT.run_mk, OptionT.support_lift] using hz))
    (partialReadout_step hnd impl)
    (fun s => {s with phase := .verifier}) flip
    (fun s hs => GhostReachable.phase hs .verifier)
    (fun s _ => congrArg evalDist (partialReadout_flip s)) P Q (ghostInit : GS) .init
  simpa only [partialReadout_init, pure_bind] using whole

lemma partial_guardedGame_good (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    (letI : MeasurableSpace (Option RawOut × CS) := ⊤;
      𝒟[partialRead <$> (Partial.twoPhase (partialGuard impl) flip P
        (fun a => runForwardVerifierWide δ V a.1 a.2)).run (init : CS)] =
      𝒟[restrictPartial (partialGame (T_H := T_H) (T_P := T_P) impl V P)
        (fun z => ¬canonicalBad z.2)]) := by
  let : MeasurableSpace (Option RawOut × CS) := ⊤
  have h := Partial.guarded_twoPhase (partialImpl impl) (fun s => ¬canonicalBad s)
    (fun q s hb z hz good => good (partialBad_mono impl q s (not_not.mp hb) hz))
    flip (fun _ => Iff.rfl) P (fun a => runForwardVerifierWide δ V a.1 a.2)
    (init : CS) canonical_init_good
  refine ((evalDistEq_iff_evalDist_eq.mpr h).map partialRead).evalDist_eq.trans ?_
  congr 1
  simp only [restrictPartial, partialGame, map_bind, bind_map_left]
  apply bind_congr
  intro z
  by_cases accepted : ¬canonicalBad z.2 <;> simp [accepted,partialRead]

/-- The ghost execution with its pool completed only at the final readout. -/
def plainCompletedGame (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    ProbComp (Option RawOut × CS) := do
  let z ← (Partial.twoPhase (ghostImpl impl) (fun s => {s with phase := .verifier}) P
    (fun a => runForwardVerifierWide δ V a.1 a.2)).run (ghostInit : GS)
  let target ← completionReadout z.2
  pure (partialRead (z.1,target))

def sourceMaskedGame (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    OptionT ProbComp (Option RawOut × CS) :=
  partialRead <$> ((Partial.twoPhase (liftedHandler (ghostImpl impl))
    (fun s => {s with phase := .verifier}) P
    (fun a => runForwardVerifierWide δ V a.1 a.2)).run (ghostInit : GS) >>= fun z =>
      partialReadout z.2 >>= fun target => pure (z.1,target))

lemma sourceMaskedGame_eq_retain (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    (letI : MeasurableSpace (Option RawOut × CS) := ⊤;
      𝒟[sourceMaskedGame (T_H := T_H) (T_P := T_P) impl V P] =
      𝒟[retain (plainCompletedGame (T_H := T_H) (T_P := T_P) impl V P)
        (fun z => ¬canonicalBad z.2) id]) := by
  let : MeasurableSpace (Option RawOut × CS) := ⊤
  let : MeasurableSpace (((StmtIn × NARG) × Option StmtOut) × CS) := ⊤
  have before := (((evalDistEq_iff_evalDist_eq.mpr
    (lifted_twoPhase impl P (fun a => runForwardVerifierWide δ V a.1 a.2)
      (ghostInit : GS))).bind_left
    (fun z => partialReadout z.2 >>= fun target => pure (z.1,target))).map
      partialRead).evalDist_eq
  refine before.trans ?_
  let action : OptionT ProbComp (Option RawOut × CS) := partialRead <$>
    (OptionT.lift ((Partial.twoPhase (ghostImpl impl) (fun s => {s with phase := .verifier})
      P (fun a => runForwardVerifierWide δ V a.1 a.2)).run (ghostInit : GS)) >>= fun z =>
      partialReadout z.2 >>= fun target => pure (z.1,target))
  change 𝒟[action] = _
  refine evalDist_eq_of_run_eq _ _ (evalDistEq_iff_evalDist_eq.mpr ?_)
  let : MeasurableSpace (Option (Option RawOut × CS)) := ⊤
  have equal : action.run = (retain (plainCompletedGame (T_H := T_H) (T_P := T_P) impl V P)
        (fun z => ¬canonicalBad z.2) id).run := by
    simp only [action, OptionT.run_lift, plainCompletedGame,
      partialReadout, maskedKernel, retain, OptionT.run_bind, OptionT.run_mk,
      OptionT.run_pure, Option.elimM, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    apply bind_congr
    intro z
    apply bind_congr
    intro target
    by_cases good : ¬canonicalBad target <;> simp [good,partialRead]
  exact congrArg evalDist equal

/-- On good final states, the native experiment and the completed ghost execution have the same
joint law. -/
lemma native_plain_good_law (hnd : NondegenerateRounds pSpec)
    (impl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    (letI : MeasurableSpace (Option RawOut × CS) := ⊤;
      𝒟[retain (nativeGame (T_H := T_H) (T_P := T_P) impl V P)
        (fun z => ¬canonicalBad z.2) id] =
      𝒟[retain (plainCompletedGame (T_H := T_H) (T_P := T_P) impl V P)
        (fun z => ¬canonicalBad z.2) id]) := by
  let : MeasurableSpace (Option RawOut × CS) := ⊤
  have native := (partialGame_eq_native_good (T_H := T_H) (T_P := T_P) impl V P).symm.trans
    (partial_guardedGame_good (T_H := T_H) (T_P := T_P) impl V P).symm
  have joint := ((evalDistEq_iff_evalDist_eq.mpr
    (partialReadout_twoPhase (T_H := T_H) (T_P := T_P) hnd impl P
      (fun a => runForwardVerifierWide δ V a.1 a.2))).map partialRead).evalDist_eq
  exact (native.trans joint.symm).trans
    (sourceMaskedGame_eq_retain (T_H := T_H) (T_P := T_P) impl V P)

variable [∀ i, VCVCompatible (pSpec.Challenge i)]
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
local notation "FSOut" => BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
  (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)
local notation "Flag" => DSTraceFlag StmtIn U
local notation "Flagged" => Option FSOut × Flag × Flag

/-- The canonical final read: the trace map applied to the native log, the trace flag (with
abort as `none`), and the empty second flag. -/
def canonicalRead (r : Option RawOut × CS) : ProbComp Flagged := do
  let out ← match r.1 with
    | none => pure none
    | some z => do
      let tr ← runHybridTraceMap (instSampleable := (SampleableType.ofFintype _))
        (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (Salt := Salt)
        (hyb1TraceTranslation (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U) (δ := δ)) z.2.2.2
      pure (some (z.1, z.2.1, (SaltCodec.encode (Salt := Salt) z.2.2.1.1, z.2.2.1.2), tr.getD []))
  pure (out, r.2.live.map (fun memo => memo.1.trace), some [])

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- The output of the canonical read is bad exactly when the observer is bad. -/
lemma canonicalRead_bad (r : Option RawOut × CS) {z : Flagged}
    (hz : z ∈ support (canonicalRead (Salt := Salt) r)) :
    ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) z ↔ canonicalBad r.2 := by
  have flags (out : Option FSOut) :
      ghostOutputBad (Salt := Salt) (StmtOut := StmtOut)
        (out, r.2.live.map (fun memo => memo.1.trace), (some [] : Flag)) ↔ canonicalBad r.2 := by
    rw [ghostOutputBad_mk_nil]
    unfold canonicalBad
    cases r.2.live <;> rfl
  cases hr : r.1 with
  | none =>
    simp only [canonicalRead, hr, pure_bind, mem_support_pure_iff] at hz
    exact hz ▸ flags none
  | some raw =>
    simp only [canonicalRead, hr, pure_bind, mem_support_bind_iff] at hz
    obtain ⟨tr, _, hz⟩ := hz
    have eq := (mem_support_pure_iff _ _).mp hz
    subst eq
    exact flags _

def canonicalGameFlagged (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    ProbComp Flagged := nativeGame (T_H := T_H) (T_P := T_P) impl V P >>= canonicalRead

def plainCompletedFlagged (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    ProbComp Flagged := plainCompletedGame (T_H := T_H) (T_P := T_P) impl V P >>= canonicalRead

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
lemma evalDist_retain_canonicalGameFlagged_eq_retain_plainCompletedFlagged
    (hnd : NondegenerateRounds pSpec)
    (impl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    (letI : MeasurableSpace Flagged := ⊤;
      𝒟[retain (canonicalGameFlagged (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P)
        (fun z => ¬ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) z) id] =
      𝒟[retain (plainCompletedFlagged (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P)
        (fun z => ¬ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) z) id]) := by
  let : MeasurableSpace Flagged := ⊤
  let : MeasurableSpace (Option RawOut × CS) := ⊤
  have eq := ((evalDistEq_iff_evalDist_eq.mpr
    (native_plain_good_law (T_H := T_H) (T_P := T_P) hnd impl V P)).bind_left
    (fun r => OptionT.lift (canonicalRead (Salt := Salt) r))).evalDist_eq
  have law (p : ProbComp (Option RawOut × CS)) := retain_bind_observe p
    (canonicalRead (Salt := Salt)) (fun r => ¬canonicalBad r.2)
    (fun z => ¬ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) z)
    (fun r _ supported => not_congr (canonicalRead_bad r supported))
  exact (law _).symm.trans (eq.trans (law _))

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
lemma plainCompletedFlagged_eq_plainLeft (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    plainCompletedFlagged (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P = (do
      let pr ← (simulateQ (ghostImpl impl) P).run (ghostInit : GS)
      let vr ← (simulateQ (ghostImpl impl) (runForwardVerifierWide δ V pr.1.1 pr.1.2)).run
        (ghostFlip pr.2)
      ghostSharedRead (Salt := Salt) pr.1.1 pr.1.2 vr) := by
  simp only [plainCompletedFlagged,plainCompletedGame,Partial.twoPhase,StateT.run_mk,
    bind_assoc,pure_bind]
  apply bind_congr
  intro pr
  apply bind_congr
  intro vr
  simp only [completionReadout,ghostSharedRead,ghostFinalOutput,ghostCompleteLog,
    bind_assoc,pure_bind]
  apply bind_congr
  intro pool
  cases live : vr.2.ds <;>
    simp [canonicalRead,partialRead,readout,materializedDS,live,
      map_eq_bind_pure_comp]

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
lemma evalDist_retain_plainCompletedFlagged_eq_retain_ghostLeftSharedFlagged
    (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    (letI : MeasurableSpace Flagged := ⊤;
      𝒟[retain (plainCompletedFlagged (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P)
        (fun z => ¬ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) z) id] =
      𝒟[retain (ghostLeftSharedFlagged (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P)
        (fun z => ¬ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) z) id]) := by
  let : MeasurableSpace Flagged := ⊤
  rw [plainCompletedFlagged_eq_plainLeft,ghostLeftSharedFlagged]
  refine evalDist_eq_of_run_eq _ _ (evalDistEq_iff_evalDist_eq.mpr ?_)
  let : MeasurableSpace (Option Flagged) := ⊤
  simp only [retain,OptionT.run_mk,map_bind]
  apply evalDist_bind_congr_of_support
  intro pr _
  cases live : pr.2.ds with
  | some ds => simp only [map_bind]
  | none =>
    simp only [map_pure]
    have initial_bad : ghostBad (ghostFlip pr.2) := ghostBad_of_ds_eq_none _ live
    calc
      _ = 𝒟[(simulateQ (ghostImpl impl)
          (runForwardVerifierWide δ V pr.1.1 pr.1.2)).run (ghostFlip pr.2) >>=
          fun _ => (pure none : ProbComp (Option Flagged))] := by
        apply evalDist_bind_congr_of_support
        intro vr hvr
        have bad : ghostBad vr.2 := ghostBad_run_mono impl
          (runForwardVerifierWide δ V pr.1.1 pr.1.2) (ghostFlip pr.2) initial_bad vr hvr
        rw [map_eq_bind_pure_comp]
        calc
          _ = 𝒟[ghostSharedRead (Salt := Salt) pr.1.1 pr.1.2 vr >>=
              fun _ => (pure none : ProbComp (Option Flagged))] := by
            apply evalDist_bind_congr_of_support
            intro z hz
            simp [ghostSharedRead_bad pr.1.1 pr.1.2 vr bad z hz]
          _ = _ := OracleComp.evalDist_bind_const _ _
      _ = 𝒟[(pure (none : Option Flagged) : ProbComp _)] :=
        OracleComp.evalDist_bind_const _ _
      _ = _ := by simp [ghostOutputBad_mk_nil,flagBad]

omit [∀ i, VCVCompatible (pSpec.Challenge i)] in
/-- **Domination**: the canonical game is within its bad-event probability of the real
experiment. -/
lemma discreteTVDist_map_fst_canonicalGameFlagged_realRight_le (hnd : NondegenerateRounds pSpec)
    (impl : QueryImpl oSpec ProbComp) (V : Verifier oSpec StmtIn StmtOut pSpec)
    (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    discreteTVDist
      (Prod.fst <$> canonicalGameFlagged (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P)
      (realRight (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P) ≤
      (Pr{let z ← canonicalGameFlagged (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P}[
        ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) z]).toReal := by
  let : MeasurableSpace (Option FSOut) := ⊤
  apply discreteTVDist_le_eager_bad
    (canonicalGameFlagged (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P)
    (ghostLeftSharedFlagged (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P)
    (realRight (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P)
    (ghostOutputBad (Salt := Salt) (StmtOut := StmtOut))
    (ghostOutputBad (Salt := Salt) (StmtOut := StmtOut)) Prod.fst Prod.fst
  · refine evalDistEq_iff_evalDist_eq.mpr ?_
    have common := (evalDist_retain_canonicalGameFlagged_eq_retain_plainCompletedFlagged
      (Salt := Salt) (T_H := T_H) (T_P := T_P) hnd impl V P).trans
        (evalDist_retain_plainCompletedFlagged_eq_retain_ghostLeftSharedFlagged
          (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P)
    have mapped := ((evalDistEq_iff_evalDist_eq.mpr common).map Prod.fst).evalDist_eq
    simpa only [map_retain] using mapped
  · exact relTriple_ghostLeftSharedFlagged_realRight (Salt := Salt) impl V P hnd

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
lemma canonicalGameFlagged_bad (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    Pr{let z ← canonicalGameFlagged (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P}[
      ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) z] =
      Pr{let r ← observerGame (T_H := T_H) (T_P := T_P) impl V P}[canonicalBad r.2] := by
  rw [canonicalGameFlagged]
  have equal := prEvent_bind_congr_of_forall
    (nativeGame (T_H := T_H) (T_P := T_P) impl V P) (canonicalRead (Salt := Salt))
    (fun _ => (pure () : ProbComp Unit))
    (fun _ z => ghostOutputBad (Salt := Salt) (StmtOut := StmtOut) z)
    (fun r _ => canonicalBad r.2) (fun r => by
      rw [prEvent_congr_of_support _ _ _ (fun z hz => canonicalRead_bad r hz)]
      by_cases bad : canonicalBad r.2 <;> simp [bad])
  simpa only [observerGame, prEvent_norm] using equal

omit [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- The first marginal of the canonical game is `Hyb₁`. -/
lemma canonicalGameFlagged_hyb1 (impl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec) (P : MaliciousProver oSpec pSpec StmtIn U δ) :
    (letI : MeasurableSpace (Option FSOut) := ⊤;
      𝒟[Prod.fst <$> canonicalGameFlagged (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P] =
      𝒟[hyb1 (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P]) := by
  let : MeasurableSpace (Option FSOut) := ⊤
  let : MeasurableSpace (Option RawOut) := ⊤
  let read (r : Option RawOut) : ProbComp (Option FSOut) := match r with
    | none => pure none
    | some z => do
      let tr ← runHybridTraceMap (instSampleable := (SampleableType.ofFintype _))
        (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (Salt := Salt)
        (hyb1TraceTranslation (Salt := Salt) (oSpec := oSpec) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U) (δ := δ)) z.2.2.2
      pure (some (z.1, z.2.1, (SaltCodec.encode (Salt := Salt) z.2.2.1.1, z.2.2.1.2), tr.getD []))
  have output (r : Option RawOut × CS) :
      Prod.fst <$> canonicalRead (Salt := Salt) r = read r.1 := by
    cases h : r.1 <;> simp [canonicalRead, read, h]
  have marginal : Prod.fst <$>
      canonicalGameFlagged (Salt := Salt) (T_H := T_H) (T_P := T_P) impl V P =
      (Prod.fst <$> nativeGame (T_H := T_H) (T_P := T_P) impl V P) >>= read := by
    simp only [canonicalGameFlagged, map_bind, bind_map_left]
    exact bind_congr output
  rw [marginal, nativeGame_project,
    DuplexSpongeFS.KeyLemma.evalDist_hyb1_eq_cacheImpl (U := U) impl V P]
  unfold hybridGameDist
  simp only [pure_bind]
  congr 1
  apply bind_congr
  intro raw
  cases raw with
  | none => rfl
  | some raw =>
    dsimp only [read]
    apply bind_congr
    intro trace
    cases trace <;> rfl

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.CanonicalObserver.Native
