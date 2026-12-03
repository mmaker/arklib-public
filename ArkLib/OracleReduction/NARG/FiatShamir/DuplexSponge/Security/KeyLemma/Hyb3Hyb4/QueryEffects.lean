/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyCachePop

/-!
# Source effects of the actual rate-only query dispatcher

One source-run decomposition covers hash and inverse lookups, ordinary forward queries,
lazy tail consumption, and recognized source calls. The callback, padding, and first capacity
are witnesses from the same execution. The native instantiation keeps the original logged
outcome and memo; the raw observer instantiation uses an empty ghost state. No distribution,
freshness, empty-cache, or good-trace premise enters the decomposition.
-/

@[expose] public section
open OracleComp OracleSpec
namespace DuplexSpongeFS.KeyLemma

section SourceRun
variable {ι κ σ : Type} {spec : OracleSpec.{0, 0} ι} {target : OracleSpec.{0, 0} κ}

/-- Source execution with an exact state relation at each dependent query. -/
def QuerySourceRun (step : (q : spec.Domain) → σ → spec.Range q → σ → Prop)
    {α : Type} (P : OracleComp spec α) : σ → α → σ → Prop :=
  OracleComp.recOn P
    (fun x before answer after => x = answer ∧ before = after)
    (fun q _ ih before answer after =>
      ∃ response mid, step q before response mid ∧ ih response mid answer after)

theorem QuerySourceRun.bind_iff
    (step : (q : spec.Domain) → σ → spec.Range q → σ → Prop)
    {α β : Type} (P : OracleComp spec α) (cont : α → OracleComp spec β)
    (before after : σ) (answer : β) :
    QuerySourceRun step (P >>= cont) before answer after ↔
      ∃ x mid, QuerySourceRun step P before x mid ∧
        QuerySourceRun step (cont x) mid answer after := by
  induction P using OracleComp.inductionOn generalizing before with
  | pure x =>
    simp only [pure_bind, QuerySourceRun]
    constructor
    · intro h; exact ⟨x, before, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact h
  | query_bind q next ih =>
    rw [bind_assoc]
    change (∃ response mid, step q before response mid ∧
      QuerySourceRun step (next response >>= cont) mid answer after) ↔ _
    constructor
    · rintro ⟨response, mid, hs, hx⟩
      obtain ⟨x, last, hx, hc⟩ := (ih response mid).mp hx
      exact ⟨x, last, ⟨response, mid, hs, hx⟩, hc⟩
    · rintro ⟨x, last, ⟨response, mid, hs, hx⟩, hc⟩
      exact ⟨response, mid, hs, (ih response mid).mpr ⟨x, last, hx, hc⟩⟩

theorem QuerySourceRun.bind_return_iff
    (step : (q : spec.Domain) → σ → spec.Range q → σ → Prop)
    {α β : Type} (P : OracleComp spec α) (f : α → β)
    (before after : σ) (answer : β) :
    QuerySourceRun step (P >>= fun x => pure (f x)) before answer after ↔
      ∃ x, QuerySourceRun step P before x after ∧ f x = answer := by
  rw [QuerySourceRun.bind_iff]
  constructor
  · rintro ⟨x, mid, hp, he, hs⟩
    subst mid
    exact ⟨x, hp, he⟩
  · rintro ⟨x, hp, he⟩
    exact ⟨x, after, hp, he, rfl⟩

theorem QuerySourceRun.of_memo_support
    (impl : QueryImpl spec (StateT σ (OptionT (OracleComp target))))
    {α : Type} (P : OracleComp spec α) (before : σ) (answer : α) (after : σ)
    (hr : some (answer, after) ∈ support (((simulateQ impl P).run before).run)) :
    QuerySourceRun (fun q s a s' => some (a, s') ∈ support (((impl q).run s).run))
      P before answer after := by
  induction P using OracleComp.inductionOn generalizing before with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, OptionT.run_pure,
      mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hr
    exact ⟨hr.1.symm, hr.2.symm⟩
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, OptionT.run_bind] at hr
    obtain ⟨r, hs, hr⟩ := (mem_support_bind_iff ..).mp hr
    cases r with
    | none => simp at hr
    | some pair =>
      exact ⟨pair.1, pair.2, hs, ih pair.1 pair.2 hr⟩
theorem QuerySourceRun.to_memo_support
    (impl : QueryImpl spec (StateT σ (OptionT (OracleComp target))))
    {α : Type} (P : OracleComp spec α) (before : σ) (answer : α) (after : σ)
    (run : QuerySourceRun
      (fun q s a s' => some (a, s') ∈ support (((impl q).run s).run)) P before answer after) :
    some (answer, after) ∈ support (((simulateQ impl P).run before).run) := by
  induction P using OracleComp.inductionOn generalizing before with
  | pure x =>
    obtain ⟨rfl, rfl⟩ := run
    simp only [simulateQ_pure, StateT.run_pure, OptionT.run_pure, mem_support_pure_iff]
  | query_bind q next ih =>
    obtain ⟨response, mid, hs, hr⟩ := run
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, OptionT.run_bind]
    exact (mem_support_bind_iff ..).mpr ⟨some (response, mid), hs, ih response mid hr⟩

theorem QuerySourceRun.lifted_support
    (impl : QueryImpl spec (StateT σ (OptionT (OracleComp target))))
    {α : Type} (P : OracleComp spec α) (sample : OracleComp target α)
    (lifted : simulateQ impl P = StateT.lift (OptionT.lift sample))
    {before after : σ} {answer : α}
    (run : QuerySourceRun
      (fun q s a s' => some (a, s') ∈ support (((impl q).run s).run)) P before answer after) :
    after = before ∧ answer ∈ support sample := by
  have hs := QuerySourceRun.to_memo_support impl P before answer after run
  rw [lifted] at hs
  rw [StateT.run_lift, rateOnlyAbortComp_run_lift_bind_pure] at hs
  obtain ⟨a, ha, he⟩ := (mem_support_bind_iff ..).mp hs
  rw [mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at he
  exact ⟨he.2, he.1.symm ▸ ha⟩

theorem QuerySourceRun.of_support {α : Type} (P : OracleComp spec α) (answer : α)
    (hr : answer ∈ support P) :
    QuerySourceRun (fun _ (_ : Unit) _ _ => True) P () answer () := by
  induction P using OracleComp.inductionOn with
  | pure x => exact ⟨(mem_support_pure_iff ..).mp hr |>.symm, rfl⟩
  | query_bind q next ih =>
    obtain ⟨response, _, hr⟩ := (mem_support_bind_iff ..).mp hr
    exact ⟨response, (), trivial, ih response hr⟩

end SourceRun

section QueryEffect
open ProtocolSpec DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack
variable {StmtIn U S : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, VCVCompatible (pSpec.Message i)]
local notation "QS" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Raw" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "DS" => duplexSpongeOracle StmtIn U

/-- State effects certified by a successful query, with its correlated source subruns.
Constructors expose the evidence needed by invariant and coverage proofs. -/
inductive D2SQueryEffect
    (step : (q : (Raw).Domain) → S → (Raw).Range q → S → Prop) (qs : QS) (initial : S) :
    (dq : (DS).Domain) → (DS).Range dq → QS → S → Prop
  | hashHit (stmt : StmtIn) (cap : Vector U (SpongeSize.C U))
      (lookup : TraceTableOps.inlu qs.trΔ.h stmt = some cap) :
      D2SQueryEffect step qs initial (dsHashQuery stmt) cap (qsAfterHashHit qs stmt cap) initial
  | hashMiss (stmt : StmtIn) (cap : Vector U (SpongeSize.C U)) (last : S)
      (lookup : TraceTableOps.inlu qs.trΔ.h stmt = none)
      (draw : QuerySourceRun step (d2sSampleCapacity (U := U)) initial cap last) :
      D2SQueryEffect step qs initial (dsHashQuery stmt) cap (qsAfterHashMiss qs stmt cap) last
  | cache (state : CanonicalSpongeState U) (tail : RateOnlyTail (U := U))
      (rest : List (RateOnlyCacheEntry (U := U))) (cap : Vector U (SpongeSize.C U)) (last : S)
      (pop : popRateOnlyTailByInput qs.rateCacheP state = some (tail, rest))
      (draw : QuerySourceRun step (d2sSampleCapacity (U := U)) initial cap last) :
      D2SQueryEffect step qs initial (dsPermQuery state)
        (materializePoppedRateOnlyTail state tail rest cap).1
        (qsAfterPermRateOnlyCache qs state tail rest cap) last
  | forwardHit (state answer : CanonicalSpongeState U) (last : S)
      (lookup : TraceTableOps.inlu qs.trΔ.p state = some answer)
      (callback : initial = last ∨ ∃ out : BacktrackOutput (δ := δ)
          (StmtIn := StmtIn) (pSpec := pSpec) (U := U),
        ∃ rho, QuerySourceRun step
          (d2sQueryG out.roundIdx out.stmt out.salt out.encodedProverMessages) initial rho last) :
      D2SQueryEffect step qs initial (dsPermQuery state) answer
        (qsAfterPermForwardHit qs state answer) last
  | forwardFresh (state answer : CanonicalSpongeState U) (last : S)
      (lookup : TraceTableOps.inlu qs.trΔ.p state = none)
      (pop : popRateOnlyTailByInput qs.rateCacheP state = none)
      (noSource : backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv state
        (qs.trace.length + 1) = .noResult ∨ ∃ out,
          backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv state
            (qs.trace.length + 1) = .some out ∧
          d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = false)
      (draw : QuerySourceRun step (d2sSampleState (U := U)) initial answer last) :
      D2SQueryEffect step qs initial (dsPermQuery state) answer
        (qsAfterPermForwardFresh qs state answer) last
  | source (state : CanonicalSpongeState U)
      (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      (rho : Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx))
      (mid padded last : S)
      (blocks : Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) out.roundIdx))
      (head : Vector U (SpongeSize.R U)) (rates : List (Vector U (SpongeSize.R U)))
      (cap : Vector U (SpongeSize.C U))
      (scan : backTrackFwd qs.trace qs.trΔ qs.h_inv state (qs.trace.length + 1) = .some out)
      (pop : popRateOnlyTailByInput qs.rateCacheP state = none)
      (image : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
      (lookup : TraceTableOps.inlu qs.trΔ.p state = none)
      (callback : QuerySourceRun step
        (d2sQueryG out.roundIdx out.stmt out.salt out.encodedProverMessages) initial rho mid)
      (padding : QuerySourceRun step (d2sRateBlocksFromVerifierMessage rho) mid blocks padded)
      (draw : QuerySourceRun step (d2sSampleCapacity (U := U)) padded cap last)
      (split : blocks.toList = head :: rates) :
      D2SQueryEffect step qs initial (dsPermQuery state) (d2sSynthesisState head cap)
        (match RateOnlyTail.ofBlocks? (U := U) rates with
        | none => qsAfterPermForwardFresh qs state (d2sSynthesisState head cap)
        | some tail => qsAfterPermRateOnlyTailCreate qs state (d2sSynthesisState head cap) tail)
        last
  | inverseHit (state answer : CanonicalSpongeState U)
      (lookup : TraceTableOps.outlu qs.trΔ.p state = some answer) :
      D2SQueryEffect step qs initial (dsPermInvQuery state) answer
        (qsAfterPermInverseHit qs state answer) initial
  | inverseFresh (state answer : CanonicalSpongeState U) (last : S)
      (lookup : TraceTableOps.outlu qs.trΔ.p state = none)
      (draw : QuerySourceRun step (d2sSampleState (U := U)) initial answer last) :
      D2SQueryEffect step qs initial (dsPermInvQuery state) answer
        (qsAfterPermInverseFresh qs state answer) last

/-- Classify the original dispatcher once, before choosing an oracle interpretation. -/
theorem D2SQueryEffect.of_source_run
    (step : (q : (Raw).Domain) → S → (Raw).Range q → S → Prop)
    (dq : (DS).Domain) (qs : QS) (initial last : S)
    (answer : (DS).Range dq) (next : QS)
    (run : QuerySourceRun step (((d2sQueryStep dq).run qs).run)
      initial (some (answer, next)) last) :
    D2SQueryEffect step qs initial dq answer next last := by
  rcases dq with stmt | state | state
  · cases hl : TraceTableOps.inlu qs.trΔ.h stmt with
    | some cap =>
      rw [d2sQueryStep_hash_hit_rateOnly stmt cap qs hl] at run
      change (some (cap, qsAfterHashHit qs stmt cap) = some (answer, next) ∧ initial = last) at run
      cases Option.some.inj run.1
      rw [← run.2]
      exact .hashHit stmt answer hl
    | none =>
      rw [d2sQueryStep_hash_miss_rateOnly stmt qs hl,
        rateOnlyAbortComp_run_lift_bind_pure] at run
      obtain ⟨cap, draw, he⟩ := (QuerySourceRun.bind_return_iff ..).mp run
      cases Option.some.inj he
      exact .hashMiss stmt answer last hl draw
  · cases hp : popRateOnlyTailByInput qs.rateCacheP state with
    | some pair =>
      obtain ⟨tail, rest⟩ := pair
      rw [d2sQueryStep_rateOnlyCache state tail rest qs hp] at run
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
        OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, Option.elimM,
        bind_assoc, pure_bind, Option.elim_some] at run
      obtain ⟨cap, draw, he⟩ := (QuerySourceRun.bind_return_iff ..).mp run
      cases Option.some.inj he
      exact .cache state tail rest cap last hp draw
    | none =>
      have fresh (hl : TraceTableOps.inlu qs.trΔ.p state = none)
          (noSource : backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv state
            (qs.trace.length + 1) = .noResult ∨ ∃ out,
              backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv state
                (qs.trace.length + 1) = .some out ∧
              d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = false)
          (draw : QuerySourceRun step (d2sSampleState (U := U)) initial answer last) :
          D2SQueryEffect step qs initial (dsPermQuery state) answer
            (qsAfterPermForwardFresh qs state answer) last :=
        .forwardFresh state answer last hl hp noSource draw
      cases hb : backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv
        state (qs.trace.length + 1) with
      | err =>
        rw [d2sQueryStep_perm_err_rateOnly state qs hb hp] at run
        cases run.1
      | noResult =>
        cases hl : TraceTableOps.inlu qs.trΔ.p state with
        | some result =>
          rw [d2sQueryStep_perm_noResult_hit_rateOnly state result qs hb hp hl] at run
          change (some (result, qsAfterPermForwardHit qs state result) =
            some (answer, next) ∧ initial = last) at run
          cases Option.some.inj run.1
          exact .forwardHit state answer last hl (.inl run.2)
        | none =>
          rw [d2sQueryStep_perm_noResult_fresh_rateOnly state qs hb hp hl,
            rateOnlyAbortComp_run_lift_bind_pure] at run
          obtain ⟨result, draw, he⟩ := (QuerySourceRun.bind_return_iff ..).mp run
          cases Option.some.inj he
          exact fresh hl (.inl hb) draw
      | some out =>
        cases hi : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out with
        | false =>
          cases hl : TraceTableOps.inlu qs.trΔ.p state with
          | some result =>
            rw [d2sQueryStep_perm_some_notImage_hit_rateOnly state result out qs hb hp hi hl] at run
            change (some (result, qsAfterPermForwardHit qs state result) =
              some (answer, next) ∧ initial = last) at run
            cases Option.some.inj run.1
            exact .forwardHit state answer last hl (.inl run.2)
          | none =>
            rw [d2sQueryStep_perm_some_notImage_fresh_rateOnly state out qs hb hp hi hl,
              rateOnlyAbortComp_run_lift_bind_pure] at run
            obtain ⟨result, draw, he⟩ := (QuerySourceRun.bind_return_iff ..).mp run
            cases Option.some.inj he
            exact fresh hl (.inr ⟨out, hb, hi⟩) draw
        | true =>
          cases hl : TraceTableOps.inlu qs.trΔ.p state with
          | some result =>
            rw [d2sQueryStep_perm_some_codec_hit_rateOnly state result out qs hb hp hi hl,
              rateOnlyAbortComp_run_lift_bind_pure] at run
            obtain ⟨rho, callback, he⟩ := (QuerySourceRun.bind_return_iff ..).mp run
            cases Option.some.inj he
            exact .forwardHit state answer last hl (.inr ⟨out, rho, callback⟩)
          | none =>
            rw [d2sQueryStep_perm_some_miss_rateOnly_run state out qs hb hp hi hl] at run
            obtain ⟨rho, mid, callback, run⟩ := (QuerySourceRun.bind_iff ..).mp run
            obtain ⟨blocks, padded, padding, run⟩ := (QuerySourceRun.bind_iff ..).mp run
            cases hblocks : blocks.toList with
            | nil => rw [hblocks] at run; cases run.1
            | cons head rates =>
              rw [hblocks] at run
              obtain ⟨cap, draw, he⟩ := (QuerySourceRun.bind_return_iff ..).mp run
              cases Option.some.inj he
              have effect := D2SQueryEffect.source (step := step) (qs := qs) (initial := initial)
                state out rho mid padded last
                blocks head rates cap hb hp hi hl callback padding draw hblocks
              cases ht : RateOnlyTail.ofBlocks? (U := U) rates <;>
                simpa only [ht, qsAfterPermForwardFresh, qsAfterPermRateOnlyTailCreate] using effect
  · cases hl : TraceTableOps.outlu qs.trΔ.p state with
    | some result =>
      rw [d2sQueryStep_permInv_hit_rateOnly state result qs hl] at run
      change (some (result, qsAfterPermInverseHit qs state result) =
        some (answer, next) ∧ initial = last) at run
      cases Option.some.inj run.1
      rw [← run.2]
      exact .inverseHit state answer hl
    | none =>
      rw [d2sQueryStep_permInv_miss_rateOnly state qs hl,
        rateOnlyAbortComp_run_lift_bind_pure] at run
      obtain ⟨result, draw, he⟩ := (QuerySourceRun.bind_return_iff ..).mp run
      cases Option.some.inj he
      exact .inverseFresh state answer last hl draw

end QueryEffect

section NativeEffect
open ProtocolSpec DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack
variable {StmtIn U Salt : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ} [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
noncomputable local instance queryEffectsSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)
local notation "Raw" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
local notation "QS" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Memo" => D2SAlgoMemo StmtIn U δ Salt pSpec
local notation "CodecImpl" => d2sCodecBridgeImplMemo (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
  (δ := δ) (Salt := Salt)
local notation "AuxImpl" => d2fAuxImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec)
  (δ := δ) (Salt := Salt)

/-- A successful supported call of the original codec/auxiliary bridge. -/
abbrev D2SMemoQueryStep (q : (Raw).Domain) (memo : Memo) (a : (Raw).Range q)
    (after : Memo) : Prop :=
  some (a, after) ∈ support ((((CodecImpl + AuxImpl) q).run memo).run)

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
theorem d2sMemoBridge_sourceRun
    (dq : (duplexSpongeOracle StmtIn U).Domain) (qs : QS) (memo : Memo)
    (answer : (duplexSpongeOracle StmtIn U).Range dq) (next : QS) (after : Memo)
    (hz : some ((answer, next), after) ∈ support
      ((((d2sQueryImpl (gImpl := CodecImpl) (auxImpl := AuxImpl) dq).run qs).run memo).run)) :
    QuerySourceRun (D2SMemoQueryStep (Salt := Salt)) (((d2sQueryStep dq).run qs).run)
      memo (some (answer, next)) after := by
  have hz' := (OptionT.mem_support_iff _ _).mpr hz
  rw [d2sQueryImpl_bridge_run, StateT.run_bind] at hz'
  obtain ⟨⟨raw, m⟩, ho, hz'⟩ := (mem_support_bind_iff _ _ _).mp hz'
  cases raw with
  | none => simp [StateT.run_failure] at hz'
  | some pair =>
    simp only [StateT.run_pure, mem_support_pure_iff] at hz'
    cases hz'
    exact QuerySourceRun.of_memo_support (CodecImpl + AuxImpl) _ memo _ _
      ((OptionT.mem_support_iff _ _).mp ho)

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- The full native logged outcome supplies the same source effect and final memo. -/
theorem hyb3StackStep_queryEffect
    {ι : Type} {oSpec : OracleSpec ι} (ambient : QueryImpl oSpec ProbComp)
    (dq : (duplexSpongeOracle StmtIn U).Domain) (qs : QS) (memo : Memo)
    (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :
    ∀ z ∈ support (hyb3StackStep
      (hybVerifierMessageImpl (oSpec := oSpec) (U := U) ambient) CodecImpl
      (Sum.inr dq) qs memo kc),
      ∀ answer next after, z.1.1 = some ((answer, next), after) →
        D2SQueryEffect (D2SMemoQueryStep (Salt := Salt)) qs memo dq answer next after := by
  intro z hz answer next after he
  rw [rateOnlyHyb3StackStep_inr] at hz
  have hs := mem_support_of_mem_support_rateOnlyBridgeStack _ _ _ _ z hz
  rw [he] at hs
  exact D2SQueryEffect.of_source_run _ dq qs memo after answer next
    (d2sMemoBridge_sourceRun dq qs memo answer next after hs)

omit [VCVCompatible StmtIn] [VCVCompatible Salt] [SpongeSize U] in
/-- The actual callback preserves old memo lookups and records its returned response.
Memo hits still execute their public call in the native implementation. -/
theorem QuerySourceRun.codec_memo_effect
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    {memo after : Memo} {rho : Vector U (verifierMessageSize (pSpec := pSpec) out.roundIdx)}
    (run : QuerySourceRun (D2SMemoQueryStep (Salt := Salt))
      (d2sQueryG out.roundIdx out.stmt out.salt out.encodedProverMessages) memo rho after) :
    (after = memo ∨ ∃ entry, after = insertD2SAlgoMemo memo entry) ∧
      lookupD2SAlgoMemo after out.roundIdx out.stmt (SaltCodec.encode out.salt)
        out.encodedProverMessages = some rho := by
  change ∃ response mid, D2SMemoQueryStep
      (Sum.inl ⟨out.roundIdx, (out.stmt, out.salt, out.encodedProverMessages)⟩) memo response mid ∧
        (response = rho ∧ mid = after) at run
  obtain ⟨response, mid, hs, he, hm⟩ := run
  subst response
  subst mid
  change some (rho, after) ∈ support
    (((CodecImpl ⟨out.roundIdx,
      (out.stmt, out.salt, out.encodedProverMessages)⟩).run memo).run) at hs
  have hs := (OptionT.mem_support_iff _ _).mpr hs
  cases hl : lookupD2SAlgoMemo memo out.roundIdx out.stmt
      (SaltCodec.encode (Salt := Salt) out.salt) out.encodedProverMessages with
  | none =>
    rw [d2sCodecBridgeImplMemo_run_of_lookup_eq_none _ _ hl] at hs
    obtain ⟨r, _, hs⟩ := (mem_support_bind_iff _ _ _).mp hs
    have hResult := (mem_support_pure_iff _ _).mp hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hResult
    refine ⟨Or.inr ⟨_, rfl⟩, ?_⟩
    rw [insertD2SAlgoMemo]
    unfold lookupD2SAlgoMemo at hl ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hl]
    simp
  | some r =>
    rw [d2sCodecBridgeImplMemo_run_of_lookup_eq_some _ _ _ hl] at hs
    obtain ⟨_, _, hs⟩ := (mem_support_bind_iff _ _ _).mp hs
    have hResult := (mem_support_pure_iff _ _).mp hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hResult
    exact ⟨Or.inl rfl, hl⟩
omit [VCVCompatible StmtIn] [VCVCompatible Salt] [SpongeSize U] in
theorem QuerySourceRun.iid_memo_support (m : ℕ)
    {memo after : Memo} {answer : Vector U m}
    (run : QuerySourceRun (D2SMemoQueryStep (Salt := Salt))
      (d2sIidVector (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) m)
      memo answer after) :
    after = memo ∧ answer ∈ support (rateOnlyD2SVerifierMessageIidVector (U := U)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec) m) :=
  QuerySourceRun.lifted_support (CodecImpl + AuxImpl) _ _
    (simulateQ_rateOnlyBridgeAux_d2sIidVector m) run

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
theorem QuerySourceRun.rateBlocks_memo_support {i : pSpec.ChallengeIdx}
    (rho : Vector U (verifierMessageSize (pSpec := pSpec) i))
    {memo after : Memo} {blocks : Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) i)}
    (run : QuerySourceRun (D2SMemoQueryStep (Salt := Salt))
      (d2sRateBlocksFromVerifierMessage (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) rho)
      memo blocks after) :
    after = memo ∧ blocks ∈ support (rateOnlyD2SVerifierMessageRateBlocks (U := U)
      (verifierMessageSpec := fsVerifierMessageOracle (StmtIn × Salt) pSpec) rho) :=
  QuerySourceRun.lifted_support (CodecImpl + AuxImpl) _ _
    (simulateQ_rateOnlyBridgeAux_d2sRateBlocksFromVerifierMessage rho) run
end NativeEffect

end DuplexSpongeFS.KeyLemma
