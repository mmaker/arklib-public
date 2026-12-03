/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.MessageRawBound

/-!
# Recorded verifier layouts under arbitrary raw handlers

Layout descriptions depend on the executed sponge operations, not on the verifier message law.
Their interpretation records every realized forward edge in the inherited shared trace.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ}
  [VCVCompatible StmtIn] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {ι S α : Type} {oSpec : OracleSpec ι}

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "RawSpec" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- Raw execution preserves the exact table/trace correspondence under any handler. -/
theorem statefulRawRun_mirrors
    (ambient : QueryImpl oSpec ProbComp) (impl : QueryImpl RawSpec (StateT S ProbComp))
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (s : S) (hm : qs.trΔ.MirrorsQueryLog qs.trace) :
    ∀ z ∈ support (statefulRawRun ambient impl P qs s),
      z.2.1.trΔ.MirrorsQueryLog z.2.1.trace := by
  apply statefulRawRun_invariant ambient impl (fun next => next.trΔ.MirrorsQueryLog next.trace)
      ?_ P qs s hm
  intro q state hs midS answer next nextS hr
  have hraw : some (answer, next) ∈ support (((d2sQueryStep q).run state).run) := by
    exact mem_support_of_mem_support_simulateQ_run impl _ midS hr
  exact d2sQueryStep_mirrors q state hs _ hraw answer next rfl

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- A successful raw run realizes its source computation with the actual dependent answers
and chronological sponge occurrences. The full private state stays in the native outcome. -/
theorem statefulRawRun_sourceExecution
    (ambient : QueryImpl oSpec ProbComp) (impl : QueryImpl RawSpec (StateT S ProbComp))
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) (qs : QState) (s : S) :
    ∀ z ∈ support (statefulRawRun ambient impl P qs s), ∀ answer, z.1 = some answer →
      SpongeExecution P qs.trace answer z.2.1.trace := by
  induction P using OracleComp.inductionOn generalizing qs s with
  | pure a =>
    intro z hz answer he
    change z ∈ support (pure (some a, qs, s) : ProbComp _) at hz
    rw [mem_support_pure_iff] at hz
    subst z
    exact ⟨Option.some.inj he, rfl⟩
  | query_bind t cont ih =>
    intro z hz answer he
    cases t with
    | inl q =>
      change z ∈ support (ambient q >>= fun a => statefulRawRun ambient impl (cont a) qs s) at hz
      obtain ⟨a, _, ha⟩ := (mem_support_bind_iff _ _ _).mp hz
      exact ⟨a, ih a qs s z ha answer he⟩
    | inr q =>
      change z ∈ support ((simulateQ impl (((d2sQueryStep q).run qs).run)).run s >>= _) at hz
      obtain ⟨⟨result, s'⟩, hr, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      cases result with
      | none =>
        rw [mem_support_pure_iff] at hz
        subst z
        cases he
      | some pair =>
        have hraw : some pair ∈ support (((d2sQueryStep q).run qs).run) := by
          exact mem_support_of_mem_support_simulateQ_run impl _ s hr
        have ht := d2sQueryStep_trace_append q qs _ hraw pair.1 pair.2 rfl
        refine ⟨pair.1, ?_⟩
        change SpongeExecution (cont pair.1) (qs.trace ++ [⟨q, pair.1⟩]) answer z.2.1.trace
        rw [← ht]
        exact ih pair.1 pair.2 s' z hz answer he

omit [VCVCompatible StmtIn] in
/-- Successful prover-message rounds preserve the full recorded round layout under either
Claim 5.22 law. This does not assume a good terminal trace or a fresh initial cache. -/
theorem inheritedProverMessage_raw_layout
    (fiber : Bool) (ambient : QueryImpl oSpec ProbComp)
    (hnd : NondegenerateRounds pSpec) (j : pSpec.MessageIdx)
    (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) (sponge : CanonicalDuplexSponge U)
    (qs : QState) (cache : OracleSpec.QueryCache (gSpec (U := U) StmtIn pSpec δ))
    (h : InheritedRoundLayout cap stmt π j.1.castSucc sponge qs) :
    ∀ z ∈ support (statefulRawRun ambient (verifierMessageCacheRawImpl fiber ambient)
      (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.absorb sponge
        ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize (π.2 j)).toList))
      qs cache), ∀ answer, z.1 = some answer →
        Nonempty (InheritedRoundLayout cap stmt π j.1.succ answer z.2.1) := by
  intro z hz answer he
  exact h.proverMessage_of_execution hnd
    (statefulRawRun_sourceExecution ambient (verifierMessageCacheRawImpl fiber ambient)
      _ qs cache z hz answer he)
    (statefulRawRun_mirrors ambient (verifierMessageCacheRawImpl fiber ambient)
      _ qs cache h.mirror z hz)

omit [VCVCompatible StmtIn] in
/-- Successful verifier message rounds preserve the complete recorded layout under either
Claim 5.22 law, including inherited tables and cached answers. -/
theorem inheritedVerifierMessage_raw_layout
    (fiber : Bool) (ambient : QueryImpl oSpec ProbComp)
    (hnd : NondegenerateRounds pSpec) (j : pSpec.ChallengeIdx)
    (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) (sponge : CanonicalDuplexSponge U)
    (qs : QState) (cache : OracleSpec.QueryCache (gSpec (U := U) StmtIn pSpec δ))
    (h : InheritedRoundLayout cap stmt π j.1.castSucc sponge qs) :
    ∀ z ∈ support (statefulRawRun ambient (verifierMessageCacheRawImpl fiber ambient)
      (permWide (oSpec := oSpec) (StmtIn := StmtIn)
        (DuplexSponge.squeeze sponge (verifierMessageSize (pSpec := pSpec) j))) qs cache),
      ∀ answer, z.1 = some answer →
        Nonempty (InheritedRoundLayout cap stmt π j.1.succ answer.2 z.2.1) := by
  intro z hz answer he
  exact h.verifierMessage_of_execution hnd
    (statefulRawRun_sourceExecution ambient (verifierMessageCacheRawImpl fiber ambient)
      _ qs cache z hz answer he)
    (statefulRawRun_mirrors ambient (verifierMessageCacheRawImpl fiber ambient)
      _ qs cache h.mirror z hz)

omit [VCVCompatible StmtIn] in
/-- Salt absorption initializes the recorded round layout under either Claim 5.22
law. The input state may contain the prover's full history and cache. -/
theorem inheritedSalt_raw_layout
    (fiber : Bool) (ambient : QueryImpl oSpec ProbComp)
    (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (qs : QState) (cache : OracleSpec.QueryCache (gSpec (U := U) StmtIn pSpec δ))
    (hm : qs.trΔ.MirrorsQueryLog qs.trace)
    (hhash : (⟨dsHashQuery stmt, cap⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ qs.trace) :
    ∀ z ∈ support (statefulRawRun ambient (verifierMessageCacheRawImpl fiber ambient)
      (permWide (oSpec := oSpec) (StmtIn := StmtIn)
        (DuplexSponge.absorb (rateOnlyStartSponge (U := U) cap) π.1.toList)) qs cache),
      ∀ answer, z.1 = some answer →
        Nonempty (InheritedRoundLayout cap stmt π 0 answer z.2.1) := by
  intro z hz answer he
  exact InheritedRoundLayout.initial_of_execution hhash
    (statefulRawRun_sourceExecution ambient (verifierMessageCacheRawImpl fiber ambient)
      _ qs cache z hz answer he)
    (statefulRawRun_mirrors ambient (verifierMessageCacheRawImpl fiber ambient)
      _ qs cache hm z hz)

end DuplexSpongeFS.KeyLemma
