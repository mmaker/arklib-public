/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.HonestChain

/-!
# Agreement in the `Hyb₃` / `Hyb₄` coupling [CO25, Claim 5.24]

The two logged verifier runs factor through the same ambient computation when their
transcripts agree. `VerifierStacks.hyb4VerifierRun_eq_ambient` supplies the single-salt
side; `HonestChain.hyb3VerifierRun_eq_walk_ambient` supplies the sponge walk and epilogue.

`GoodWalkOutcome` records the conditions making those factorizations and outputs agree.
The native relational rule couples their observations on good outcomes.
The verifier message carrier is sampled once and held fixed: ambient calls thread it unchanged,
verifier message calls read it, and auxiliary calls sample fresh randomness.
`hybVerifierMessageImpl_statePreserving` and `OracleComp.simulateQ_run_preservesInv` establish
this directly for every native stack. This is why the shared ambient computation uses the
same inherited carrier on both sides. This pointwise
argument does not assert that the walk is good: the later global-bad proof bounds the
probability of its complement under the actual inherited prover state.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

open scoped NNReal ENNReal

namespace DuplexSpongeFS.KeyLemma

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

/-! ## 1. The walk outcome type and the `good` predicate -/

section Good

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
  {M : Type} [Inhabited M] {σ : Type}

noncomputable local instance agreementSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

/-- The outcome type of the `Hyb_3` sponge walk `hyb3WalkComp` run through `hyb3Stack`: an
optional (final sponge, derived transcript) together with the `D2SQueryState` and the inner memo
— `none` on a `Hyb_3`-side abort — paired with the wide-spec query log and the verifier message
carrier.  This is the argument type of `HonestChain.hyb3Epilogue`. -/
abbrev Hyb3WalkOutcome {n : ℕ} {ι : Type} (pSpec : ProtocolSpec n) (oSpec : OracleSpec ι)
    (StmtIn U : Type) [SpongeUnit U] [SpongeSize U] [Codec pSpec U] (δ : ℕ) (T_H T_P : Type)
    [DecidableEq StmtIn] [DecidableEq U] [LawfulTraceNablaImpl T_H T_P StmtIn U]
    [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
    (Salt : Type) (M σ : Type) : Type :=
  (Option (((CanonicalDuplexSponge U × pSpec.Transcript (Fin.last n)) ×
        ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P) × M) ×
      QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
        (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) × σ

/-- A `Hyb_3` walk outcome is **good** when the honest analysis predicts it: the walk did not
abort, it left the verifier message carrier where it found it, it derived exactly the transcript the
`Hyb_4` verifier reads off that carrier, and — after the game's auxiliary-query filter — it
emitted exactly the log the `Hyb_4` derivation emits. -/
def GoodWalkOutcome
    (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (sp : StmtIn × FSSaltedNARGString pSpec Salt)
    (q : Hyb3WalkOutcome pSpec oSpec StmtIn U δ T_H T_P Salt M
      (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)) : Prop :=
  ∃ p qs' m', q.1.1 = some ((p, qs'), m') ∧ q.2 = kc ∧
    p.2 = (hyb4Derived (oSpec := oSpec) (U := U) kc sp).1 ∧
    filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) q.1.2
      = filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U)
          (hyb4Derived (oSpec := oSpec) (U := U) kc sp).2

/-- `GoodWalkOutcome` is classically decidable; the native failure observer tests its complement. -/
noncomputable instance instDecidablePredGoodWalkOutcome
    (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (sp : StmtIn × FSSaltedNARGString pSpec Salt) :
    DecidablePred (GoodWalkOutcome (oSpec := oSpec) (U := U) (δ := δ)
      (T_H := T_H) (T_P := T_P) (M := M) kc sp) :=
  fun _ => Classical.dec _

/-! ## 2. The two factorizations through the shared ambient computation

On a good walk outcome both verifier runs are pure post-maps of the *same* computation

  `ambientStack impl ((V.verify sp.1 (hyb4Derived kc sp).1).run) kc`,

which is what turns the coupling's agreement branch into a diagonal.  The `Hyb_4` side needs no
hypothesis at all (`hyb4VerifierRun_eq_ambient` is unconditional); goodness is what makes the
`Hyb_3` side land on this very term rather than on the walk's own transcript and carrier. -/

/-- The `Hyb_3` post-map: on an abort the ambient outcome is discarded, and otherwise the walk's
`D2SQueryState` and memo are re-attached to the ambient decision bit and the two logs are
concatenated. -/
def hyb3WalkPost
    (q : Hyb3WalkOutcome pSpec oSpec StmtIn U δ T_H T_P Salt M σ)
    (r : (Option StmtOut × QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
        (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) × σ) :
    (Option ((Option StmtOut ×
          ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P) × M) ×
        QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
          (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) × σ :=
  match q.1.1 with
  | none => ((none, q.1.2), q.2)
  | some ((_, qs'), m') => ((some ((r.1.1, qs'), m'), q.1.2 ++ r.1.2), r.2)

/-- The `Hyb_4` post-map: prefix the (deterministic) derivation log of the carrier-read
transcript to the ambient log.. Unlike
`hyb3WalkPost` it does not depend on the walk outcome at all. -/
noncomputable def hyb4AmbientPost
    (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (sp : StmtIn × FSSaltedNARGString pSpec Salt)
    (r : (Option StmtOut × QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
        (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) ×
      (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)) :
    (Option StmtOut × QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
        (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) ×
      (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :=
  ((r.1.1, (hyb4Derived (oSpec := oSpec) (U := U) kc sp).2 ++ r.1.2), r.2)

omit [SaltCodec U δ Salt] [Inhabited M] [VCVCompatible StmtIn]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- **The `Hyb_3` factorization**: at a good
walk outcome the epilogue is `hyb3WalkPost` applied to the shared ambient computation. -/
lemma hyb3Epilogue_of_good
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (x : StmtIn) (sp : StmtIn × FSSaltedNARGString pSpec Salt) (hx : sp.1 = x)
    (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (q : Hyb3WalkOutcome pSpec oSpec StmtIn U δ T_H T_P Salt M
      (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (hq : GoodWalkOutcome (oSpec := oSpec) kc sp q) :
    hyb3Epilogue (T_H := T_H) (T_P := T_P) (StmtOut := StmtOut) (M := M)
        (hybVerifierMessageImpl (oSpec := oSpec) (U := U) oSpecImpl) V x q
      = hyb3WalkPost q <$>
          ambientStack (hybVerifierMessageImpl (oSpec := oSpec) (U := U) oSpecImpl)
            ((V.verify sp.1 (hyb4Derived (oSpec := oSpec) (U := U) kc sp).1).run) kc := by
  subst hx
  obtain ⟨⟨o, lg⟩, s'⟩ := q
  obtain ⟨p, qs', m', h1, h2, h3, -⟩ := hq
  dsimp only at h1 h2
  subst h1
  subst h2
  rw [← h3]
  rfl

omit [DecidableEq StmtIn] [DecidableEq U] [VCVCompatible StmtIn]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [SpongeUnit U] [SpongeSize U]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] codec  [VCVCompatible Salt] in
/-- **The `Hyb_4` factorization**: the
`Hyb_4` run is `hyb4AmbientPost` applied to the *same* shared ambient computation.  No
hypothesis is needed — `VerifierStacks.hyb4VerifierRun_eq_ambient` is unconditional. -/
lemma hyb4VerifierRun_eq_ambientPost
    (oSpecImpl : QueryImpl oSpec ProbComp)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (sp : StmtIn × FSSaltedNARGString pSpec Salt)
    (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :
    hyb4VerifierRun (U := U) (hybVerifierMessageImpl (oSpec := oSpec) (U := U) oSpecImpl) V sp kc
      = hyb4AmbientPost (oSpec := oSpec) (U := U) kc sp <$>
          ambientStack (hybVerifierMessageImpl (oSpec := oSpec) (U := U) oSpecImpl)
            ((V.verify sp.1 (hyb4Derived (oSpec := oSpec) (U := U) kc sp).1).run) kc :=
  hyb4VerifierRun_eq_ambient oSpecImpl V sp kc

/-! ## 3. The inherited verifier message handler -/

/-- The wide-spec query handler both hybrids run the verifier phase under, at the salted
verifier message distribution: ambient queries go to `oSpecImpl`, verifier message queries are table
reads off
the carrier, and the auxiliary unit queries are fresh uniform samples. -/
noncomputable abbrev saltedHybImpl (oSpecImpl : QueryImpl oSpec ProbComp) :
    QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
        (fsVerifierMessageOracle (StmtIn × Salt) pSpec))
      (StateT (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
        ProbComp) :=
  hybVerifierMessageImpl (oSpec := oSpec) (U := U) oSpecImpl

/-! ## 4. Agreement of the two game outputs on the shared ambient execution

This is the pure bookkeeping half of the paper's "identical given `¬E_𝒱`" argument (the round
induction in the proof of [CO25, Claim 5.24]): after `hyb3RunPost` / `hyb4RunPost` the two runs'
game outputs coincide
on every good walk outcome, for *every* ambient outcome.  Only two things are needed: the
`good` log condition (the `Hyb_3` walk emitted the same filtered log as the `Hyb_4` derivation)
and the fact that `sp` is the salt-binarized repackaging of `(x, π)` — which is exactly what
`Bounds/GameReduction.d2sAlgoRepackage` produces at the real instantiation. -/

omit [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U] in
/-- The game's auxiliary-query filter distributes over log concatenation: it is a `filterMap`. -/
lemma filterD2SVerifierMessagePlusUnitQueryLog_append
    {κ : Type} {verifierMessageSpec : OracleSpec κ}
    (l₁ l₂ : QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)) :
    filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) (l₁ ++ l₂)
      = filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) l₁ ++
        filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) l₂ :=
  List.filterMap_append

omit [VCVCompatible U] [Inhabited M] [VCVCompatible StmtIn]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] [VCVCompatible Salt] in
/-- **The two runs' game outputs agree on the diagonal.**  At a good walk outcome the `Hyb_3`
and `Hyb_4` post-maps of the *same* ambient outcome `r` produce the same game output, so the
native observation agreement follows from goodness alone.

The hypothesis `hsp` records how the `Hyb_4` statement/NARG-string pair is obtained from the
`Hyb_3`
one; at the real instantiation `sp = d2sAlgoRepackage y`, `x = y.1.1.1` and `π = y.1.1.2`, and
it holds by `rfl`. -/
lemma runPost_eq_of_good
    (x : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (sp : StmtIn × FSSaltedNARGString pSpec Salt)
    (hsp : sp = (x, (SaltCodec.encode (Salt := Salt) π.1, π.2)))
    (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (log : QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec)))
    (q : Hyb3WalkOutcome pSpec oSpec StmtIn U δ T_H T_P Salt M
      (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (hq : GoodWalkOutcome (oSpec := oSpec) kc sp q)
    (r : (Option StmtOut × QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
        (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) ×
      (QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)) :
    hyb3RunPost (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt) (StmtOut := StmtOut)
        x π log (hyb3WalkPost q r).1
      = hyb4RunPost (U := U) sp log (hyb4AmbientPost (oSpec := oSpec) (U := U) kc sp r).1 := by
  subst hsp
  obtain ⟨⟨o, lg⟩, s'⟩ := q
  obtain ⟨⟨ro, rlog⟩, rs⟩ := r
  obtain ⟨p, qs', m', h1, -, -, h4⟩ := hq
  dsimp only at h1 h4
  subst h1
  have hlog : filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) (lg ++ rlog)
      = filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U)
          ((hyb4Derived (oSpec := oSpec) (U := U) kc
            (x, (SaltCodec.encode (Salt := Salt) π.1, π.2))).2 ++ rlog) := by
    rw [filterD2SVerifierMessagePlusUnitQueryLog_append,
      filterD2SVerifierMessagePlusUnitQueryLog_append, h4]
  have e3 : hyb3RunPost (T_H := T_H) (T_P := T_P) (δ := δ) (Salt := Salt)
        (StmtOut := StmtOut) x π log
        (hyb3WalkPost ((some ((p, qs'), m'), lg), s') ((ro, rlog), rs)).1
      = some (x, ro, (SaltCodec.encode (Salt := Salt) π.1, π.2),
          (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log).map
            (fun e => (SourceTag.prover, e)) ++
          (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) (lg ++ rlog)).map
            (fun e => (SourceTag.verifier, e))) := rfl
  have e4 : hyb4RunPost (U := U) (x, (SaltCodec.encode (Salt := Salt) π.1, π.2)) log
        (hyb4AmbientPost (oSpec := oSpec) (U := U) kc
          (x, (SaltCodec.encode (Salt := Salt) π.1, π.2)) ((ro, rlog), rs)).1
      = some (x, ro, (SaltCodec.encode (Salt := Salt) π.1, π.2),
          (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) log).map
            (fun e => (SourceTag.prover, e)) ++
          (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U)
            ((hyb4Derived (oSpec := oSpec) (U := U) kc
              (x, (SaltCodec.encode (Salt := Salt) π.1, π.2))).2 ++ rlog)).map
            (fun e => (SourceTag.verifier, e))) := rfl
  rw [e3, e4, hlog]

end Good

end DuplexSpongeFS.KeyLemma
