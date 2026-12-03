/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.NativeEffects
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Layout
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.HonestChain
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.CacheInvariant
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.ChainAgreement

/-!
# Verifier hash initialization from inherited state

The actual hash step always succeeds, preserves the memo/carrier and unrelated cache, and
records its returned capacity. No empty inherited hash table or cache is assumed.
-/

@[expose] public section

/-! # Exact state after the fresh hash query

The canonical hash-miss successor appends the returned capacity, updates its hash table
and leaves the lazy rate-tail cache unchanged. No eager-cache state occurs here.
-/

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local notation "QState" => ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P

/-- The executable D2S state after the verifier walk's initial fresh hash query. -/
def rateOnlyQsAfterHash (qs : QState) (stmt : StmtIn) (capacity : Vector U (SpongeSize.C U)) :
    QState :=
  { qs with
    trace := qs.trace ++ [⟨dsHashQuery stmt, capacity⟩]
    trΔ := { qs.trΔ with h := TraceTableOps.insert qs.trΔ.h stmt capacity }
    h_inv := TraceNabla.IsSubsetOfQueryLog_append_hash qs.h_inv stmt capacity }

omit [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
@[simp] lemma rateOnlyQsAfterHash_rateCacheP (qs : QState)
    (stmt : StmtIn) (capacity : Vector U (SpongeSize.C U)) :
    (rateOnlyQsAfterHash (T_H := T_H) (T_P := T_P) qs stmt capacity).rateCacheP =
      qs.rateCacheP := rfl

omit [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
@[simp] lemma rateOnlyQsAfterHash_trDelta (qs : QState)
    (stmt : StmtIn) (capacity : Vector U (SpongeSize.C U)) :
    (rateOnlyQsAfterHash (T_H := T_H) (T_P := T_P) qs stmt capacity).trΔ =
      { qs.trΔ with h := TraceTableOps.insert qs.trΔ.h stmt capacity } := rfl



end DuplexSpongeFS.KeyLemma


open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn U Salt : Type} {δ : ℕ}
  [VCVCompatible StmtIn] [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [∀ i, VCVCompatible (pSpec.Challenge i)]
  [Codec pSpec U] [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

noncomputable local instance globalWalkStartSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P

set_option backward.isDefEq.respectTransparency false in
omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Exact successful hash-head facts for both inherited hits and fresh misses. -/
theorem globalWalk_hash_success
    (oSpecImpl : QueryImpl oSpec ProbComp) (stmt : StmtIn)
    (qs : QState) (memo : D2SAlgoMemo StmtIn U δ Salt pSpec)
    (hMirror : qs.trΔ.MirrorsQueryLog qs.trace)
    (kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id) :
    ∀ z ∈ support (hyb3StackStep (T_H := T_H) (T_P := T_P)
      (hybVerifierMessageImpl (oSpec := oSpec) (U := U) oSpecImpl)
      (d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
        (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
      (Sum.inr (dsHashQuery stmt)) qs memo kc),
      ∃ cap next, z.1.1 = some ((cap, next), memo) ∧ z.2 = kc ∧
        next.trace = qs.trace ++ [⟨dsHashQuery stmt, cap⟩] ∧
        next.rateCacheP = qs.rateCacheP ∧ next.trΔ.MirrorsQueryLog next.trace ∧
        (stmt, cap) ∈ TraceTableOps.entries next.trΔ.h ∧
        filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.2 = [] := by
  intro z hz
  obtain ⟨cap, next, he, fixed, log⟩ := hyb3StackStep_hash_returns oSpecImpl stmt qs memo kc hz
  have effect := hyb3StackStep_queryEffect oSpecImpl (dsHashQuery stmt) qs memo kc z hz
    cap next memo he
  cases effect with
  | hashHit stmt cap lookup =>
    have hm := TraceTableOps.mem_entries_of_inlu_eq_some lookup
    exact ⟨cap, _, he, fixed, rfl, rfl,
      TraceNabla.MirrorsQueryLog_append_hash_existing hMirror stmt cap hm, hm, log⟩
  | hashMiss stmt cap last lookup draw =>
    refine ⟨cap, _, he, fixed, rfl, rfl,
      TraceNabla.MirrorsQueryLog_append_hash_insert hMirror stmt cap, ?_, log⟩
    apply (TraceNabla.MirrorsQueryLog_append_hash_insert hMirror stmt cap).1 stmt cap |>.mp
    exact List.mem_append_right _ (by simp)

end DuplexSpongeFS.KeyLemma
