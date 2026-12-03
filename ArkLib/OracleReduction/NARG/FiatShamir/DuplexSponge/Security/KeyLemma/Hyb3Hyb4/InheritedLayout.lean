/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.ObserverReach
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Layout

/-!
# Recorded layouts for inherited-state verifier rounds

The invariant records the verifier's own chain inside the complete shared trace. It imposes
no empty-cache, fresh-key, or inverse-free condition. Goodness is supplied separately when
recovering a BackTrack scan, so the structural facts can also describe bad executions.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack

variable {StmtIn U Salt : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [Codec pSpec U] {δ : ℕ} [SaltCodec U δ Salt]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [VCVCompatible StmtIn] [VCVCompatible U] [VCVCompatible Salt]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Memo" => D2SAlgoMemo StmtIn U δ Salt pSpec
local notation "DIPCarrier" => QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id
local notation "hybVerifierMessageImplₚ" => hybVerifierMessageImpl (U := U)
local notation "CodecBridgeMemo" => d2sCodecBridgeImplMemo (δ := δ) (Salt := Salt)
  (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
local notation "hyb3Stackₚ" => hyb3Stack (T_H := T_H) (T_P := T_P)

/-- The structural part of a verifier round, rooted at its recorded hash answer. -/
structure InheritedRoundLayout (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) (i : Fin (n + 1))
    (sponge : CanonicalDuplexSponge U)
    (qs : QState) where
  prev : CanonicalSpongeState U
  pend : List U
  chain : List (ChainLink U)
  layout : LayoutInv sponge prev pend
  linked : ChainLinked (rateOnlyStartSponge (U := U) cap).state chain prev
  blockCount : chain.length = (rateOnlySchedAt (pSpec := pSpec) (U := U) δ i).1
  absorbCursor : pend.length = (rateOnlySchedAt (pSpec := pSpec) (U := U) δ i).2.1
  squeezeCursor : (sponge.squeezePos : ℕ) = (rateOnlySchedAt (pSpec := pSpec) (U := U) δ i).2.2
  mirror : qs.trΔ.MirrorsQueryLog qs.trace
  hashRecorded : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ qs.trace
  recorded : ∀ t ∈ chain, (⟨dsPermQuery t.1, t.2.1⟩ :
    Sigma (duplexSpongeOracle StmtIn U)) ∈ qs.trace
  bounded : ∀ t ∈ chain, t.2.2.length ≤ (SpongeSize.R U)
  verifierMessageShapes : ∀ y : pSpec.ChallengeIdx, (y.1 : ℕ) < (i : ℕ) →
    RateOnlyVerifierMessageBlockShape (pSpec := pSpec) (U := U) δ (chainBlockList chain) y
  saltWindow : AbsorbWindow chain pend 0 0 π.1.toList
  proverMessageWindows : ∀ j : pSpec.MessageIdx, (j.1 : ℕ) < (i : ℕ) →
    AbsorbWindow chain pend
      (rateOnlySchedAt (pSpec := pSpec) (U := U) δ j.1.castSucc).1
      (rateOnlySchedAt (pSpec := pSpec) (U := U) δ j.1.castSucc).2.1
      ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize (π.2 j)).toList

namespace InheritedRoundLayout

variable {cap : Vector U (SpongeSize.C U)} {stmt : StmtIn}
  {π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ} {i : Fin (n + 1)}
  {sponge : CanonicalDuplexSponge U}
  {qs : D2SQueryState StmtIn pSpec U δ T_H T_P}

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- The shared trace's goodness reconstructs the verifier scan from recorded occurrences. -/
theorem scan (h : InheritedRoundLayout cap stmt π i sponge qs)
    (hgood : ¬ BadEventDS.E qs.trace) :
    HonestScanPrefix (DuplexSpongeFS.Hyb0Hyb1.forwardIndexNabla qs.trace qs.trΔ)
      stmt (chainRem h.chain) sponge.state := by
  have hc := DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover.of_mirrorsQueryLog h.mirror
  refine h.layout.forwardScan_of_recorded hc hgood h.linked ?_ h.recorded h.bounded
  apply honestScanPrefix_of_recorded_hash qs.h_inv hc hgood
  simpa only [show (rateOnlyStartSponge (U := U) cap).state.capacitySegment = cap from
    CanonicalSpongeState.capacitySegment_startState cap (by simp)] using h.hashRecorded

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)] in
/-- At a verifier message boundary the recovered key is exactly the verifier's protocol key. -/
theorem verifierMessage_key (hnd : NondegenerateRounds pSpec) {j : pSpec.ChallengeIdx}
    (h : InheritedRoundLayout cap stmt π j.1.castSucc sponge qs)
    (hgood : ¬ BadEventDS.E qs.trace) :
    ∃ out, backTrackFwd (δ := δ) (pSpec := pSpec) qs.trace qs.trΔ qs.h_inv sponge.state
        (qs.trace.length + 1) = .some out ∧ out.roundIdx = j ∧ out.stmt = stmt ∧ out.salt = π.1 ∧
      d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true ∧
      TraceTransform.hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
        out.roundIdx out.encodedProverMessages =
          some ((π.2 : pSpec.MessagesUpTo (Fin.last n)).take out.roundIdx.1.castSucc) := by
  exact rateOnly_backTrack_key_of_recordedLayout hnd cap qs.h_inv
    (DuplexSpongeFS.Hyb0Hyb1.ForwardFirstCover.of_mirrorsQueryLog h.mirror) hgood π
    h.layout h.linked h.hashRecorded h.recorded h.bounded
    (by rw [rateOnlyRoundEndBlock_eq_schedAt (U := U)]; exact h.blockCount)
    (by rw [rateOnlyRoundEndCursor_eq_schedAt (U := U)]; exact h.absorbCursor)
    h.verifierMessageShapes h.saltWindow h.proverMessageWindows

omit [VCVCompatible StmtIn] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Every permutation position strictly inside the next prover message excludes all verifier message
boundaries. This discharges the schedule premise of the executable absorb-silence theorem. -/
theorem proverMessage_nonboundary (hnd : NondegenerateRounds pSpec) {j : pSpec.MessageIdx}
    (h : InheritedRoundLayout cap stmt π j.1.castSucc sponge qs) :
    ∀ k < duplexOpQueryCount (SpongeSize.R U) sponge.absorbPos
        ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize (π.2 j)).toList.length,
      ∀ y ∈ verifierMessageIdxList (pSpec := pSpec),
        exactFitBlocks (U := U) (δ := δ) y ≠ (chainRem h.chain).length + k + 1 := by
  intro k hk
  rw [chainRem_length]
  apply rateOnly_hno_proverMessage (U := U) hnd j.2
  · rw [← h.blockCount]
    omega
  · rw [rateOnlySchedAt_succ_proverMessage (U := U) j.1 j.2, absorbStep]
    rw [h.layout.absorbPos, h.absorbCursor, Vector.length_toList] at hk
    rw [h.blockCount]
    simpa only [Nat.add_assoc] using
      Nat.add_le_add_left (Nat.succ_le_of_lt hk)
        (rateOnlySchedAt (pSpec := pSpec) (U := U) δ j.1.castSucc).1

noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

omit [VCVCompatible Salt] [VCVCompatible StmtIn] in
/-- A successful good prover-message round preserves the sampled oracle and memo, and emits no
public verifier message entries. Goodness is required only of the resulting shared trace. -/
theorem proverMessage_silent
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (hnd : NondegenerateRounds pSpec) {j : pSpec.MessageIdx}
    (h : InheritedRoundLayout cap stmt π j.1.castSucc sponge qs)
    (memo : Memo)
    (kc : DIPCarrier) :
    ∀ z ∈ support (hyb3Stackₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.absorb sponge
        ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize (π.2 j)).toList))
      qs memo kc),
      ∀ answer next memo', z.1.1 = some ((answer, next), memo') →
        ¬ BadEventDS.E next.trace → memo' = memo ∧ z.2 = kc ∧
          filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.2 = [] := by
  intro z hz answer next memo' he hgood
  have hrun := (hyb3Stack_success_certificate oSpecImpl _ qs memo kc z hz answer next memo' he).1
  obtain ⟨extra, hextra⟩ := trace_prefix_of_supported_history oSpecImpl hrun
  have hgood0 : ¬ BadEventDS.E qs.trace :=
    DuplexSpongeFS.Hyb0Hyb1.not_E_prefix (by rwa [hextra])
  have hz' := hyb3TerminalObserver_supported_success oSpecImpl _ qs memo kc
    z hz answer next memo' he
  obtain ⟨_, _, he', hk, hl⟩ :=
    hyb3TerminalObserver_absorb_certificate oSpecImpl stmt _ sponge qs memo kc (chainRem h.chain)
      h.mirror (h.scan hgood0) (h.proverMessage_nonboundary hnd) (z, next) hz' hgood
  exact ⟨congrArg Prod.snd (Option.some.inj (he.symm.trans he')), hk, hl⟩

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A successful good verifier message round emits exactly its protocol query, even when its
initial state contains the prover's tables and cached answer tails. -/
theorem verifierMessage_log
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (hnd : NondegenerateRounds pSpec) {j : pSpec.ChallengeIdx}
    (h : InheritedRoundLayout cap stmt π j.1.castSucc sponge qs)
    (memo : Memo)
    (kc₀ kc : DIPCarrier)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
      (default, [], kc₀) (qs, memo, kc)) :
    ∀ z ∈ support (hyb3Stackₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (permWide (oSpec := oSpec) (StmtIn := StmtIn)
        (DuplexSponge.squeeze sponge (verifierMessageSize (pSpec := pSpec) j))) qs memo kc),
      ∀ answer next memo', z.1.1 = some ((answer, next), memo') →
        ¬ BadEventDS.E next.trace → z.2 = kc ∧
          filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.2 =
            [⟨Sum.inr ⟨j, ((stmt, SaltCodec.encode (Salt := Salt) π.1),
                (π.2 : pSpec.MessagesUpTo (Fin.last n)).take j.1.castSucc)⟩,
              kc ⟨j, ((stmt, SaltCodec.encode (Salt := Salt) π.1),
                (π.2 : pSpec.MessagesUpTo (Fin.last n)).take j.1.castSucc)⟩⟩] := by
  intro z hz answer next memo' he hgood
  have hrun := (hyb3Stack_success_certificate oSpecImpl _ qs memo kc z hz answer next memo' he).1
  obtain ⟨extra, hextra⟩ := trace_prefix_of_supported_history oSpecImpl hrun
  have hgood0 : ¬ BadEventDS.E qs.trace :=
    DuplexSpongeFS.Hyb0Hyb1.not_E_prefix (by rwa [hextra])
  have hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U) := by
    rw [h.squeezeCursor, rateOnlySchedAt_eq_walkPos (U := U)]
    exact walkPos_squeezeCursor_eq_rate hnd j
  obtain ⟨out, hbt, hj, hstmt, hsalt, himg, hparse⟩ := h.verifierMessage_key hnd hgood0
  subst j
  have hz' := hyb3TerminalObserver_supported_success oSpecImpl _ qs memo kc
    z hz answer next memo' he
  have result := (hyb3TerminalObserver_verifierMessage_certificate oSpecImpl hnd kc₀ kc qs memo
    history out _ sponge hpos hbt himg hparse (z, next) hz' hgood).2
  rw [hstmt, hsalt] at result
  exact result

omit [VCVCompatible StmtIn] [VCVCompatible Salt] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Message absorption transports the recorded invariant using only source execution and the
final table mirror; the oracle implementation supplies these two certificates. -/
theorem proverMessage_of_execution
    {ι : Type} {oSpec : OracleSpec ι} (hnd : NondegenerateRounds pSpec)
    {j : pSpec.MessageIdx} (h : InheritedRoundLayout cap stmt π j.1.castSucc sponge qs)
    {answer : CanonicalDuplexSponge U}
    {next : QState}
    (run : SpongeExecution (permWide (oSpec := oSpec) (StmtIn := StmtIn)
      (DuplexSponge.absorb sponge
        ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize (π.2 j)).toList))
      qs.trace answer next.trace)
    (hm : next.trΔ.MirrorsQueryLog next.trace) :
    Nonempty (InheritedRoundLayout cap stmt π j.1.succ answer next) := by
  have hnonempty : ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize
      (π.2 j)).toList ≠ [] := by
    intro hh
    have hh' := congrArg List.length hh
    simp only [Vector.length_toList, List.length_nil] at hh'
    exact (hnd.proverMessagePos j).ne' hh'
  obtain ⟨prev', pend', ch', hl, hlink, hcount, hcursor, hsqueeze, ⟨new, hnew⟩,
    hbounded, hrecorded, hwindows, hmessage⟩ :=
    SpongeExecution.absorb_round_layout sponge _ hnonempty _ h.prev h.pend h.chain
      h.layout h.linked h.bounded
      run h.recorded
  obtain ⟨extra, hextra⟩ := run.trace_prefix
  refine ⟨⟨prev', pend', ch', hl, hlink, ?_, ?_, ?_, hm, ?_, hrecorded, hbounded,
    ?_, hwindows h.saltWindow, ?_⟩⟩
  · rw [rateOnlySchedAt_succ_proverMessage (U := U) j.1 j.2, absorbStep]
    simpa only [h.blockCount, h.layout.absorbPos, h.absorbCursor, Vector.length_toList]
      using hcount
  · rw [rateOnlySchedAt_succ_proverMessage (U := U) j.1 j.2, absorbStep]
    simpa only [h.layout.absorbPos, h.absorbCursor, Vector.length_toList] using hcursor
  · rw [rateOnlySchedAt_succ_proverMessage (U := U) j.1 j.2, absorbStep]
    simpa only [ite_eq_right (hnd.proverMessagePos j).ne'] using hsqueeze
  · rw [← hextra]
    exact List.mem_append_left _ h.hashRecorded
  · intro y hy
    have hne : y.1 ≠ j.1 := by
      intro heq
      have hd := y.2
      rw [heq, j.2] at hd
      cases hd
    have hlt : (y.1 : ℕ) < (j.1.castSucc : ℕ) := by
      have hv : (y.1 : ℕ) ≠ (j.1 : ℕ) := fun he => hne (Fin.ext he)
      simp only [Fin.val_succ, Fin.val_castSucc] at hy ⊢
      omega
    rw [hnew, rateOnly_chainBlockList_append]
    exact (h.verifierMessageShapes y hlt).append
  · intro k hk
    by_cases heq : k = j
    · subst k
      simpa only [h.blockCount, h.absorbCursor] using hmessage
    · apply hwindows
      apply h.proverMessageWindows k
      have hv : (k.1 : ℕ) ≠ (j.1 : ℕ) := by
        intro hv
        exact heq (Subtype.ext (Fin.ext hv))
      simp only [Fin.val_succ, Fin.val_castSucc] at hk ⊢
      omega
omit [VCVCompatible StmtIn] [VCVCompatible Salt] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Verifier message squeezing transports all earlier windows and records the new block shape
independently of the handler used to realize its source execution. -/
theorem verifierMessage_of_execution
    {ι : Type} {oSpec : OracleSpec ι} (hnd : NondegenerateRounds pSpec)
    {j : pSpec.ChallengeIdx} (h : InheritedRoundLayout cap stmt π j.1.castSucc sponge qs)
    {answer : Vector U (verifierMessageSize (pSpec := pSpec) j) × CanonicalDuplexSponge U}
    {next : QState}
    (run : SpongeExecution (permWide (oSpec := oSpec) (StmtIn := StmtIn)
      (DuplexSponge.squeeze sponge (verifierMessageSize (pSpec := pSpec) j)))
      qs.trace answer next.trace)
    (hm : next.trΔ.MirrorsQueryLog next.trace) :
    Nonempty (InheritedRoundLayout cap stmt π j.1.succ answer.2 next) := by
  have hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U) := by
    rw [h.squeezeCursor, rateOnlySchedAt_eq_walkPos (U := U)]
    exact walkPos_squeezeCursor_eq_rate hnd j
  obtain ⟨prev', ch', ⟨hl, new, hnew, hblocks, hshape⟩, hlink, hcount,
    hbounded, hwindows, hrecorded, hcursor⟩ :=
    SpongeExecution.verifierMessage_shape hnd j sponge h.prev h.pend h.chain h.layout
      _ h.linked h.bounded hpos
      (by rw [rateOnlyRoundEndBlock_eq_schedAt (U := U)]; exact h.blockCount)
      (by rw [rateOnlyRoundEndCursor_eq_schedAt (U := U)]; exact h.absorbCursor)
      run h.recorded
  obtain ⟨extra, hextra⟩ := run.trace_prefix
  refine ⟨⟨prev', [], ch', hl, hlink, ?_, ?_, ?_, hm, ?_, hrecorded, hbounded,
    ?_, hwindows h.saltWindow, ?_⟩⟩
  · rw [rateOnlyRoundSqueezeEndBlock_eq_schedAt (U := U)] at hcount
    exact hcount
  · rw [rateOnlySchedAt_succ_verifierMessage (U := U) j.1 j.2, squeezeStep]
    simp only [ite_eq_right (hnd.verifierMessageSize_ne_zero j), List.length_nil]
  · rw [rateOnlySchedAt_succ_verifierMessage (U := U) j.1 j.2, squeezeStep]
    rw [← h.squeezeCursor, hpos]
    exact hcursor
  · rw [← hextra]
    exact List.mem_append_left _ h.hashRecorded
  · intro y hy
    by_cases heq : y = j
    · subst y
      exact hshape
    · have hv : (y.1 : ℕ) ≠ (j.1 : ℕ) := fun hv => heq (Subtype.ext (Fin.ext hv))
      have hlt : (y.1 : ℕ) < (j.1.castSucc : ℕ) := by
        simp only [Fin.val_succ, Fin.val_castSucc] at hy ⊢
        omega
      rw [hnew, rateOnly_chainBlockList_append]
      exact (h.verifierMessageShapes y hlt).append
  · intro k hk
    apply hwindows
    apply h.proverMessageWindows k
    have hne : k.1 ≠ j.1 := by
      intro heq
      have hd := k.2
      rw [heq, j.2] at hd
      cases hd
    have hv : (k.1 : ℕ) ≠ (j.1 : ℕ) := fun hv => hne (Fin.ext hv)
    simp only [Fin.val_succ, Fin.val_castSucc] at hk ⊢
    omega
omit [VCVCompatible StmtIn] [VCVCompatible Salt] [VCVCompatible U]
  [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [(i : pSpec.MessageIdx) → VCVCompatible (pSpec.Message i)] in
/-- Salt absorption initializes the recorded invariant from its hash occurrence and source
execution, including an empty salt, under any implementation that preserves the final mirror. -/
theorem initial_of_execution
    {ι : Type} {oSpec : OracleSpec ι}
    (hhash : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ qs.trace)
    {answer : CanonicalDuplexSponge U}
    {next : QState}
    (run : SpongeExecution (permWide (oSpec := oSpec) (StmtIn := StmtIn)
      (DuplexSponge.absorb (rateOnlyStartSponge (U := U) cap) π.1.toList))
      qs.trace answer next.trace)
    (hm : next.trΔ.MirrorsQueryLog next.trace) :
    Nonempty (InheritedRoundLayout cap stmt π 0 answer next) := by
  obtain ⟨extra, hextra⟩ := run.trace_prefix
  have hh : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈
      next.trace := by
    rw [← hextra]
    exact List.mem_append_left _ hhash
  by_cases hnil : π.1.toList = []
  · have hδ : δ = 0 := by
      simpa only [Vector.length_toList, List.length_nil] using congrArg List.length hnil
    rw [hnil, duplexAbsorb_nil, permWide_pure] at run
    obtain ⟨rfl, _⟩ := run
    refine ⟨⟨_, [], [], rateOnly_layoutInv_startSponge cap, ChainLinked.nil,
      ?_, ?_, ?_, hm, hh, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [rateOnlySchedAt_zero, initialScheduleState, hδ, duplexOpQueryCount]
    · simp [rateOnlySchedAt_zero, initialScheduleState, hδ, duplexOpFinalPos]
    · rfl
    · simp
    · simp
    · intro y hy; exact False.elim (Nat.not_lt_zero _ hy)
    · rw [hnil]
      exact absorbWindow_of_absorb (newer := []) (ch := []) (pend := []) (pend' := [])
        (ls := []) (by simp) (by simp [chainBlocks]) (by simp)
    · intro k hk; exact False.elim (Nat.not_lt_zero _ hk)
  · obtain ⟨prev', pend', ch', hl, hlink, hcount, hcursor, hsqueeze, _,
      hbounded, hrecorded, _, hwindow⟩ :=
      SpongeExecution.absorb_round_layout (rateOnlyStartSponge (U := U) cap) _ hnil
        _ _ [] [] (rateOnly_layoutInv_startSponge cap) ChainLinked.nil (by simp)
        run (by simp)
    refine ⟨⟨prev', pend', ch', hl, hlink, ?_, ?_, ?_, hm, hh, hrecorded, hbounded,
      ?_, hwindow, ?_⟩⟩
    · have h0 : ((rateOnlyStartSponge (U := U) cap).absorbPos : ℕ) = 0 := rfl
      simpa only [h0, rateOnlySchedAt_zero, initialScheduleState, List.length_nil,
        Nat.zero_add, Vector.length_toList] using hcount
    · have h0 : ((rateOnlyStartSponge (U := U) cap).absorbPos : ℕ) = 0 := rfl
      simpa only [h0, rateOnlySchedAt_zero, initialScheduleState, Vector.length_toList]
        using hcursor
    · exact hsqueeze
    · intro y hy; exact False.elim (Nat.not_lt_zero _ hy)
    · intro k hk; exact False.elim (Nat.not_lt_zero _ hk)

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Successful message absorption preserves the complete recorded round layout. This
structural transition does not assume that the resulting trace is good. -/
theorem proverMessage_layout
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (hnd : NondegenerateRounds pSpec) {j : pSpec.MessageIdx}
    (h : InheritedRoundLayout cap stmt π j.1.castSucc sponge qs)
    (memo : Memo)
    (kc₀ kc : DIPCarrier)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
      (default, [], kc₀) (qs, memo, kc)) :
    ∀ z ∈ support (hyb3Stackₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.absorb sponge
        ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize (π.2 j)).toList))
      qs memo kc),
      ∀ answer next memo', z.1.1 = some ((answer, next), memo') →
        Nonempty (InheritedRoundLayout cap stmt π j.1.succ answer next) := by
  intro z hz answer next memo' he
  obtain ⟨hrun, execution⟩ := hyb3Stack_success_certificate oSpecImpl _ qs memo kc
    z hz answer next memo' he
  have hm := (supported_history_facts oSpecImpl (history.trans hrun)).mirror
    TraceNabla.MirrorsQueryLog_empty_nil
  exact h.proverMessage_of_execution hnd
    execution hm


omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Successful verifier message squeezing preserves the recorded round invariant, adding the
new verifier message's block shape while preserving every earlier prover-message window. -/
theorem verifierMessage_layout
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (hnd : NondegenerateRounds pSpec) {j : pSpec.ChallengeIdx}
    (h : InheritedRoundLayout cap stmt π j.1.castSucc sponge qs)
    (memo : Memo)
    (kc₀ kc : DIPCarrier)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
      (default, [], kc₀) (qs, memo, kc)) :
    ∀ z ∈ support (hyb3Stackₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (permWide (oSpec := oSpec) (StmtIn := StmtIn)
        (DuplexSponge.squeeze sponge (verifierMessageSize (pSpec := pSpec) j))) qs memo kc),
      ∀ answer next memo', z.1.1 = some ((answer, next), memo') →
        Nonempty (InheritedRoundLayout cap stmt π j.1.succ answer.2 next) := by
  intro z hz answer next memo' he
  obtain ⟨hrun, execution⟩ := hyb3Stack_success_certificate oSpecImpl _ qs memo kc
    z hz answer next memo' he
  have hm := (supported_history_facts oSpecImpl (history.trans hrun)).mirror
    TraceNabla.MirrorsQueryLog_empty_nil
  exact h.verifierMessage_of_execution hnd
    execution hm


omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Salt absorption initializes the round invariant in an inherited reachable state.
The recorded hash answer is the root; neither an empty prover trace nor goodness is needed. -/
theorem salt_layout
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (memo : Memo)
    (kc₀ kc : DIPCarrier)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
      (default, [], kc₀) (qs, memo, kc))
    (hhash : (⟨dsHashQuery stmt, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ qs.trace) :
    ∀ z ∈ support (hyb3Stackₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (permWide (oSpec := oSpec) (StmtIn := StmtIn)
        (DuplexSponge.absorb (rateOnlyStartSponge (U := U) cap) π.1.toList)) qs memo kc),
      ∀ answer next memo', z.1.1 = some ((answer, next), memo') →
        Nonempty (InheritedRoundLayout cap stmt π 0 answer next) := by
  intro z hz answer next memo' he
  obtain ⟨hrun, execution⟩ := hyb3Stack_success_certificate oSpecImpl _ qs memo kc
    z hz answer next memo' he
  have hm := (supported_history_facts oSpecImpl (history.trans hrun)).mirror
    TraceNabla.MirrorsQueryLog_empty_nil
  exact initial_of_execution hhash
    execution hm

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- On a successful good verifier message round, the verifier decodes the answer at its exact
protocol key in the original sampled oracle. -/
theorem verifierMessage_response
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (hnd : NondegenerateRounds pSpec) {j : pSpec.ChallengeIdx}
    (h : InheritedRoundLayout cap stmt π j.1.castSucc sponge qs)
    (memo : Memo)
    (kc₀ kc : DIPCarrier)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
      (default, [], kc₀) (qs, memo, kc)) :
    ∀ z ∈ support (hyb3Stackₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (permWide (oSpec := oSpec) (StmtIn := StmtIn)
        (DuplexSponge.squeeze sponge (verifierMessageSize (pSpec := pSpec) j))) qs memo kc),
      ∀ answer next memo', z.1.1 = some ((answer, next), memo') →
        ¬ BadEventDS.E next.trace →
        (Codec.instDeserializeChallenge (pSpec := pSpec) (U := U) j).deserialize answer.1 =
          kc ⟨j, ((stmt, SaltCodec.encode (Salt := Salt) π.1),
            (π.2 : pSpec.MessagesUpTo (Fin.last n)).take j.1.castSucc)⟩ := by
  intro z hz answer next memo' he hgood
  have hcarrier := (h.verifierMessage_log oSpecImpl hnd memo kc₀ kc history
    z hz answer next memo' he hgood).1
  have hrun := (hyb3Stack_success_certificate oSpecImpl _ qs memo kc z hz answer next memo' he).1
  obtain ⟨extra, hextra⟩ := trace_prefix_of_supported_history oSpecImpl hrun
  have hgood0 : ¬ BadEventDS.E qs.trace :=
    DuplexSpongeFS.Hyb0Hyb1.not_E_prefix (by rwa [hextra])
  have hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U) := by
    rw [h.squeezeCursor, rateOnlySchedAt_eq_walkPos (U := U)]
    exact walkPos_squeezeCursor_eq_rate hnd j
  obtain ⟨out, hbt, hj, hstmt, hsalt, himg, hparse⟩ := h.verifierMessage_key hnd hgood0
  subst j
  have result := reachable_squeeze_response oSpecImpl kc₀ kc qs memo history hnd out _
    sponge hpos hbt himg hparse z hz answer next memo' he hgood
  rw [hstmt, hsalt, hcarrier] at result
  exact result

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- A successful round preserves its recorded layout for every incoming transcript. On a good
final trace it also preserves the carrier, extends an ideal incoming transcript, and contributes
exactly the next segment of the ideal public log. -/
theorem round_certificate
    {ι : Type} {oSpec : OracleSpec ι} (oSpecImpl : QueryImpl oSpec ProbComp)
    (hnd : NondegenerateRounds pSpec) (k : Fin n) (tr : pSpec.Transcript k.castSucc)
    (h : InheritedRoundLayout cap stmt π k.castSucc sponge qs)
    (memo : Memo)
    (kc₀ kc : DIPCarrier)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
      (default, [], kc₀) (qs, memo, kc)) :
    ∀ z ∈ support (hyb3Stackₚ (hybVerifierMessageImplₚ oSpecImpl) CodecBridgeMemo
      (narrowWide (rateOnlyDeriveRoundBody (oSpec := oSpec) (StmtIn := StmtIn)
        π.2 k (sponge, tr))) qs memo kc),
      ∀ answer next memo', z.1.1 = some ((answer, next), memo') →
        Nonempty (InheritedRoundLayout cap stmt π k.succ answer.1 next) ∧
          (¬ BadEventDS.E next.trace → z.2 = kc ∧
            (tr = (fsDerivedAux (oSpec := oSpec) (U := U) kc
                (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 k.castSucc).1 →
              answer.2 = (fsDerivedAux (oSpec := oSpec) (U := U) kc
                (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 k.succ).1) ∧
            filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U)
                ((fsDerivedAux (oSpec := oSpec) (U := U) kc
                  (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 k.castSucc).2) ++
              filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.2 =
            filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U)
              ((fsDerivedAux (oSpec := oSpec) (U := U) kc
                (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 k.succ).2)) := by
  intro z hz answer next memo' he
  cases hdir : pSpec.dir k with
  | P_to_V =>
    rw [rateOnlyDeriveRoundBody_proverMessage π.2 hdir, narrowWide_bind,
      narrowWide_liftM_perm, hyb3Stack_bind] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    cases hv : p.1.1 with
    | none =>
      simp only [hv, support_pure, Set.mem_singleton_iff] at hz
      subst z
      cases he
    | some pair =>
      have hl := h.proverMessage_layout oSpecImpl hnd memo kc₀ kc history
        p hp pair.1.1 pair.1.2 pair.2 hv
      have hc := h.proverMessage_silent oSpecImpl hnd memo kc p hp pair.1.1 pair.1.2 pair.2 hv
      simp only [hv, narrowWide_pure, hyb3Stack_pure, map_pure,
        support_pure, Set.mem_singleton_iff] at hz
      subst z
      cases Option.some.inj he
      refine ⟨hl, fun hg => ⟨(hc hg).2.1, ?_, ?_⟩⟩
      · intro htr
        rw [htr]
        exact (congrArg Prod.fst (fsDerivedAux_succ_proverMessage (oSpec := oSpec) (U := U) kc
          (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 k hdir)).symm
      · have heq := congrArg Prod.snd (fsDerivedAux_succ_proverMessage (oSpec := oSpec) (U := U) kc
          (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 k hdir)
        change _ ++ filterD2SVerifierMessagePlusUnitQueryLog (p.1.2 ++ []) = _
        rw [List.append_nil, (hc hg).2.2, List.append_nil]
        exact congrArg _ heq.symm
  | V_to_P =>
    rw [rateOnlyDeriveRoundBody_verifierMessage π.2 hdir, rateOnlyVerifierMessageRoundBody,
      narrowWide_bind, narrowWide_liftM_perm, hyb3Stack_bind] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    cases hv : p.1.1 with
    | none =>
      simp only [hv, support_pure, Set.mem_singleton_iff] at hz
      subst z
      cases he
    | some pair =>
      have hl := h.verifierMessage_layout oSpecImpl hnd memo kc₀ kc history
        p hp pair.1.1 pair.1.2 pair.2 hv
      have hc := h.verifierMessage_log oSpecImpl hnd memo kc₀ kc history
        p hp pair.1.1 pair.1.2 pair.2 hv
      have hr := h.verifierMessage_response oSpecImpl hnd memo kc₀ kc history
        p hp pair.1.1 pair.1.2 pair.2 hv
      simp only [hv, narrowWide_pure, hyb3Stack_pure, map_pure,
        support_pure, Set.mem_singleton_iff] at hz
      subst z
      cases Option.some.inj he
      refine ⟨hl, fun hg => ⟨(hc hg).1, ?_, ?_⟩⟩
      · intro htr
        rw [htr]
        exact (congrArg (fun v => (fsDerivedAux (oSpec := oSpec) (U := U) kc
          (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 k.castSucc).1.concat v)
          (hr hg)).trans
          (congrArg Prod.fst (fsDerivedAux_succ_verifierMessage (oSpec := oSpec) (U := U) kc
            (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 k hdir)).symm
      · have heq := congrArg Prod.snd (fsDerivedAux_succ_verifierMessage (oSpec := oSpec)
          (U := U) kc (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 k hdir)
        change _ ++ filterD2SVerifierMessagePlusUnitQueryLog (p.1.2 ++ []) = _
        rw [List.append_nil, (hc hg).2]
        have heq' := congrArg (filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec)
          (U := U)) heq
        simp only [filterD2SVerifierMessagePlusUnitQueryLog_append] at heq'
        exact heq'.symm

end InheritedRoundLayout

omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- An actual verifier round cannot abort while its observed terminal trace is good. -/
theorem hyb3TerminalObserver_round_isSome
    {ι : Type} {oSpec : OracleSpec ι}
    (oSpecImpl : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) (k : Fin n)
    (sponge : CanonicalDuplexSponge U) (tr : pSpec.Transcript k.castSucc)
    (qs : QState) (memo : Memo)
      (kc₀ kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (h : InheritedRoundLayout cap stmt π k.castSucc sponge qs)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
      (default, [], kc₀) (qs, memo, kc)) :
    ∀ z ∈ support (hyb3TerminalObserver oSpecImpl
      (narrowWide (rateOnlyDeriveRoundBody (oSpec := oSpec) (StmtIn := StmtIn)
        π.2 k (sponge, tr))) qs memo kc),
      ¬ BadEventDS.E z.2.trace → z.1.1.1.isSome = true := by
  intro z hz hgood
  obtain ⟨extra, hextra⟩ := hyb3TerminalObserver_trace_prefix oSpecImpl _ qs memo kc z hz
  have hgood0 : ¬ BadEventDS.E qs.trace :=
    DuplexSpongeFS.Hyb0Hyb1.not_E_prefix (by rwa [hextra])
  cases hdir : pSpec.dir k with
  | P_to_V =>
    rw [rateOnlyDeriveRoundBody_proverMessage π.2 hdir] at hz
    simp only [narrowWide_bind, narrowWide_liftM_perm, narrowWide_pure] at hz
    rw [hyb3TerminalObserver_bind_pure, support_map] at hz
    obtain ⟨p, hp, hpz⟩ := hz
    subst z
    obtain ⟨_, _, he, _, _⟩ :=
      hyb3TerminalObserver_absorb_certificate oSpecImpl stmt _ sponge qs memo kc
      (chainRem h.chain) h.mirror (h.scan hgood0)
      (h.proverMessage_nonboundary hnd (j := ⟨k, hdir⟩)) p hp hgood
    simp only [he, Option.map_some, Option.isSome_some]
  | V_to_P =>
    rw [rateOnlyDeriveRoundBody_verifierMessage π.2 hdir, rateOnlyVerifierMessageRoundBody] at hz
    simp only [narrowWide_bind, narrowWide_liftM_perm, narrowWide_pure] at hz
    rw [hyb3TerminalObserver_bind_pure, support_map] at hz
    obtain ⟨p, hp, hpz⟩ := hz
    subst z
    have hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U) := by
      rw [h.squeezeCursor, rateOnlySchedAt_eq_walkPos (U := U)]
      exact Backtrack.walkPos_squeezeCursor_eq_rate hnd ⟨k, hdir⟩
    obtain ⟨out, hbt, hj, hstmt, hsalt, himg, hparse⟩ :=
      h.verifierMessage_key hnd (j := ⟨k, hdir⟩) hgood0
    have ht := hyb3TerminalObserver_verifierMessage_certificate oSpecImpl hnd kc₀ kc qs memo history
      out _ sponge hpos hbt himg hparse
    rw [hj] at ht
    simpa only [Option.isSome_map] using (ht p hp hgood).1


omit [VCVCompatible StmtIn] [VCVCompatible Salt] in
/-- Every successful verifier prefix preserves its recorded layout. Its good outcomes jointly
have the ideal transcript and public log under the unchanged initial sampled oracle.
The complete recursive verifier derivation cannot abort on a good terminal trace.
Both properties follow the same supported execution, including successful bad outcomes. -/
theorem InheritedRoundLayout.derive_terminal_certificate
    {ι : Type} {oSpec : OracleSpec ι}
    {cap : Vector U (SpongeSize.C U)} {stmt : StmtIn}
    {π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ}
    {sponge : CanonicalDuplexSponge U} {qs : QState}
    (oSpecImpl : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (h : InheritedRoundLayout cap stmt π 0 sponge qs)
    (memo : Memo) (kc₀ kc : DIPCarrier)
    (history : Relation.ReflTransGen (Hyb3SupportedStep oSpecImpl)
      (default, [], kc₀) (qs, memo, kc)) (i : Fin (n + 1)) :
    ∀ z ∈ support (hyb3TerminalObserver oSpecImpl
      (narrowWide (ProtocolSpec.Messages.deriveTranscriptDSFSAux (pSpec := pSpec)
        (oSpec := oSpec) (StmtIn := StmtIn) (U := U) sponge π.2 i)) qs memo kc),
      (∀ answer next memo', z.1.1.1 = some ((answer, next), memo') →
        Nonempty (InheritedRoundLayout cap stmt π i answer.1 next) ∧
          (¬ BadEventDS.E next.trace → z.1.2 = kc ∧
            answer.2 = (fsDerivedAux (oSpec := oSpec) (U := U) kc
              (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 i).1 ∧
            filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U) z.1.1.2 =
              filterD2SVerifierMessagePlusUnitQueryLog (oSpec := oSpec) (U := U)
                ((fsDerivedAux (oSpec := oSpec) (U := U) kc
                  (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 i).2))) ∧
      (¬ BadEventDS.E z.2.trace → z.1.1.1.isSome = true) := by
  induction i using Fin.induction with
  | zero =>
    intro z hz
    simp only [ProtocolSpec.Messages.deriveTranscriptDSFSAux, Fin.induction_zero,
      narrowWide_pure, hyb3TerminalObserver_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    refine ⟨?_, by intros; rfl⟩
    intro answer next memo' he
    cases Option.some.inj he
    refine ⟨⟨h⟩, fun _ => ⟨rfl, ?_, rfl⟩⟩
    funext i
    exact i.elim0
  | succ k ih =>
    intro z hz
    rw [rateOnlyDeriveTranscriptDSFSAux_succ, narrowWide_bind, hyb3TerminalObserver_bind] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨hprefixCertificate, hprefixLive⟩ := ih p hp
    cases hv : p.1.1.1 with
    | none =>
      simp only [hv, support_pure, Set.mem_singleton_iff] at hz
      subst z
      refine ⟨by intros; contradiction, ?_⟩
      intro hgood
      have bad := hprefixLive hgood
      simp only [hv, Option.isSome_none, Bool.false_eq_true] at bad
    | some pair =>
      obtain ⟨⟨hl⟩, hprefixAgreement⟩ :=
        hprefixCertificate pair.1.1 pair.1.2 pair.2 hv
      have hps := Set.mem_image_of_mem Prod.fst hp
      rw [← support_map, hyb3TerminalObserver_fst] at hps
      have hprefix := (hyb3Stack_success_certificate oSpecImpl _ qs memo kc p.1 hps
        pair.1.1 pair.1.2 pair.2 hv).1
      simp only [hv] at hz
      obtain ⟨q, hq, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      obtain rfl := (mem_support_pure_iff _ _).mp hz
      refine ⟨?_, hyb3TerminalObserver_round_isSome oSpecImpl hnd cap stmt π k pair.1.1.1
        pair.1.1.2 pair.1.2 pair.2 kc₀ p.1.2 hl (history.trans hprefix) q hq⟩
      intro answer next memo' he
      have hqs := Set.mem_image_of_mem Prod.fst hq
      rw [← support_map, hyb3TerminalObserver_fst] at hqs
      have hr := hl.round_certificate oSpecImpl hnd k pair.1.1.2 pair.2 kc₀ p.1.2
        (history.trans hprefix) q.1 hqs answer next memo' he
      refine ⟨hr.1, fun hg => ?_⟩
      have htail := (hyb3Stack_success_certificate oSpecImpl _ pair.1.2 pair.2 p.1.2
        q.1 hqs answer next memo' he).1
      obtain ⟨extra, hextra⟩ := trace_prefix_of_supported_history oSpecImpl htail
      have hgoodPrefix : ¬ BadEventDS.E pair.1.2.trace :=
        DuplexSpongeFS.Hyb0Hyb1.not_E_prefix (by rwa [hextra])
      obtain ⟨hcarrier, htranscript, hlogs⟩ := hprefixAgreement hgoodPrefix
      obtain ⟨hcarrier', htranscript', hlogs'⟩ := hr.2 hg
      refine ⟨hcarrier'.trans hcarrier, ?_, ?_⟩
      · have htr : pair.1.1.2 = (fsDerivedAux (oSpec := oSpec) (U := U) p.1.2
            (stmt, SaltCodec.encode (Salt := Salt) π.1) (Fin.last n) π.2 k.castSucc).1 := by
          simpa only [hcarrier] using htranscript
        simpa only [hcarrier] using htranscript' htr
      · rw [hcarrier] at hlogs'
        change filterD2SVerifierMessagePlusUnitQueryLog (p.1.1.2 ++ q.1.1.2) = _
        rw [filterD2SVerifierMessagePlusUnitQueryLog_append, hlogs]
        exact hlogs'

end DuplexSpongeFS.KeyLemma
