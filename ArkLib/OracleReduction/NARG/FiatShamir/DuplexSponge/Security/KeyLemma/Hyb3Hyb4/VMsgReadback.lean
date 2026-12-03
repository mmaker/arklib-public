/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.RateOnlyStackBase
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Layout
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.D2SRateOnlyCache

/-!
# Verifier message readback for the rate-only Claim 5.24 route

An eager readback would read a verifier message back from a materialized chain of full
permutation states. The rate-only machine deliberately does not construct that chain. This file
isolates the part that does not depend on it: the blocks sampled by the lazy reshaper begin with
the encoded verifier message, and adding arbitrary capacities does not change their rate segments.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

open DuplexSpongeFS.ProverTransform

variable {n : ℕ} {pSpec : ProtocolSpec n} {U : Type} [SpongeUnit U] [SpongeSize U]
  [codec : Codec pSpec U] {κ : Type} {verifierMessageSpec : OracleSpec κ}

omit [SpongeUnit U] [SpongeSize U] in
/-- Vector.ofFn over List.get reconstructs a list of the prescribed length. -/
lemma rateOnly_toList_ofFn_get {m : ℕ} {l : List U} (hlen : l.length = m)
    (h : ∀ j : Fin m, (j : ℕ) < l.length) :
    (Vector.ofFn (fun j : Fin m => l.get ⟨(j : ℕ), h j⟩)).toList = l := by
  apply List.ext_getElem
  · simp [hlen]
  · intro k h1 h2
    simp

omit [SpongeUnit U] [SpongeSize U] in
/-- If F starts with l.drop k, then l.take k ++ F starts with l. -/
lemma rateOnly_take_length_append_of_take_drop {l F : List U} {k : ℕ} (hk : k ≤ l.length)
    (hF : F.take (l.length - k) = l.drop k) :
    (l.take k ++ F).take l.length = l := by
  rw [List.take_append]
  have h1 : (l.take k).take l.length = l.take k :=
    List.take_of_length_le (by simp)
  have h2 : (l.take k).length = k := by rw [List.length_take]; omega
  rw [h1, h2, hF, List.take_append_drop]

omit [SpongeUnit U] codec in
/-- Every output of the live rate-only splitter has the supplied units as a prefix, provided
they fit in its allotted rate blocks. -/
lemma rateOnly_take_flatten_of_mem_support_rateBlocksFromUnitsM (m : ℕ) :
    ∀ units : List U, units.length ≤ m * (SpongeSize.R U) →
      ∀ b ∈ support
        (rateOnlyD2SVerifierMessageRateBlocksFromUnitsM (U := U)
          (verifierMessageSpec := verifierMessageSpec)
          m units),
        (b.1.map Vector.toList).flatten.take units.length = units := by
  induction m with
  | zero =>
      intro units hlen b _
      have hunits : units = [] := by
        simpa using List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (by simpa using hlen))
      subst hunits
      simp
  | succ m ih =>
      intro units hlen b hb
      have hdrop : (List.drop (SpongeSize.R U) units).length ≤ m * (SpongeSize.R U) := by
        have hsucc : units.length ≤ m * (SpongeSize.R U) + (SpongeSize.R U) := by
          simpa [Nat.succ_mul] using hlen
        simp only [List.length_drop]
        omega
      rw [rateOnlyD2SVerifierMessageRateBlocksFromUnitsM] at hb
      by_cases hFull : (List.take (SpongeSize.R U) units).length = (SpongeSize.R U)
      · rw [dite_eq_left hFull] at hb
        simp only [pure_bind, mem_support_bind_iff] at hb
        obtain ⟨⟨tail, hTail⟩, htl, hb⟩ := hb
        simp only [support_pure, Set.mem_singleton_iff] at hb
        have hR : (SpongeSize.R U) ≤ units.length := by
          rw [List.length_take] at hFull
          omega
        have hIH := ih (List.drop (SpongeSize.R U) units) hdrop ⟨tail, hTail⟩ htl
        rw [List.length_drop] at hIH
        subst hb
        simp only [List.map_cons, List.flatten_cons]
        rw [rateOnly_toList_ofFn_get hFull]
        exact rateOnly_take_length_append_of_take_drop hR hIH
      · rw [dite_eq_right hFull] at hb
        simp only [mem_support_bind_iff, pure_bind, support_pure,
          Set.mem_singleton_iff] at hb
        obtain ⟨pad, -, ⟨tail, hTail⟩, -, hb⟩ := hb
        have hlt : units.length < (SpongeSize.R U) := by
          rw [List.length_take] at hFull
          omega
        have hu : List.take (SpongeSize.R U) units = units :=
          List.take_of_length_le (le_of_lt hlt)
        have hLen : (List.take (SpongeSize.R U) units ++ pad.toList).length = (SpongeSize.R U) := by
          simp only [List.length_append, Vector.length_toList, List.length_take]
          omega
        subst hb
        simp only [List.map_cons, List.flatten_cons]
        rw [rateOnly_toList_ofFn_get hLen, List.append_assoc]
        exact Eq.trans (List.take_left' (by rw [List.length_take]; omega)) hu

omit [SpongeUnit U] in
/-- A verifier message of size ℓ_V(i) fits into L_V(i) rate blocks. -/
lemma rateOnly_verifierMessageSize_le_Lvi_mul_R (i : pSpec.ChallengeIdx) :
    verifierMessageSize (pSpec := pSpec) i ≤ pSpec.Lᵥᵢ (U := U) i * (SpongeSize.R U) :=
  Lookahead.verifierMessageSize_le_Lvi_mul_R _

omit [SpongeUnit U] in
/-- The rate-only L_V(i)-block reshaper begins with the input verifier message. -/
lemma rateOnly_take_flatten_of_mem_support_rateBlocksFromVerifierMessage
    {i : pSpec.ChallengeIdx} (verifierMessage : Vector U (verifierMessageSize (pSpec := pSpec) i))
    (bs : Vector (Vector U (SpongeSize.R U)) (pSpec.Lᵥᵢ (U := U) i))
    (hbs : bs ∈ support
      (rateOnlyD2SVerifierMessageRateBlocks (U := U) (verifierMessageSpec := verifierMessageSpec)
        (i := i) verifierMessage)) :
    (bs.toList.map Vector.toList).flatten.take (verifierMessageSize (pSpec := pSpec) i)
      = verifierMessage.toList := by
  rw [rateOnlyD2SVerifierMessageRateBlocks] at hbs
  simp only [mem_support_bind_iff] at hbs
  obtain ⟨⟨blocks, hBlocks⟩, hmem, hbs⟩ := hbs
  simp only [support_pure, Set.mem_singleton_iff] at hbs
  have hlen : verifierMessage.toList.length ≤ pSpec.Lᵥᵢ (U := U) i * (SpongeSize.R U) := by
    rw [Vector.length_toList]
    exact rateOnly_verifierMessageSize_le_Lvi_mul_R i
  have key := rateOnly_take_flatten_of_mem_support_rateBlocksFromUnitsM
    (U := U) (verifierMessageSpec := verifierMessageSpec) (pSpec.Lᵥᵢ (U := U) i)
      verifierMessage.toList hlen
    ⟨blocks, hBlocks⟩ hmem
  rw [Vector.length_toList] at key
  subst hbs
  simpa using key

/-!
## Readback through lazy capacities

The tail capacities may be sampled at different times, but each materialized state has exactly the
corresponding stored rate block. This is the semantic fact consumed by the direct lazy-tail
induction.
-/

omit [SpongeUnit U] [SpongeSize U] in
/-- Split the next unit from a rate-segment slice.  This small list identity lives beside the
rate-only readback because it is used by the live final-tail branch, not by a synthetic full-state
cache. -/
lemma rateOnly_take_succ_drop {l T : List U} {p k : Nat} (hp : p < l.length) :
    ((l.drop p) ++ T).take (k + 1) = l[p] :: ((l.drop (p + 1)) ++ T).take k := by
  rw [List.drop_eq_getElem_cons hp, List.cons_append, List.take_succ_cons]

/-- An in-range rate read is exactly the corresponding entry of the state's rate segment. -/
lemma rateOnly_readAt_eq_rateSegment_getElem
    (state : CanonicalSpongeState U) (p : Nat) (hp : p < (SpongeSize.R U)) :
    readAt state p =
      (CanonicalSpongeState.rateSegment (U := U) state).toList[p]'(by simpa using hp) := by
  rw [readAt, dite_eq_left (lt_trans hp SpongeSize.R_lt_N)]
  exact (rateSegment_toList_getElem state p hp).symm

end DuplexSpongeFS.KeyLemma

/-! # Memo consistency for verifier message readback

The cache-independent lookup and consistency facts identify the parsed memo-hit answer
with the verifier message of the fixed carrier.
-/

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)] [codec : Codec pSpec U]
  {δ : Nat} {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]

noncomputable local instance rateOnlyMemoConsistencySampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

omit [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [VCVCompatible Salt] [SaltCodec U δ Salt] in
/-- A memo hit from a consistent memo decodes to the verifier message-carrier value recorded at its
original parser key. -/
lemma rateOnly_memoEntryConsistent_of_lookup_eq_some
    {kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id}
    {memo : D2SAlgoMemo StmtIn U δ Salt pSpec} (hmemo : MemoConsistent (U := U) kc memo)
    {i : pSpec.ChallengeIdx} {stmt : StmtIn} {salt : Salt}
    {encMsgs : pSpec.EncodedProverMessagesBefore U i.1.castSucc}
    {rho : Vector U (verifierMessageSize (pSpec := pSpec) i)}
    (hlookup : lookupD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ) (Salt := Salt)
      (pSpec := pSpec) memo i stmt salt encMsgs = some rho) :
    MemoEntryConsistent (U := U) kc
      ({ roundIdx := i, stmt := stmt, salt := salt, encodedProverMessages := encMsgs,
          response := rho } : D2SAlgoMemoEntry StmtIn U δ Salt pSpec) :=
  hmemo _ (mem_of_lookupD2SAlgoMemo_eq_some memo hlookup)

omit [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [VCVCompatible Salt] [SaltCodec U δ Salt] in
/-- Readback form used at a verifier-round memo hit: once the parser has identified the
prover-message prefix, the stored answer deserializes to exactly the verifier message value of the
fixed carrier.
-/
lemma rateOnly_deserialize_lookupMemo_eq_carrier
    {kc : QueryImpl (fsVerifierMessageOracle (StmtIn × Salt) pSpec) Id}
    {memo : D2SAlgoMemo StmtIn U δ Salt pSpec} (hmemo : MemoConsistent (U := U) kc memo)
    {i : pSpec.ChallengeIdx} {stmt : StmtIn} {salt : Salt}
    {encMsgs : pSpec.EncodedProverMessagesBefore U i.1.castSucc}
    {msgs : pSpec.MessagesUpTo i.1.castSucc}
    {rho : Vector U (verifierMessageSize (pSpec := pSpec) i)}
    (hparse : hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U) i encMsgs = some msgs)
    (hlookup : lookupD2SAlgoMemo (StmtIn := StmtIn) (U := U) (δ := δ) (Salt := Salt)
      (pSpec := pSpec) memo i stmt salt encMsgs = some rho) :
    (Codec.instDeserializeChallenge (pSpec := pSpec) (U := U) i).deserialize rho =
      kc ⟨i, ((stmt, salt), msgs)⟩ := by
  obtain ⟨storedMsgs, hstored, hdecode⟩ :=
    rateOnly_memoEntryConsistent_of_lookup_eq_some hmemo hlookup
  have hmsgs : storedMsgs = msgs := Option.some_inj.mp (hstored.symm.trans hparse)
  subst storedMsgs
  exact hdecode

end DuplexSpongeFS.KeyLemma
