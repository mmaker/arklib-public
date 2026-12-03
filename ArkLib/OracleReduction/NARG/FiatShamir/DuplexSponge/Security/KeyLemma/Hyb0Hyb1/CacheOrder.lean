/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostHandler
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.PrefixStable
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Schedule
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.ScheduleArith

/-!
# Pending cache keys are `BackTrack`-`noResult` positions

Under `¬E`, `BackTrack` returns `noResult` at a pending rate-only cache key, which lies strictly
inside a squeeze window. Hence answering from the cache before running `BackTrack`, as the oracle
wrapper does, agrees with `StdTrace`, which runs `BackTrack` at every forward query.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.Hyb0Hyb1 DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.ProverTransform

/-! ## 1. The chain certificate -/

section Certificate

variable {StmtIn : Type} [DecidableEq StmtIn] {U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq U] {n : ℕ} {pSpec : ProtocolSpec n}
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {trace : QueryLog (duplexSpongeOracle StmtIn U)}
  {trΔ : TraceNabla T_H T_P StmtIn U}

/-- **`σ` is a state strictly inside round `i`'s verifier message squeeze**, as `backTrackFwd`
sees it: the forward-first scan from `σ` walks `rem` and anchors at `stmt`, and the block index
`rem.length` lies strictly inside round `i`'s squeeze window. -/
structure IsMidSqueezeChain (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (trΔ : TraceNabla T_H T_P StmtIn U) (i : pSpec.ChallengeIdx) (stmt : StmtIn)
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (σ : CanonicalSpongeState U) : Prop where
  /-- The forward-first scan from `σ` reconstructs `rem` and anchors at `stmt`. -/
  scan : HonestScanPrefix (forwardIndexNabla trace trΔ) stmt rem σ
  /-- The chain is past round `i`'s prover-message absorb end. -/
  lo : roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i < rem.length
  /-- The chain has not reached the end of round `i`'s verifier message squeeze. -/
  hi : rem.length < roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) i

/-- `σ` sits strictly inside *some* round's verifier message squeeze. -/
def HasMidSqueezeChain (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (trΔ : TraceNabla T_H T_P StmtIn U) (σ : CanonicalSpongeState U) : Prop :=
  ∃ (i : pSpec.ChallengeIdx) (stmt : StmtIn)
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U)),
      IsMidSqueezeChain (δ := δ) trace trΔ i stmt rem σ

/-! ### Building the certificate by walking the squeeze

A pending key's chain is the squeeze start's chain extended by the forward steps to the key. -/

/-- Under `¬E`, a forward-first pair is the *only* Step 2(b) candidate at its output capacity:
membership comes from the cover, uniqueness from predecessor uniqueness. -/
theorem predecessorEntriesFwd_eq_singleton (hE : ¬ E trace)
    (hc : ForwardFirstCover trace trΔ) {σ τ : CanonicalSpongeState U}
    (hff : PermutationForwardFirst trace σ τ) :
    predecessorEntries (forwardIndexNabla trace trΔ) τ.capacitySegment = [(σ, τ)] :=
  (List.Sublist.eq_of_length_le
    (List.singleton_sublist.mpr
      ((mem_predecessorEntries_forwardIndex_iff_cover hc _ (σ, τ)).mpr ⟨hff, rfl⟩))
    (predecessorEntriesFwd_length_le_one_of_not_E trace trΔ hE _)).symm

/-- **One forward step extends the reconstructed chain.** Under `¬E`, if the scan from `σ` walks
`rem` and `(σ, τ)` is forward-first, then the scan from `τ` walks `(σ, τ) :: rem`. -/
theorem honestScanPrefixFwd_extend (hE : ¬ E trace) (hc : ForwardFirstCover trace trΔ)
    {stmt : StmtIn} {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {σ τ : CanonicalSpongeState U}
    (hchain : HonestScanPrefix (forwardIndexNabla trace trΔ) stmt rem σ)
    (hff : PermutationForwardFirst trace σ τ) :
    HonestScanPrefix (forwardIndexNabla trace trΔ) stmt ((σ, τ) :: rem) τ :=
  .step (predecessorEntriesFwd_eq_singleton hE hc hff)
    (no_self_loop_fwdFirst_of_not_E trace hE hff) hchain

/-- `σ` is reached from `σ₀` by `j` permutation steps, each recorded forward-first in the
trace. This is the shape the §5.4 squeeze produces: block `j` of a key's verifier message is the
answer of the forward query at the state block `j − 1` produced. -/
inductive SqueezeWalk (trace : QueryLog (duplexSpongeOracle StmtIn U)) :
    CanonicalSpongeState U → ℕ → CanonicalSpongeState U → Prop where
  /-- No step: the squeeze start itself. -/
  | refl (σ : CanonicalSpongeState U) : SqueezeWalk trace σ 0 σ
  /-- One more forward-first permutation step. -/
  | step {σ₀ σ τ : CanonicalSpongeState U} {j : ℕ} (hw : SqueezeWalk trace σ₀ j σ)
      (hff : PermutationForwardFirst trace σ τ) : SqueezeWalk trace σ₀ (j + 1) τ

/-- Walking `j` steps past a reconstructed chain lengthens it by exactly `j`. -/
theorem honestScanPrefixFwd_of_squeezeWalk (hE : ¬ E trace) (hc : ForwardFirstCover trace trΔ)
    {stmt : StmtIn} {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {σ₀ σ : CanonicalSpongeState U} {j : ℕ}
    (hchain : HonestScanPrefix (forwardIndexNabla trace trΔ) stmt rem σ₀)
    (hw : SqueezeWalk trace σ₀ j σ) :
    ∃ rem' : List (CanonicalSpongeState U × CanonicalSpongeState U),
      HonestScanPrefix (forwardIndexNabla trace trΔ) stmt rem' σ ∧
        rem'.length = rem.length + j := by
  induction hw with
  | refl => exact ⟨rem, hchain, rfl⟩
  | step _ hff ih =>
      obtain ⟨rem', hrem', hlen⟩ := ih
      exact ⟨_, honestScanPrefixFwd_extend hE hc hrem' hff, by simp [hlen]; omega⟩

end Certificate

/-! ## 2. The squeeze window, arithmetically

Round `i`'s verifier message squeeze makes `L_V(i)` permutation calls, one per rate block. -/

section Window

variable {n : ℕ} {pSpec : ProtocolSpec n} {U : Type} [SpongeUnit U] [SpongeSize U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : ℕ}

omit [SpongeUnit U] in
/-- **The squeeze window has exactly `L_V(i)` blocks.**  Round `i`'s squeeze starts at cursor `R`
(`walkPos_squeezeCursor_eq_rate`, where nondegeneracy enters) and squeezes `ℓ_V(i)` units, so it
crosses `⌈ℓ_V(i) / R⌉ = L_V(i)` block boundaries. -/
theorem roundSqueezeEndBlock_eq_add_Lvi (h : NondegenerateRounds pSpec)
    (i : pSpec.ChallengeIdx) :
    roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) i
      = roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i + pSpec.Lᵥᵢ (U := U) i := by
  have hk : verifierMessageSize i ≠ 0 := h.verifierMessageSize_ne_zero i
  have hcS := Backtrack.walkPos_squeezeCursor_eq_rate (U := U) (δ := δ) h i
  have hnum : (SpongeSize.R U) + verifierMessageSize i - 1 =
      verifierMessageSize i + (SpongeSize.R U) - 1 := by
    omega
  have hL : pSpec.Lᵥᵢ (U := U) i = (verifierMessageSize i + (SpongeSize.R U) - 1) /
    (SpongeSize.R U) :=
    numPermQueriesVerifierMessage_eq_div pSpec i
  rw [Backtrack.roundSqueezeEndBlock, Backtrack.roundEndBlock,
    Backtrack.walkPos_succ_verifierMessage (pSpec := pSpec) δ i.1 i.2,
    Backtrack.squeezeStepPos_fst_of_ne _ hk, hcS, hnum, hL]

omit [SpongeUnit U] in
/-- **The squeeze makes exactly `L_V(i)` permutation calls.** -/
theorem roundSqueezeCalls_eq_Lvi (h : NondegenerateRounds pSpec) (i : pSpec.ChallengeIdx) :
    roundSqueezeCalls (U := U) (pSpec := pSpec) (δ := δ) i = pSpec.Lᵥᵢ (U := U) i := by
  rw [Backtrack.roundSqueezeCalls, roundSqueezeEndBlock_eq_add_Lvi (δ := δ) h i]
  omega

omit [SpongeUnit U] in
/-- **The chain length of a pending cache key is a mid-squeeze length.** For
`1 ≤ j < roundSqueezeCalls i`, a chain with `exactFitBlocks i + j` input states has a block index
strictly inside round `i`'s squeeze window. -/
theorem pending_key_chain_length (h : NondegenerateRounds pSpec) {i : pSpec.ChallengeIdx}
    {j m : ℕ} (hj : 0 < j) (hjb : j < roundSqueezeCalls (U := U) (pSpec := pSpec) (δ := δ) i)
    (hm : m + 1 = exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) i + j) :
    roundEndBlock (U := U) (pSpec := pSpec) (δ := δ) i < m ∧
      m < roundSqueezeEndBlock (U := U) (pSpec := pSpec) (δ := δ) i := by
  have hlt := Backtrack.roundEndBlock_lt_roundSqueezeEndBlock
    (pSpec := pSpec) (U := U) (δ := δ) h i
  rw [Backtrack.exactFitBlocks] at hm
  rw [Backtrack.roundSqueezeCalls] at hjb
  omega

end Window

/-! ## 3. The core `noResult` theorem -/

section NoResult

variable {StmtIn : Type} [DecidableEq StmtIn] {U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq U] {n : ℕ} {pSpec : ProtocolSpec n}
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {trace : QueryLog (duplexSpongeOracle StmtIn U)}
  {trΔ : TraceNabla T_H T_P StmtIn U}

/-- The certificate from squeeze-offset data: chain length `exactFitBlocks i + j` with
`1 ≤ j < roundSqueezeCalls i`. -/
theorem IsMidSqueezeChain.of_squeezeOffset (h : NondegenerateRounds pSpec)
    {i : pSpec.ChallengeIdx} {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {σ : CanonicalSpongeState U} {j : ℕ}
    (hscan : HonestScanPrefix (forwardIndexNabla trace trΔ) stmt rem σ)
    (hj : 0 < j) (hjb : j < roundSqueezeCalls (U := U) (pSpec := pSpec) (δ := δ) i)
    (hlen : rem.length + 1 = exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) i + j) :
    IsMidSqueezeChain (δ := δ) trace trΔ i stmt rem σ :=
  ⟨hscan, (pending_key_chain_length (δ := δ) h hj hjb hlen).1,
    (pending_key_chain_length (δ := δ) h hj hjb hlen).2⟩

/-- **The core `noResult` theorem.** Under `¬E`, `backTrackFwd` from a state strictly inside a
verifier message squeeze returns `noResult` at every depth bound above `|trace|`: the scan cannot
fork, and no round's exact-fit block count matches the chain's length. -/
theorem backTrackFwd_eq_noResult_of_midSqueezeChain (hnd : NondegenerateRounds pSpec)
    (hE : ¬ E trace) (h_trΔ : trΔ.IsSubsetOfQueryLog trace)
    {i : pSpec.ChallengeIdx} {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {σ : CanonicalSpongeState U}
    (hchain : IsMidSqueezeChain (δ := δ) trace trΔ i stmt rem σ)
    {depthBound : ℕ} (hd : trace.length < depthBound) :
    backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ σ depthBound = .noResult := by
  rw [backTrackFwd_eq_backTrack_forwardIndexNabla]
  refine backTrack_eq_noResult_of_honestScanPrefix (δ := δ) (pSpec := pSpec) _ hchain.scan
    (lt_of_le_of_lt (honestScanPrefixFwd_length_le_of_not_E trace trΔ hE hchain.scan) hd)
    (honestScanPrefixFwd_fresh_of_not_E trace trΔ hE hchain.scan)
    (honestScanPrefixFwd_capacities_nodup_of_not_E trace trΔ hE hchain.scan) ?_
  exact Backtrack.hno_squeeze (δ := δ) hnd hchain.lo hchain.hi

/-- `backTrackFwd_eq_noResult_of_midSqueezeChain` at the existential certificate. -/
theorem backTrackFwd_eq_noResult_of_hasMidSqueezeChain (hnd : NondegenerateRounds pSpec)
    (hE : ¬ E trace) (h_trΔ : trΔ.IsSubsetOfQueryLog trace) {σ : CanonicalSpongeState U}
    (hchain : HasMidSqueezeChain (δ := δ) (pSpec := pSpec) trace trΔ σ)
    {depthBound : ℕ} (hd : trace.length < depthBound) :
    backTrackFwd (δ := δ) (pSpec := pSpec) trace trΔ h_trΔ σ depthBound = .noResult := by
  obtain ⟨_, _, _, hcert⟩ := hchain
  exact backTrackFwd_eq_noResult_of_midSqueezeChain hnd hE h_trΔ hcert hd

/-- **The certificate from a squeeze start plus a walk.** Under `¬E`, if the chain at `σ₀` has the
exact-fit length of round `i` and `σ` is `j` forward-first steps further, with
`1 ≤ j < roundSqueezeCalls i`, then `σ` sits strictly inside round `i`'s squeeze. -/
theorem hasMidSqueezeChain_of_squeezeWalk (hnd : NondegenerateRounds pSpec) (hE : ¬ E trace)
    (hc : ForwardFirstCover trace trΔ) {i : pSpec.ChallengeIdx} {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {σ₀ σ : CanonicalSpongeState U} {j : ℕ}
    (hstart : HonestScanPrefix (forwardIndexNabla trace trΔ) stmt rem σ₀)
    (hfit : rem.length + 1 = exactFitBlocks (U := U) (pSpec := pSpec) (δ := δ) i)
    (hw : SqueezeWalk trace σ₀ j σ) (hj : 0 < j)
    (hjb : j < roundSqueezeCalls (U := U) (pSpec := pSpec) (δ := δ) i) :
    HasMidSqueezeChain (δ := δ) (pSpec := pSpec) trace trΔ σ := by
  obtain ⟨rem', hrem', hlen⟩ := honestScanPrefixFwd_of_squeezeWalk hE hc hstart hw
  exact ⟨i, stmt, rem', IsMidSqueezeChain.of_squeezeOffset hnd hrem' hj hjb (by omega)⟩

end NoResult

/-! ## 4. The `noResult` theorem for the ghost -/

section Ghost

variable {StmtIn : Type} [DecidableEq StmtIn] {U : Type} [SpongeUnit U] [SpongeSize U]
  [VCVCompatible U] [DecidableEq U] {n : ℕ} {pSpec : ProtocolSpec n} [codec : Codec pSpec U]
  {δ : ℕ} {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- Every pending cache key of the ghost state sits strictly inside some round's verifier message
squeeze (`HasMidSqueezeChain`). -/
def GhostPendingChains (st : GhostDS StmtIn pSpec U δ T_H T_P) : Prop :=
  ∀ e ∈ st.pendingP,
    HasMidSqueezeChain (δ := δ) (pSpec := pSpec) st.trace st.trΔ e.stateIn

omit [DecidableEq StmtIn] [VCVCompatible U] [DecidableEq U] in
/-- A block index below the key's block count `blockCount κ = L_V(i)` is below the squeeze's
permutation-call count. -/
theorem squeezeCalls_of_blockCount (h : NondegenerateRounds pSpec)
    (κ : GKey StmtIn pSpec U δ) {j : ℕ}
    (hj : j < blockCount (U := U) (δ := δ) κ) :
    j < roundSqueezeCalls (U := U) (pSpec := pSpec) (δ := δ) κ.1 := by
  rw [roundSqueezeCalls_eq_Lvi (δ := δ) h κ.1]
  exact hj

omit [VCVCompatible U] in
/-- **The `noResult` theorem for `Hyb0Hyb1.GhostDS`.** Under `¬E` and `GhostPendingChains`,
`backTrackFwd` returns `noResult` at every pending cache key, so answering it from the cache first
agrees with running `BackTrack` first. -/
theorem ghost_backTrackFwd_noResult_of_pendingCacheKey (hnd : NondegenerateRounds pSpec)
    {st : GhostDS StmtIn pSpec U δ T_H T_P}
    (hE : ¬ E st.trace) (hchains : GhostPendingChains st)
    {σ : CanonicalSpongeState U}
    {tail : GhostTail StmtIn pSpec U δ}
    {rest : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))}
    (hpop : popGhostTailByInput st.pendingP σ = some (tail, rest)) :
    backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv σ (st.trace.length + 1)
      = .noResult := by
  obtain ⟨e, he, hkey, -⟩ := popGhostTailByInput_some_mem st.pendingP σ tail rest hpop
  exact backTrackFwd_eq_noResult_of_hasMidSqueezeChain hnd hE st.h_inv
    (hkey ▸ hchains e he) (Nat.lt_succ_self _)

end Ghost

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
