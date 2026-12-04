/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.QueryBounds
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Games
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.OracleComp.QueryTracking.QueryBound
public import VCVio.EvalDist.FiniteSupport
public import VCVio.OracleComp.Coercions.SubSpec.Routing
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.OracleComp.Constructions.SampleableType

/-!
# Bounds and query accounting for [CO25, Claim 5.24]

Arithmetic, freshness, and verifier-query bounds used by the `Hyb₃`/`Hyb₄` reduction.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

open scoped NNReal ENNReal

namespace DuplexSpongeFS.KeyLemma

/-! ## 1. Tail-sum arithmetic for Claim 5.24

Index conventions from the proof of [CO25, Claim 5.24]: the combined experiment makes
`a := tₕ + tₚ + tₚᵢ` prover-phase queries and the verifier phase contributes `L + 1` further
queries at indices `j = a + 1, …, a + L + 1` (one hash query, then at most `L`
permutation queries).  The per-index bad-event bound from the proof of [CO25, Lemma 5.8] is
`(2(j−1) + (2j−1) + (2j−1) + (j−1)) / |Σ|^c = (7j−5) / |Σ|^c`. -/

/-! ## 4. Freshness groundwork for the Claim 5.24 tail bounds

Sampling-level machinery for the per-index bad-event bounds: the §5.4 fresh-sample branches
draw capacity segments / permutation states as `m`-fold iterated unit samples (`d2sSampleVector`,
built head-sample-first, push-last), and every per-index freshness bound reduces to
"a uniformly sampled `Vector U m` avoids a trace-derived finite set except with probability
`|S| / |Σ|^m`".  Backtrack-window-dependent *counting* of those sets is deliberately left to
the (post-`fix/hyb-defs`) successor; everything here is fix-invariant. -/

section Freshness

variable {α : Type}

/-- `Fintype.card (Vector α m) = (Fintype.card α)^m` (the root `Array`-backed `Vector`). -/
lemma card_rootVector (α : Type) [Fintype α] (m : ℕ) :
    Fintype.card (Vector α m) = Fintype.card α ^ m := by
  rw [Fintype.card_congr (Equiv.rootVectorEquivFin (α := α) (n := m))]
  simp

/-- A uniform sample from a finite sampleable type lands in a finite set `S` with probability
exactly `|S| / |α|`. -/
lemma prEvent_uniformSample_mem (S : Finset α) [SampleableType α] [Fintype α] :
    Pr{let x ← ($ᵗ α : ProbComp α)}[x ∈ S] = (S.card : ℝ≥0∞) / Fintype.card α := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  congr 2
  simp

/-- **Collision/freshness bound**: a uniformly sampled `Vector α m` (e.g. a fresh capacity
segment `s_C ← 𝒰(Σ^c)` for `m = c`, or a fresh state `s ← 𝒰(Σ^{r+c})` for `m = r + c`)
hits a given finite set `S` with probability exactly `|S| / |α|^m`. -/
lemma prEvent_uniformSample_vector_mem [SampleableType α] [Fintype α]
    (m : ℕ) (S : Finset (Vector α m)) :
    Pr{let x ← ($ᵗ (Vector α m) : ProbComp _)}[x ∈ S]
      = (S.card : ℝ≥0∞) / (Fintype.card α ^ m) := by
  rw [prEvent_uniformSample_mem, card_rootVector]
  push_cast
  rfl

end Freshness

/-! ## 5. Duplex query-count groundwork (parametric route for finding F4)

The Lean `DuplexSponge.absorb`/`squeeze` are **lazily buffered**: a permutation query fires
only when the rate position sits at `R` with another unit to process, and consecutive absorbs
share rate blocks across call boundaries (the salt and the first message absorb into the same
blocks; each squeeze resets `absorbPos`).  Hence the verifier's true permutation count
is a boundary-crossing count, NOT the paper's per-message padded `Lδ + L` — but it is bounded
by it.  These lemmas give the *exact* per-operation counts, from which the successor derives
the `V_q ≤ 1 + Lδ + L`-style verifier bound (the tail bounds stay parametric in the actual
count `V_q`). -/

/-! The lazy-duplex query counts (`duplexOpQueryCount` and the exact `absorb`/`squeeze` bounds)
live in `DuplexSponge.QueryBounds`; they are re-exported here under `KeyLemma`. -/
export DuplexSponge (duplexOpQueryCount duplexOpQueryCount_zero duplexOpQueryCount_eq_div
  duplexOpQueryCount_le_ceilDiv isTotalQueryBound_absorb isTotalQueryBound_squeeze)

section DuplexQueryCount

open OracleComp

/-- Bridge between ArkLib's rational-ceiling block counts (`numSaltBlocks`,
`numPermQueriesProverMessage`, `numPermQueriesVerifierMessage` — all `Nat.ceil ((len : ℚ) / R)`) and
the `(len + R − 1) / R` form produced by the duplex query-count lemmas: they agree. -/
lemma natCeil_ratCast_div_eq (a b : ℕ) (hb : 0 < b) :
    ⌈((a : ℚ) / b)⌉₊ = (a + b - 1) / b := by
  apply eq_of_forall_ge_iff
  intro n
  rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hb),
    Nat.div_le_iff_le_mul_add_pred hb]
  norm_cast
  simp only [Nat.mul_comm]
  omega

end DuplexQueryCount

/-! ## 6. Verifier query-count assembly (`V_q ≤ 1 + L_δ + L`)

Per-slot query bounds for the narrow §5.8 DSFS verifier surface
`oSpec + duplexSpongeForwardOracle StmtIn U`, combining §5's exact per-operation duplex
counts with the `liftComp` transfer lemmas of `ArkLib.ToVCVio…QueryBound`:

* `deriveTranscriptDSFSAux` (the per-round absorb/squeeze walk) makes at most
  `transcriptPermBound (U := U) pSpec i` permutation queries and no hash queries;
* `deriveTranscriptDSFS` makes at most `L_totalRateBlocks (U := U) δ pSpec`
  permutation queries (salt blocks + `transcriptPermBound … (Fin.last n) = L`) and
  exactly the one `DuplexSponge.start` hash query.

These are the concrete `V_q` facts for the salt-inclusive verifier budget `L' = L_δ + L`.
The complete-execution estimates also charge the inherited prover trace. -/

section VerifierQueryCount

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U]
  [codec : Codec pSpec U]

/-- `DuplexSponge.start` makes exactly one (hash) query. -/
lemma isTotalQueryBound_start {α : Type} (a : α) :
    IsTotalQueryBound
      (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) a) 1 := by
  rw [DuplexSponge.start]
  exact isTotalQueryBound_query_bind_iff.mpr ⟨one_pos, fun u => trivial⟩

/-- Hash-slot queries of the narrow §5.8 verifier surface
`oSpec + duplexSpongeForwardOracle StmtIn U`. -/
def isDSFSVHashQuery :
    (oSpec + duplexSpongeForwardOracle StmtIn U).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

/-- Permutation-slot queries of the narrow §5.8 verifier surface. -/
def isDSFSVPermQuery :
    (oSpec + duplexSpongeForwardOracle StmtIn U).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

instance : DecidablePred (isDSFSVHashQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :=
  fun q => match q with
  | .inl _ => .isFalse fun h => h
  | .inr (.inl _) => .isTrue trivial
  | .inr (.inr _) => .isFalse fun h => h

instance : DecidablePred (isDSFSVPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) :=
  fun q => match q with
  | .inl _ => .isFalse fun h => h
  | .inr (.inl _) => .isFalse fun h => h
  | .inr (.inr _) => .isTrue trivial

/-- Rate blocks contributed by round `j`: `L_P(j)` for a prover-message round, `L_V(j)` for a
verifier message round. -/
def roundBlocks (pSpec : ProtocolSpec n) [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec]
    (j : Fin n) : ℕ :=
  match hDir : pSpec.dir j with
  | .P_to_V => numPermQueriesProverMessage (U := U) (pSpec := pSpec) ⟨j, hDir⟩
  | .V_to_P => numPermQueriesVerifierMessage (U := U) (pSpec := pSpec) ⟨j, hDir⟩

omit [SpongeUnit U] in
lemma roundBlocks_proverMessage {j : Fin n} (h : pSpec.dir j = .P_to_V) :
    roundBlocks (U := U) pSpec j = numPermQueriesProverMessage (U := U) (pSpec := pSpec) ⟨j,
      h⟩ := by
  unfold roundBlocks
  split
  · rfl
  · next hDir => exact absurd (h.symm.trans hDir) (by simp)

omit [SpongeUnit U] in
lemma roundBlocks_verifierMessage {j : Fin n} (h : pSpec.dir j = .V_to_P) :
    roundBlocks (U := U) pSpec j = numPermQueriesVerifierMessage (U := U) (pSpec := pSpec) ⟨j,
      h⟩ := by
  unfold roundBlocks
  split
  · next hDir => exact absurd (h.symm.trans hDir) (by simp)
  · rfl

/-- Partial sum of `roundBlocks` over the rounds strictly before `i` — the number of
permutation queries of `deriveTranscriptDSFSAux … i`. -/
def transcriptPermBound (pSpec : ProtocolSpec n) [HasProverMessageSize pSpec]
    [HasVerifierMessageSize pSpec] (i : Fin (n + 1)) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.castSucc < i), roundBlocks (U := U) pSpec j

omit [SpongeUnit U] in
@[simp]
lemma transcriptPermBound_zero :
    transcriptPermBound (U := U) pSpec 0 = 0 := by
  simp [transcriptPermBound]

omit [SpongeUnit U] in
lemma transcriptPermBound_succ (i : Fin n) :
    transcriptPermBound (U := U) pSpec i.succ
      = transcriptPermBound (U := U) pSpec i.castSucc + roundBlocks (U := U) pSpec i := by
  unfold transcriptPermBound
  have hset : Finset.univ.filter (fun j : Fin n => j.castSucc < i.succ)
      = insert i (Finset.univ.filter (fun j : Fin n => j.castSucc < i.castSucc)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
      Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
    simp only [le_iff_lt_or_eq, or_comm]
  rw [hset, Finset.sum_insert (by simp), Nat.add_comm]

omit [SpongeUnit U] in
/-- The full-transcript block count is exactly the paper's `L = L_P + L_V`
(`pSpec.totalNumPermQueries`). -/
lemma transcriptPermBound_last :
    transcriptPermBound (U := U) pSpec (Fin.last n) = pSpec.totalNumPermQueries (U := U) := by
  unfold transcriptPermBound
  have huniv : Finset.univ.filter (fun j : Fin n => j.castSucc < Fin.last n)
      = Finset.univ := by
    ext j
    simp [Fin.castSucc_lt_last]
  rw [huniv, ProtocolSpec.totalNumPermQueries, ProtocolSpec.totalNumPermQueriesProverMessage,
    ProtocolSpec.totalNumPermQueriesVerifierMessage,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n => pSpec.dir j = .P_to_V) (roundBlocks (U := U) pSpec)]
  congr 1
  · rw [Finset.sum_subtype (p := fun j : Fin n => pSpec.dir j = .P_to_V)
      (Finset.univ.filter (fun j : Fin n => pSpec.dir j = .P_to_V))
      (by simp) (roundBlocks (U := U) pSpec)]
    exact Finset.sum_congr rfl fun i _ => roundBlocks_proverMessage i.2
  · have hfilter : Finset.univ.filter (fun j : Fin n => ¬ pSpec.dir j = .P_to_V)
        = Finset.univ.filter (fun j : Fin n => pSpec.dir j = .V_to_P) := by
      apply Finset.filter_congr
      intro j _
      cases h : pSpec.dir j <;> simp
    rw [hfilter,
      Finset.sum_subtype (p := fun j : Fin n => pSpec.dir j = .V_to_P)
        (Finset.univ.filter (fun j : Fin n => pSpec.dir j = .V_to_P))
        (by simp) (roundBlocks (U := U) pSpec)]
    exact Finset.sum_congr rfl fun i _ => roundBlocks_verifierMessage i.2

omit [SpongeUnit U] in
/-- The two-layer `liftM` used by `deriveTranscriptDSFSAux` is a composite of `liftComp`s.
(Note the slots here are unambiguous: the narrow spec has no inverse-permutation slot.) -/
lemma liftM_fwdPerm_eq_liftComp {α : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    (liftM oa : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α)
      = liftComp
          (liftComp oa (oSpec + forwardPermutationOracle (CanonicalSpongeState U)))
          (oSpec + duplexSpongeForwardOracle StmtIn U) := by
  change liftComp (liftComp oa (duplexSpongeForwardOracle StmtIn U))
    (oSpec + duplexSpongeForwardOracle StmtIn U) = _
  rw [liftComp_liftComp (spec₁ := forwardPermutationOracle (CanonicalSpongeState U))
      (spec₂ := duplexSpongeForwardOracle StmtIn U)
      (spec₃ := oSpec + duplexSpongeForwardOracle StmtIn U) (i₁₃ := inferInstance)
      (fun _ => rfl) oa,
    liftComp_liftComp (spec₁ := forwardPermutationOracle (CanonicalSpongeState U))
      (spec₂ := oSpec + forwardPermutationOracle (CanonicalSpongeState U))
      (spec₃ := oSpec + duplexSpongeForwardOracle StmtIn U) (i₁₃ := inferInstance)
      (fun _ => rfl) oa]

omit [SpongeUnit U] in
/-- Any total query bound of a bare permutation computation becomes an
any-predicate bound after lifting to the narrow verifier surface. -/
lemma isQueryBoundP_liftM_fwdPerm {α : Type} {p : _ → Prop} [DecidablePred p]
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) {k : ℕ}
    (h : IsTotalQueryBound oa k) :
    IsQueryBoundP
      (liftM oa : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α) p k := by
  rw [liftM_fwdPerm_eq_liftComp]
  exact isQueryBoundP_liftComp_of_isTotalQueryBound h.liftComp'

omit [SpongeUnit U] in
/-- A lifted permutation computation makes **no** hash-slot queries. -/
lemma isQueryBoundP_liftM_fwdPerm_hash {α : Type}
    (oa : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    IsQueryBoundP
      (liftM oa : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α)
      (isDSFSVHashQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) 0 := by
  rw [liftM_fwdPerm_eq_liftComp]
  refine isQueryBoundP_liftComp_of_forall_not (fun t => ?_) _
  rcases t with i | c
  · exact fun h => h
  · exact fun h => h

/-- Permutation query count of the transcript-derivation walk: the rounds up to `i`
make at most `transcriptPermBound (U := U) pSpec i` permutation queries. -/
lemma isQueryBoundP_deriveTranscriptDSFSAux_perm
    (sponge : CanonicalDuplexSponge U) (messages : pSpec.Messages) (i : Fin (n + 1)) :
    IsQueryBoundP
      (ProtocolSpec.Messages.deriveTranscriptDSFSAux
        (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn) (U := U) sponge messages i)
      (isDSFSVPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
      (transcriptPermBound (U := U) pSpec i) := by
  induction i using Fin.induction with
  | zero =>
      rw [ProtocolSpec.Messages.deriveTranscriptDSFSAux]
      simp only [Fin.induction_zero]
      simp
  | succ i ihi =>
      rw [ProtocolSpec.Messages.deriveTranscriptDSFSAux]
      simp only [Fin.induction_succ]
      rw [← ProtocolSpec.Messages.deriveTranscriptDSFSAux, transcriptPermBound_succ]
      refine isQueryBoundP_bind ihi (fun x _ => ?_)
      obtain ⟨curSponge, prevTranscript⟩ := x
      split
      · next hDir =>
          -- verifier message round: squeeze `verifierMessageSize` units
          rw [roundBlocks_verifierMessage hDir]
          refine (isQueryBoundP_bind
            (isQueryBoundP_liftM_fwdPerm _ ((isTotalQueryBound_squeeze _ _).mono ?_))
            (fun y _ => by simp)).mono (le_of_eq (Nat.add_zero _))
          rw [numPermQueriesVerifierMessage,
            natCeil_ratCast_div_eq _ _ (Nat.pos_of_ne_zero (NeZero.ne (SpongeSize.R U)))]
          exact duplexOpQueryCount_le_ceilDiv _ _ _ (Fin.is_le _)
      · next hDir =>
          -- prover-message round: absorb `proverMessageSize` units
          rw [roundBlocks_proverMessage hDir]
          refine (isQueryBoundP_bind
            (isQueryBoundP_liftM_fwdPerm _ ((isTotalQueryBound_absorb _ _).mono ?_))
            (fun y _ => by simp)).mono (le_of_eq (Nat.add_zero _))
          rw [numPermQueriesProverMessage,
            natCeil_ratCast_div_eq _ _ (Nat.pos_of_ne_zero (NeZero.ne (SpongeSize.R U)))]
          simpa using duplexOpQueryCount_le_ceilDiv (SpongeSize.R U) _ _ (Fin.is_le _)

/-- Hash-slot query count of the transcript-derivation walk: zero (all its queries are
lifted permutation queries). -/
lemma isQueryBoundP_deriveTranscriptDSFSAux_hash
    (sponge : CanonicalDuplexSponge U) (messages : pSpec.Messages) (i : Fin (n + 1)) :
    IsQueryBoundP
      (ProtocolSpec.Messages.deriveTranscriptDSFSAux
        (pSpec := pSpec) (oSpec := oSpec) (StmtIn := StmtIn) (U := U) sponge messages i)
      (isDSFSVHashQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) 0 := by
  induction i using Fin.induction with
  | zero =>
      rw [ProtocolSpec.Messages.deriveTranscriptDSFSAux]
      simp only [Fin.induction_zero]
      simp
  | succ i ihi =>
      rw [ProtocolSpec.Messages.deriveTranscriptDSFSAux]
      simp only [Fin.induction_succ]
      rw [← ProtocolSpec.Messages.deriveTranscriptDSFSAux]
      refine (isQueryBoundP_bind (m := 0) ihi (fun x _ => ?_)).mono (Nat.le_refl _)
      obtain ⟨curSponge, prevTranscript⟩ := x
      split
      · exact (isQueryBoundP_bind (m := 0) (isQueryBoundP_liftM_fwdPerm_hash _)
          (fun y _ => by simp)).mono (Nat.le_refl _)
      · exact (isQueryBoundP_bind (m := 0) (isQueryBoundP_liftM_fwdPerm_hash _)
          (fun y _ => by simp)).mono (Nat.le_refl _)

omit [SpongeUnit U] in
/-- The `liftM` used for `DuplexSponge.start` in `deriveTranscriptDSFS` is a composite
of `liftComp`s. -/
lemma liftM_hashStart_eq_liftComp {α : Type}
    (oa : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) α) :
    (liftM oa : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α)
      = liftComp
          (liftComp oa (oSpec + (StmtIn →ₒ Vector U (SpongeSize.C U))))
          (oSpec + duplexSpongeForwardOracle StmtIn U) := by
  change liftComp (liftComp oa (duplexSpongeForwardOracle StmtIn U))
    (oSpec + duplexSpongeForwardOracle StmtIn U) = _
  rw [liftComp_liftComp (spec₁ := StmtIn →ₒ Vector U (SpongeSize.C U))
      (spec₂ := duplexSpongeForwardOracle StmtIn U)
      (spec₃ := oSpec + duplexSpongeForwardOracle StmtIn U) (i₁₃ := inferInstance)
      (fun _ => rfl) oa,
    liftComp_liftComp (spec₁ := StmtIn →ₒ Vector U (SpongeSize.C U))
      (spec₂ := oSpec + (StmtIn →ₒ Vector U (SpongeSize.C U)))
      (spec₃ := oSpec + duplexSpongeForwardOracle StmtIn U) (i₁₃ := inferInstance)
      (fun _ => rfl) oa]

omit [SpongeUnit U] in
/-- A lifted hash computation makes no permutation-slot queries. -/
lemma isQueryBoundP_liftM_hashStart_perm {α : Type}
    (oa : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) α) :
    IsQueryBoundP
      (liftM oa : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α)
      (isDSFSVPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) 0 := by
  rw [liftM_hashStart_eq_liftComp]
  refine isQueryBoundP_liftComp_of_forall_not (fun t => ?_) _
  rcases t with i | s
  · exact fun h => h
  · exact fun h => h

omit [SpongeUnit U] in
/-- Any total query bound of a bare hash computation transfers through the lift. -/
lemma isQueryBoundP_liftM_hashStart {α : Type} {p : _ → Prop} [DecidablePred p]
    (oa : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) α) {k : ℕ}
    (h : IsTotalQueryBound oa k) :
    IsQueryBoundP
      (liftM oa : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α) p k := by
  rw [liftM_hashStart_eq_liftComp]
  exact isQueryBoundP_liftComp_of_isTotalQueryBound h.liftComp'

/-- **permutation query count of the salted transcript derivation**: at most
`L_δ + L_P + L_V = L_totalRateBlocks (U := U) δ pSpec` (the paper's `L`) — the B2b-adjudicated
  `L'`. -/
lemma isQueryBoundP_deriveTranscriptDSFS_perm {δ : ℕ}
    (stmtIn : StmtIn) (salt : Vector U δ) (messages : pSpec.Messages) :
    IsQueryBoundP
      (ProtocolSpec.Messages.deriveTranscriptDSFS
        (pSpec := pSpec) (oSpec := oSpec) (U := U) stmtIn salt messages)
      (isDSFSVPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))
      (L_totalRateBlocks (U := U) δ pSpec) := by
  rw [ProtocolSpec.Messages.deriveTranscriptDSFS]
  rw [show L_totalRateBlocks (U := U) δ pSpec
    = 0 + (L_totalRateBlocks (U := U) δ pSpec) from (Nat.zero_add _).symm]
  refine isQueryBoundP_bind (isQueryBoundP_liftM_hashStart_perm _) (fun sponge0 _ => ?_)
  refine isQueryBoundP_bind (isQueryBoundP_liftM_fwdPerm _
    ((isTotalQueryBound_absorb _ _).mono ?_)) (fun sponge _ => ?_)
  · rw [numSaltBlocks,
      natCeil_ratCast_div_eq _ _ (Nat.pos_of_ne_zero (NeZero.ne (SpongeSize.R U)))]
    simpa using duplexOpQueryCount_le_ceilDiv (SpongeSize.R U) _ _ (Fin.is_le _)
  · rw [← transcriptPermBound_last (U := U) (pSpec := pSpec)]
    exact isQueryBoundP_deriveTranscriptDSFSAux_perm _ _ _

/-- **Hash query count of the salted transcript derivation**: exactly the one
`DuplexSponge.start` query. -/
lemma isQueryBoundP_deriveTranscriptDSFS_hash {δ : ℕ}
    (stmtIn : StmtIn) (salt : Vector U δ) (messages : pSpec.Messages) :
    IsQueryBoundP
      (ProtocolSpec.Messages.deriveTranscriptDSFS
        (pSpec := pSpec) (oSpec := oSpec) (U := U) stmtIn salt messages)
      (isDSFSVHashQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) 1 := by
  rw [ProtocolSpec.Messages.deriveTranscriptDSFS]
  rw [show (1 : ℕ) = 1 + (0 + 0) from rfl]
  refine isQueryBoundP_bind
    (isQueryBoundP_liftM_hashStart _ (isTotalQueryBound_start _)) (fun sponge0 _ => ?_)
  refine isQueryBoundP_bind (isQueryBoundP_liftM_fwdPerm_hash _) (fun sponge _ => ?_)
  exact isQueryBoundP_deriveTranscriptDSFSAux_hash _ _ _

end VerifierQueryCount

end DuplexSpongeFS.KeyLemma
