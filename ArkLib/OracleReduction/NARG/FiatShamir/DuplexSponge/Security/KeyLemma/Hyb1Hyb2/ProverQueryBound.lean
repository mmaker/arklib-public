/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.LazySampling

/-!
# Verifier message-slot query counting for the §5.8 hybrid games ([CO25, Claim 5.22], step (C))

The Claim 5.22 accounting charges one codec-bias `ε` per **verifier message-slot query** of the
compiled game, with the prover phase capped by the malicious argument prover's permutation
budget `tₚ` (paper `θ★`): [CO25, §5.4] emits a `gᵢ`-query only at Item 4(e)i, i.e. only while
handling a permutation query, and each `gᵢ`-query costs exactly one verifier message-slot
query under the per-hybrid `gImpl` realizations.

This file transfers the malicious argument prover's `IsProverQueryBound` permutation budget
through the full `d2fRaw` compilation pipeline:

* `isVerifierMessageQuery` / `isVerifierMessageQueryNarrow` — verifier message-slot predicates on
  the wide (`oSpec + D2SVerifierMessagePlusUnitOracle verifierMessageSpec`) and narrow
  (`D2SVerifierMessagePlusUnitOracle verifierMessageSpec`) specs.
* `isQueryBoundP_verifierMessageNarrow_run_d2sQueryImpl` — one compiled `D2SQuery` step makes at
  most one verifier message-slot query, only on permutation queries (via
  `isQueryBoundP_gSpec_run_d2sQueryStep` and a per-call bound on `gImpl`).
* `isQueryBoundP_verifierMessage_run_d2fOuterImpl` — the same at the wide outer spec (ambient
  `oSpec` queries pass through with zero verifier message-slot cost).
* `isQueryBoundP_verifierMessage_run_d2fRaw` / `isQueryBoundP_verifierMessage_proverPhase` — the
  phase form consumed by the Claim 5.22 phase-split: a `tₚ`-permutation-bounded prover
  compiles to a `tₚ`-verifier message-slot-bounded (logged) prover phase.
* `isQueryBoundP_verifierMessageNarrow_run_hyb1GImpl` — the `Hyb₁` `gᵢ`-realization makes exactly
  one verifier message-slot query per call.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open OracleComp.UniformPreimage DuplexSpongeFS.ProverTransform
open DuplexSpongeFS.TraceTransform DuplexSpongeFS.DSTraceStorage

namespace DuplexSpongeFS.KeyLemma

noncomputable section



section Transfer

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U]
  [codec : Codec pSpec U]
  {δ : Nat}
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)]
  {κ : Type} {verifierMessageSpec : OracleSpec κ} {M : Type}

/-- One compiled `D2SQuery` step makes at most one verifier message-slot query, and only on a
permutation query: the §5.4 branch tree emits at most one `gSpec` query
(`isQueryBoundP_gSpec_run_d2sQueryStep`), each `gSpec` query costs at most one
verifier message-slot query under `gImpl` (`hg`), and the auxiliary slots pass through for free. -/
theorem isQueryBoundP_verifierMessageNarrow_run_d2sQueryImpl
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (hg : ∀ (gq : (gSpec (U := U) StmtIn pSpec δ).Domain) (m : M),
      IsQueryBoundP (((gImpl gq).run m).run)
        (isVerifierMessageQueryNarrow (U := U) (verifierMessageSpec := verifierMessageSpec)) 1)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : D2SQueryState StmtIn pSpec U δ T_H T_P)
    (m : M) :
    IsQueryBoundP
      (((d2sQueryImpl (δ := δ) (T_H := T_H) (T_P := T_P)
            (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
            (gImpl := gImpl)
            (auxImpl := ⟨fun aux =>
              query (spec := D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
                (Sum.inr aux)⟩) q).run st).run m).run
      (isVerifierMessageQueryNarrow (U := U) (verifierMessageSpec := verifierMessageSpec))
      (if isDSForwardPermQuery (StmtIn := StmtIn) (U := U) q then 1 else 0) := by
  classical
  rw [d2sQueryImpl_run_map]
  apply (isQueryBoundP_map_iff _ _ _).mpr
  refine IsQueryBoundP.simulateQ_run_optionT_of_step
    (isQueryBoundP_gSpec_run_d2sQueryStep (δ := δ) (T_H := T_H) (T_P := T_P)
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q st) (fun t m' => ?_) m
  rcases t with gq | aux
  · exact hg gq m'
  · simp

variable [instPerm : DecidablePred
  (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U))]

/-- Per-step verifier message-slot count of the wide `d2fOuterImpl` handler: ambient `oSpec`
queries pass through with zero verifier message-slot cost; duplex-sponge queries cost at most one
verifier message-slot query, only on the permutation slot. -/
theorem isQueryBoundP_verifierMessage_run_d2fOuterImpl
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (hg : ∀ (gq : (gSpec (U := U) StmtIn pSpec δ).Domain) (m : M),
      IsQueryBoundP (((gImpl gq).run m).run)
        (isVerifierMessageQueryNarrow (U := U) (verifierMessageSpec := verifierMessageSpec)) 1)
    (t : (oSpec + duplexSpongeOracle StmtIn U).Domain)
    (s₁ : D2SQueryState StmtIn pSpec U δ T_H T_P)
    (s₂ : M) :
    IsQueryBoundP
      ((((d2fOuterImpl (T_H := T_H) (T_P := T_P) (oSpec := oSpec) gImpl t).run s₁).run
        s₂).run)
      (isVerifierMessageQuery (oSpec := oSpec) (U := U)
        (verifierMessageSpec := verifierMessageSpec))
      (if isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U) t
        then 1 else 0) := by
  classical
  rcases t with i | q
  · -- ambient slot: a single wide query at `.inl i`, no verifier message-slot cost
    have hni : ¬ isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
      (Sum.inl i) := fun h => h
    simp only [hni, ↓reduceIte]
    refine (show IsQueryBoundP
      ((liftM (show OracleComp
          (oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
          ((oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec).Range
            (Sum.inl i)) from
        query (spec := oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
          (Sum.inl i)) : OracleComp _ _) >>= fun u => pure (some ((u, s₁), s₂)))
      (isVerifierMessageQuery (oSpec := oSpec) (U := U)
        (verifierMessageSpec := verifierMessageSpec)) 0
      from ?_)
    exact (isQueryBoundP_bind (n := 0) (m := 0)
      (isQueryBoundP_liftM_query' _ fun h => (h : False).elim)
      fun u _ => isQueryBoundP_pure _ _ _).mono (le_of_eq (Nat.add_zero _))
  · -- duplex-sponge slot: the lifted narrow compiled step
    have hnarrow := isQueryBoundP_verifierMessageNarrow_run_d2sQueryImpl
      (T_H := T_H) (T_P := T_P) gImpl hg q s₁ s₂
    have hlift := IsQueryBoundP.liftComp_of_iff
      (spec₂ := oSpec + D2SVerifierMessagePlusUnitOracle (U := U) verifierMessageSpec)
      (p₂ := isVerifierMessageQuery (oSpec := oSpec) (U := U)
        (verifierMessageSpec := verifierMessageSpec))
      (fun t => by rcases t with c | a <;> exact Iff.rfl) hnarrow
    have hbudget :
        (if isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U) (Sum.inr q)
          then (1 : ℕ) else 0)
          = (if isDSForwardPermQuery (StmtIn := StmtIn) (U := U) q then 1 else 0) := by
      rcases q with s | s | s <;> simp [isProverPermQuery, isDSForwardPermQuery]
    rw [hbudget]
    exact hlift

/-- An inherited oracle-wrapper state does not increase the per-forward-query verifier message cost.
This counts all verifier message requests, without assuming one request per protocol round. -/
theorem isQueryBoundP_verifierMessage_run_inherited
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (hg : ∀ (gq : (gSpec (U := U) StmtIn pSpec δ).Domain) (m : M),
      IsQueryBoundP (((gImpl gq).run m).run)
        (isVerifierMessageQueryNarrow (U := U) (verifierMessageSpec := verifierMessageSpec)) 1)
    {α : Type} (comp : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    {tq : ℕ} (hcomp : IsQueryBoundP comp
      (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) tq)
    (state : D2SQueryState StmtIn pSpec U δ T_H T_P) (memo : M) :
    IsQueryBoundP
      ((((simulateQ (d2fOuterImpl (T_H := T_H) (T_P := T_P) (oSpec := oSpec) gImpl)
        comp).run state).run memo).run)
      (isVerifierMessageQuery (oSpec := oSpec) (U := U)
        (verifierMessageSpec := verifierMessageSpec)) tq := by
  exact IsQueryBoundP.simulateQ_run_run_optionT_of_step hcomp
    (fun t s₁ s₂ => isQueryBoundP_verifierMessage_run_d2fOuterImpl
      (T_H := T_H) (T_P := T_P) gImpl hg t s₁ s₂) state memo

/-- **Verifier message-slot budget of the compiled `d2fRaw` pipeline** ([CO25, Lemma 5.1] `θ★`
accounting): a computation making at most `tq` permutation queries compiles, under
any `gImpl` making at most one verifier message-slot query per call, to a computation making at
most `tq` verifier message-slot queries — at every initial memo state. -/
theorem isQueryBoundP_verifierMessage_run_d2fRaw
    [Inhabited M]
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (hg : ∀ (gq : (gSpec (U := U) StmtIn pSpec δ).Domain) (m : M),
      IsQueryBoundP (((gImpl gq).run m).run)
        (isVerifierMessageQueryNarrow (U := U) (verifierMessageSpec := verifierMessageSpec)) 1)
    {α : Type}
    (comp : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) {tq : ℕ}
    (hcomp : IsQueryBoundP comp
      (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) tq)
    (initM : M) :
    IsQueryBoundP
      ((d2fRaw (δ := δ) (T_H := T_H) (T_P := T_P)
        (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
        gImpl comp initM).run)
      (isVerifierMessageQuery (oSpec := oSpec) (U := U)
        (verifierMessageSpec := verifierMessageSpec)) tq := by
  unfold d2fRaw
  exact isQueryBoundP_verifierMessage_run_inherited gImpl hg comp hcomp default initM

/-- **Verifier message-slot budget of the logged prover phase** — the form consumed by the
Claim 5.22 phase-split: the `hybridGame` prover phase of a `tₚ`-permutation-bounded
malicious argument prover makes at most `tₚ` verifier message-slot queries. -/
theorem isQueryBoundP_verifierMessage_proverPhase
    [Inhabited M]
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) verifierMessageSpec M)
    (hg : ∀ (gq : (gSpec (U := U) StmtIn pSpec δ).Domain) (m : M),
      IsQueryBoundP (((gImpl gq).run m).run)
        (isVerifierMessageQueryNarrow (U := U) (verifierMessageSpec := verifierMessageSpec)) 1)
    {α : Type}
    (comp : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) {tq : ℕ}
    (hcomp : IsQueryBoundP comp
      (isProverPermQuery (oSpec := oSpec) (StmtIn := StmtIn) (U := U)) tq)
    (initM : M) :
    IsQueryBoundP
      ((simulateQ loggingOracle
        ((d2fRaw (δ := δ) (T_H := T_H) (T_P := T_P)
          (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          gImpl comp initM).run)).run)
      (isVerifierMessageQuery (oSpec := oSpec) (U := U)
        (verifierMessageSpec := verifierMessageSpec)) tq :=
  -- `isQueryBoundP_run_simulateQ_loggingOracle_iff` carries a spurious `[IsUniformSpec _]`
  -- hypothesis (unavailable for the abstract `oSpec`); inline its proof instead.
  (isQueryBoundP_iff_of_map_eq (loggingOracle.fst_map_run_simulateQ _)).mpr
    (isQueryBoundP_verifierMessage_run_d2fRaw (T_H := T_H) (T_P := T_P) gImpl hg comp hcomp initM)

end Transfer

section Hyb1Leaf

variable {n : ℕ} {pSpec : ProtocolSpec n}
  {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U]
  [codec : Codec pSpec U]
  {δ : Nat}

omit [SpongeSize U] in
/-- The `Hyb₁` `gᵢ`-realization makes exactly one verifier message-slot query per call: each
`gSpec` query is forwarded verbatim into the verifier message slot. -/
lemma isQueryBoundP_verifierMessageNarrow_run_hyb1GImpl
    (q : (gSpec (U := U) StmtIn pSpec δ).Domain) (m : PUnit) :
    IsQueryBoundP
      (((hyb1GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ) q).run m).run)
      (isVerifierMessageQueryNarrow (U := U)
        (verifierMessageSpec := gSpec (U := U) StmtIn pSpec δ)) 1 := by
  unfold hyb1GImpl
  refine (show IsQueryBoundP
    ((liftM (show OracleComp
        (D2SVerifierMessagePlusUnitOracle (U := U) (gSpec (U := U) StmtIn pSpec δ))
        (Vector U (verifierMessageSize (pSpec := pSpec) q.1)) from
      query (spec := D2SVerifierMessagePlusUnitOracle (U := U) (gSpec (U := U) StmtIn pSpec δ))
        (Sum.inl q)) : OracleComp _ _) >>= fun u => pure (some (u, m)))
    (isVerifierMessageQueryNarrow (U := U) (verifierMessageSpec := gSpec (U := U) StmtIn pSpec δ)) 1
    from ?_)
  exact isQueryBoundP_bind (n := 1) (m := 0)
    (isQueryBoundP_liftM_query' _ fun _ => one_pos)
    fun u _ => isQueryBoundP_pure _ _ _

end Hyb1Leaf

end

end DuplexSpongeFS.KeyLemma
