/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.Layout
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.SpongeSteps

/-!
# The honest-chain invariant [CO25, Claim 5.24]

The verifier's permutation queries are answered through BackTrack. `HonestChain`
produces the required `HonestScanPrefix` witnesses together with distinct capacities
along the reconstructed chain. Writing rate units preserves capacity; appending a
forward answer extends the trace-table views `predecessorEntries` and `hashAnchorStmts`.
Those views are characterized up to `List.Perm`, which preserves the empty/singleton
shapes used by the scan.

`HonestChain.extend` extends this invariant after a fresh answer, while
`HonestChain.backTrack_noResult` handles an absorb-position dispatch. Its freshness
premises are complements of the per-index collision events charged by the probability
bound; they are not unconditional properties of the walk.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal NNReal

attribute [-simp] Vector.drop_eq_cast_extract

namespace DuplexSpongeFS

/-! ## 1. Sponge-capacity discipline

The honest walk only ever writes *rate* positions between permutation queries, so the capacity
segment of the state at which the next query fires equals the capacity of the previous answer. -/

namespace KeyLemma

section SpongeCap

variable {U : Type} [SpongeUnit U] [SpongeSize U]

omit [SpongeUnit U] in
/-- Writing a **rate** position preserves the capacity segment. -/
lemma capacitySegment_set_of_lt_R (v : CanonicalSpongeState U) {j : ℕ} (x : U)
    (hj : j < (SpongeSize.N U)) (hjR : j < (SpongeSize.R U)) :
    CanonicalSpongeState.capacitySegment (U := U) (Vector.set v j x hj)
      = v.capacitySegment := by
  have hRN := (SpongeSize.R_lt_N (U := U))
  change (Vector.set v j x hj).drop (SpongeSize.R U) = Vector.drop v (SpongeSize.R U)
  ext k hk
  simp only [Vector.getElem_drop]
  rw [Vector.getElem_set_ne]
  omega

omit [SpongeUnit U] in
/-- **`writeUnits` preserves the capacity segment** (as long as the written run stays inside the
rate, which is the discipline of `duplexAbsorb_of_fits` / `duplexAbsorb_fill_then_permute`). -/
lemma capacitySegment_writeUnits (v : CanonicalSpongeState U) (p : ℕ) (l : List U)
    (h : p + l.length ≤ (SpongeSize.R U)) :
    (writeUnits v p l).capacitySegment = v.capacitySegment := by
  induction l generalizing v p with
  | nil => rfl
  | cons x xs ih =>
      have hpR : p < (SpongeSize.R U) := by simp only [List.length_cons] at h; omega
      have hlt : p < (SpongeSize.N U) := lt_trans hpR (SpongeSize.R_lt_N (U := U))
      have h' : p + 1 + xs.length ≤ (SpongeSize.R U) := by
        simp only [List.length_cons] at h; omega
      rw [writeUnits_cons_of_lt v p x xs hlt, ih _ _ h',
        capacitySegment_set_of_lt_R v x hlt hpR]

end SpongeCap

end KeyLemma

namespace Backtrack

open DSTraceStorage

/-! ## 2. Trace-table extension

`HonestScanPrefix` reads `tr_∇` only through `predecessorEntries` and `hashAnchorStmts`, and only
ever in the shapes `= []` and `= [a]`.  `TraceTableOps.entries` is specified only up to
permutation, so the lemmas below are `List.Perm` statements; the two shapes above are
permutation-invariant, which turns them back into the equations the constructors want. -/

/-! ## 3. The walk invariant -/

section Chain

variable {StmtIn U T_H T_P : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U] [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-! ### Key freshness

`TraceTableOps.inlu tr_∇.p s` keys on the *whole* state, but the honest walk can only ever
control capacities, so the invariant tracks the capacity-level statement: no recorded
permutation entry has `state`'s capacity as its **input** capacity.  That is strictly stronger
than `inlu tr_∇.p state = none`, which is the `tr_∇.p`-miss hypothesis of the raw
no-result and recognized-source fresh-step normal forms in `ProverTransform.RateOnly`. -/

/-! ### Freshness

The one hypothesis the walk has to supply at each query is that the sampled capacity is
**fresh** — recorded nowhere in `tr_∇`.  `FreshCap` names it; it is precisely the complement of
the per-index collision event that `BadEvents.Probability` charges at `hashIndexBudget` /
`permIndexBudget`, and it already implies the loop-freeness and distinctness conditions of
`HonestChain.extend` (`HonestScanPrefix.ne_of_freshCap`), because *every* capacity along an
established chain is recorded. -/

end Chain

/-! ## 4. Dispatching a permutation query from the invariant -/

end Backtrack

/-! ## 5. The per-index freshness budget

The complement of `FreshCap` is the per-index collision event.  For a **hash** query the sampled
object is the capacity itself, so `Coupling.probEvent_iidUniformVector_mem_le` applies
directly; for a **permutation** query the sampled object is a whole state and only its capacity
segment matters, so the budget is the capacity *marginal* of the uniform state — the fibres of
`v ↦ v.capacitySegment` all have size `|Σ|^r`, which is what `card_filter_capSeg_mem_le`
counts. -/

namespace KeyLemma

open DuplexSpongeFS.Backtrack DSTraceStorage

/-! ## 8. The `Hyb_3` verifier run, factored

The mirror of `VerifierStacks.hyb4VerifierRun_eq_ambient`.  `runForwardVerifierWide_eq_ambientWide`
splits the honest verifier into a **walk** — the hash query, the salt absorb and the per-round
transcript derivation — followed by the ambient `V.verify` on the transcript the walk derived.
Under `hyb3Stack` that becomes `hyb3Walk >>= hyb3Epilogue`, where the epilogue short-circuits on
an abort and otherwise runs the *shared* `ambientStack`.

Together with the `Hyb_4` factorization this puts both verifier runs in the same shape — a walk
on the left, none on the right, and one common `ambientStack` shared on the branch where the two
transcripts agree. -/

section Hyb3Factor

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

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

/-- **The `Hyb_3` verifier's walk**: everything the honest verifier does before its ambient
`V.verify` — one hash query, the salt absorb, and the per-round absorb/squeeze schedule.  Its
value is the final sponge together with the derived transcript.

Written left-associated (`(start >>= absorb) >>= derive`) so that `hyb3Stack_bind` peels the
ambient tail off in one step. -/
def hyb3WalkComp (x : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U)
      (CanonicalDuplexSponge U × pSpec.Transcript (Fin.last n)) :=
  (hashWide (oSpec := oSpec) (StmtIn := StmtIn)
      (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) x) >>= fun sponge0 =>
    permWide (oSpec := oSpec) (StmtIn := StmtIn)
      (DuplexSponge.absorb sponge0 π.1.toList)) >>= fun sponge =>
  narrowWide (oSpec := oSpec) (StmtIn := StmtIn)
    (ProtocolSpec.Messages.deriveTranscriptDSFSAux (pSpec := pSpec) (oSpec := oSpec)
      (U := U) (StmtIn := StmtIn) sponge π.2 (Fin.last n))

variable (impl : QueryImpl (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
    (fsVerifierMessageOracle (StmtIn × Salt) pSpec)) (StateT σ ProbComp))

/-- **The `Hyb_3` epilogue** at a walk outcome: a `Hyb_3`-side abort short-circuits (keeping the
log and the carrier), and otherwise the shared ambient segment runs `V.verify` on the transcript
the walk derived, with the `D2SQueryState` and memo riding along untouched. -/
noncomputable def hyb3Epilogue (V : Verifier oSpec StmtIn StmtOut pSpec) (x : StmtIn)
    (q : (Option (((CanonicalDuplexSponge U × pSpec.Transcript (Fin.last n)) ×
            ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P) × M) ×
          QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
            (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) × σ) :
    ProbComp ((Option ((Option StmtOut ×
          ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P) × M) ×
        QueryLog (oSpec + D2SVerifierMessagePlusUnitOracle (U := U)
          (fsVerifierMessageOracle (StmtIn × Salt) pSpec))) × σ) :=
  match q.1.1 with
  | none => pure ((none, q.1.2), q.2)
  | some ((p, qs'), m') =>
      (fun r => ((some ((r.1.1, qs'), m'), q.1.2 ++ r.1.2), r.2)) <$>
        ambientStack impl ((V.verify x p.2).run) q.2

omit [VCVCompatible StmtIn] [(i : pSpec.ChallengeIdx) → VCVCompatible (pSpec.Challenge i)]
  [VCVCompatible U] [VCVCompatible Salt] [SaltCodec U δ Salt] in
/-- **The `Hyb_3` verifier run, factored**: walk, then epilogue. -/
lemma hyb3VerifierRun_eq_walk_ambient
    (gImpl : GImpl (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)
      (fsVerifierMessageOracle (StmtIn × Salt) pSpec) M)
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (x : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ)
    (d2sState₁ : ProverTransform.D2SQueryState StmtIn pSpec U δ T_H T_P)
    (memo₁ : M) (s : σ) :
    hyb3VerifierRun (T_H := T_H) (T_P := T_P) impl gImpl V x π d2sState₁ memo₁ s
      = hyb3Stack (T_H := T_H) (T_P := T_P) impl gImpl
            (hyb3WalkComp (oSpec := oSpec) (δ := δ) x π) d2sState₁ memo₁ s >>=
          hyb3Epilogue (T_H := T_H) (T_P := T_P) (StmtOut := StmtOut) (M := M) impl V x := by
  rw [hyb3VerifierRun_eq_stack, runForwardVerifierWide_eq_ambientWide, ← bind_assoc, ← bind_assoc]
  rw [show ((hashWide (oSpec := oSpec) (StmtIn := StmtIn)
        (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) x) >>= fun sponge0 =>
      permWide (oSpec := oSpec) (StmtIn := StmtIn)
        (DuplexSponge.absorb sponge0 π.1.toList)) >>= fun sponge =>
      narrowWide (oSpec := oSpec) (StmtIn := StmtIn)
        (ProtocolSpec.Messages.deriveTranscriptDSFSAux (pSpec := pSpec) (oSpec := oSpec)
          (U := U) (StmtIn := StmtIn) sponge π.2 (Fin.last n)))
      = hyb3WalkComp (oSpec := oSpec) (δ := δ) x π from rfl]
  rw [hyb3Stack_bind]
  refine bind_congr fun q => ?_
  rcases q with ⟨⟨o, log⟩, s'⟩
  rcases o with _ | ⟨⟨p, qs'⟩, m'⟩
  · rfl
  · show _ = (hyb3Epilogue (T_H := T_H) (T_P := T_P) (StmtOut := StmtOut) impl V x
        ((some ((p, qs'), m'), log), s'))
    rw [hyb3Epilogue]
    dsimp only
    rw [hyb3Stack_ambientWide (T_H := T_H) (T_P := T_P) impl gImpl
      ((V.verify x p.2).run) qs' m' s']
    simp [Functor.map_map]

end Hyb3Factor

open Backtrack

section ChainCongr

variable {StmtIn U T_H T_P : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U] [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- Changing only the rate preserves the honest predecessor scan. -/
lemma rateOnly_honestScanPrefix_congr_cap {trD : TraceNabla T_H T_P StmtIn U} {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {s s' : CanonicalSpongeState U} (h : HonestScanPrefix trD stmt rem s)
    (hcap : s'.capacitySegment = s.capacitySegment) :
    HonestScanPrefix trD stmt rem s' := by
  cases h with
  | anchor hNoPred hHash => exact HonestScanPrefix.anchor (hcap ▸ hNoPred) (hcap ▸ hHash)
  | step hPred hNoLoop hRest => exact HonestScanPrefix.step (hcap ▸ hPred) hNoLoop hRest

end ChainCongr

end KeyLemma

end DuplexSpongeFS

/-! # Executable public-walk decomposition

The program is cache-independent: the walk makes one initial hash query, absorbs the salt
and derives the transcript. The exact equation lets the public stack retain its logs and state.
-/

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U]
  [codec : Codec pSpec U]
  {δ : Nat}

local notation "WideSpec" => oSpec + duplexSpongeOracle StmtIn U

/-- The honest verifier walk after its initial hash answer: absorb the salt then derive all
rounds.  The start sponge is the rate-only public start state; no cache data is present in this
program. -/
def rateOnlyWalkAfterStart (cap : Vector U (SpongeSize.C U))
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    OracleComp WideSpec (CanonicalDuplexSponge U × pSpec.Transcript (Fin.last n)) :=
  permWide (oSpec := oSpec) (StmtIn := StmtIn)
      (DuplexSponge.absorb (rateOnlyStartSponge (U := U) cap) π.1.toList) >>= fun sponge =>
    narrowWide (oSpec := oSpec) (StmtIn := StmtIn)
      (ProtocolSpec.Messages.deriveTranscriptDSFSAux (pSpec := pSpec) (oSpec := oSpec)
        (U := U) (StmtIn := StmtIn) sponge π.2 (Fin.last n))

/-- The exact executable decomposition of the public `Hyb_3` walk.  It is deliberately an
`OracleComp` equality, so the rate-only proof can use `hyb3Stack_bind` and retain the actual
logs/state threading of the public experiment. -/
lemma hyb3WalkComp_eq_rateOnly_query_bind (stmt : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    hyb3WalkComp (oSpec := oSpec) (δ := δ) stmt π =
      (query (spec := WideSpec) (Sum.inr (dsHashQuery stmt)) :
        OracleComp WideSpec (Vector U (SpongeSize.C U))) >>=
        fun cap => rateOnlyWalkAfterStart (oSpec := oSpec) (StmtIn := StmtIn) (δ := δ) cap π := rfl

section StackPeel

variable [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

noncomputable local instance rateOnlyWalkProgramSampleableTypeU : SampleableType U :=
  (SampleableType.ofFintype _)

end StackPeel

end DuplexSpongeFS.KeyLemma
