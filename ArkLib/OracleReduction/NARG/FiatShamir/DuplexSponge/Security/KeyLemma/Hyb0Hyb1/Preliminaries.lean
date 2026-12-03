/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.BadEvents.PrefixEvents
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GameNormalForms
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.PrefixStable

/-!
# Bad-event monotonicity and bound arithmetic for [CO25, Claim 5.21]

`E` is monotone under appending to the raw trace, and so is the sticky-abort flag
`badOfOptionTrace`; this is the monotonicity premise of the identical-until-bad coupling. The file
also defines the output flags `flagBad` and `ghostOutputBad` and the bound arithmetic of
`hyb0Hyb1Bound`.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec

open scoped ENNReal

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.BadEventDS

/-! ## Monotonicity of the bad event `E` under trace extension -/

section BadEventMonotone

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]

omit [SpongeUnit U] in
/-- **Bad-event monotonicity.**  Extending a raw duplex-sponge trace by any suffix preserves
`E`. -/
theorem E_mono_append
    (a b : QueryLog (duplexSpongeOracle StmtIn U)) (h : E a) : E (a ++ b) := by
  obtain ⟨extra, hextra⟩ := DuplexSpongeFS.Hyb0Hyb1.getBaseTrace_prefix a b
  exact E_of_getBaseTrace_append_eq hextra h

end BadEventMonotone

/-! ## Sticky-abort monotonicity

An aborted oracle wrapper (`none`) counts as bad. -/

section OptionBad

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U] {σ : Type}

/-- The sticky-abort bad predicate: `none` (an aborted oracle wrapper) is bad unconditionally, and
`some st` is bad exactly when the CO25 bad event `E` holds of `st`'s trace. -/
def badOfOptionTrace (traceOf : σ → QueryLog (duplexSpongeOracle StmtIn U))
    (s : Option σ) : Prop :=
  s.elim True (fun st => E (traceOf st))

omit [SpongeUnit U] in
@[simp] lemma badOfOptionTrace_none
    (traceOf : σ → QueryLog (duplexSpongeOracle StmtIn U)) :
    badOfOptionTrace traceOf none := trivial

omit [SpongeUnit U] in
@[simp] lemma badOfOptionTrace_some_iff
    (traceOf : σ → QueryLog (duplexSpongeOracle StmtIn U)) (st : σ) :
    badOfOptionTrace traceOf (some st) ↔ E (traceOf st) := Iff.rfl

omit [SpongeUnit U] in
/-- If every live successor's trace extends the trace of a live predecessor, the sticky-abort
bad predicate is preserved. -/
theorem badOfOptionTrace_mono
    (traceOf : σ → QueryLog (duplexSpongeOracle StmtIn U)) {s s' : Option σ}
    (hstep : ∀ st', s' = some st' →
      ∃ st extra, s = some st ∧ traceOf st' = traceOf st ++ extra)
    (h : badOfOptionTrace traceOf s) : badOfOptionTrace traceOf s' := by
  rcases s' with _ | st'
  · trivial
  · obtain ⟨st, extra, hs, htr⟩ := hstep st' rfl
    rw [hs] at h
    change E (traceOf st')
    rw [htr]
    exact E_mono_append _ _ h

end OptionBad

/-! ## Bridges into `hyb0Hyb1Bound` -/

section BoundBridges

variable {U : Type} [SpongeUnit U] [Fintype U] [SpongeSize U]

private lemma capacityPow_pos : (0 : ℝ) < ((Fintype.card U : ℕ) : ℝ) ^ (SpongeSize.C U) := by
  have hcard : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨0⟩
  have : (0 : ℝ) < ((Fintype.card U : ℕ) : ℝ) := by exact_mod_cast hcard
  positivity

private lemma natDivCapacity_eq_ofReal (m : ℕ) :
    ((m : ℕ) : ℝ≥0∞) / capacitySpaceSize (U := U)
      = ENNReal.ofReal ((m : ℝ) / ((Fintype.card U : ℕ) : ℝ) ^ (SpongeSize.C U)) := by
  rw [ENNReal.ofReal_div_of_pos (capacityPow_pos (U := U)), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]

/-- `T²/|Σ|^c + T_V²/|Σ|^c ≤ hyb0Hyb1Bound` for `T_V ≤ T`. -/
theorem sq_add_sq_div_capacity_le_hyb0Hyb1Bound (tₕ tₚ tₚᵢ L T_V : ℕ)
    (hTV : T_V ≤ hybridQueryBudget tₕ tₚ tₚᵢ L) :
    ((hybridQueryBudget tₕ tₚ tₚᵢ L * hybridQueryBudget tₕ tₚ tₚᵢ L : ℕ) : ℝ≥0∞)
          / capacitySpaceSize (U := U)
        + ((T_V * T_V : ℕ) : ℝ≥0∞) / capacitySpaceSize (U := U)
      ≤ ENNReal.ofReal (hyb0Hyb1Bound U tₕ tₚ tₚᵢ L) := by
  rw [natDivCapacity_eq_ofReal (U := U), natDivCapacity_eq_ofReal (U := U),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
  refine ENNReal.ofReal_le_ofReal (le_trans
    ((div_le_div_iff_of_pos_right (capacityPow_pos (U := U))).mpr ?_)
    (two_mul_sq_le_hyb0Hyb1Bound (U := U) tₕ tₚ tₚᵢ L))
  have hV : (T_V : ℝ) ≤ (hybridQueryBudget tₕ tₚ tₚᵢ L : ℝ) := by exact_mod_cast hTV
  have hV0 : (0 : ℝ) ≤ (T_V : ℝ) := by positivity
  push_cast
  nlinarith

end BoundBridges

/-! ## `T ≥ 3` on a nondegenerate schedule -/

section ScheduleLowerBound

variable {n : ℕ} {pSpec : ProtocolSpec n} [pSpec.HasProverMessageSize]
    [pSpec.HasVerifierMessageSize] {U : Type} [SpongeSize U]

/-- At least one permutation query is needed to absorb the prover's messages: the schedule has a
prover message (`hasProverMessage`) and every message is nonempty (`proverMessagePos`). -/
lemma totalNumPermQueriesProverMessage_pos (h : NondegenerateRounds pSpec) :
    0 < pSpec.totalNumPermQueriesProverMessage (U := U) := by
  have hmsg : ∀ i : pSpec.MessageIdx, 0 < pSpec.numPermQueriesProverMessage (U := U) i := by
    intro i
    unfold ProtocolSpec.numPermQueriesProverMessage
    apply Nat.ceil_pos.mpr
    apply div_pos
    · exact_mod_cast h.proverMessagePos i
    · exact_mod_cast (SpongeSize.R_pos U)
  let : Nonempty pSpec.MessageIdx := h.hasProverMessage
  unfold ProtocolSpec.totalNumPermQueriesProverMessage
  exact Finset.sum_pos (fun i _ => hmsg i) Finset.univ_nonempty

/-- At least one permutation query is needed to squeeze the verifier messages: the
schedule has a verifier message (`hasVerifierMessage`) and every verifier message is
nonempty (`verifierMessagePos`). -/
lemma totalNumPermQueriesVerifierMessage_pos (h : NondegenerateRounds pSpec) :
    0 < pSpec.totalNumPermQueriesVerifierMessage (U := U) := by
  have hch : ∀ i : pSpec.ChallengeIdx, 0 < pSpec.numPermQueriesVerifierMessage (U := U) i := by
    intro i
    unfold ProtocolSpec.numPermQueriesVerifierMessage
    apply Nat.ceil_pos.mpr
    apply div_pos
    · exact_mod_cast h.verifierMessagePos i
    · exact_mod_cast (SpongeSize.R_pos U)
  let : Nonempty pSpec.ChallengeIdx := h.hasVerifierMessage
  unfold ProtocolSpec.totalNumPermQueriesVerifierMessage
  exact Finset.sum_pos (fun i _ => hch i) Finset.univ_nonempty

/-- `L = L_δ + Lₚ + Lᵥ ≥ 2` on a nondegenerate schedule. -/
theorem two_le_L_totalRateBlocks (δ : ℕ) (h : NondegenerateRounds pSpec) :
    2 ≤ L_totalRateBlocks (U := U) δ pSpec := by
  have hm := totalNumPermQueriesProverMessage_pos (U := U) h
  have hc := totalNumPermQueriesVerifierMessage_pos (U := U) h
  unfold ProtocolSpec.L_totalRateBlocks ProtocolSpec.totalNumPermQueries
  omega

/-- **`T ≥ 3`** on a nondegenerate schedule: `1` for the honest verifier's hash query and `2`
from `L ≥ 2`. -/
theorem three_le_hybridQueryBudget (δ tₕ tₚ tₚᵢ : ℕ) (h : NondegenerateRounds pSpec) :
    3 ≤ hybridQueryBudget tₕ tₚ tₚᵢ (L_totalRateBlocks (U := U) δ pSpec) := by
  have := two_le_L_totalRateBlocks (pSpec := pSpec) (U := U) δ h
  unfold hybridQueryBudget
  omega

end ScheduleLowerBound

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1

end

/-! ## Bad-event flags -/

open OracleComp OracleSpec ProtocolSpec OracleReduction

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.BadEventDS

section Flags

/-- **A bad-event flag**: the oracle wrapper's final duplex-sponge trace, or `none` after a
`D2SQuery` abort. -/
abbrev DSTraceFlag (StmtIn U : Type) [SpongeUnit U] [SpongeSize U] : Type :=
  Option (QueryLog (duplexSpongeOracle StmtIn U))

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]

omit [SpongeUnit U] in
/-- The empty duplex-sponge trace is good: every disjunct of `E` asks for an index into the
(empty) base trace. -/
theorem not_E_nil : ¬ E ([] : QueryLog (duplexSpongeOracle StmtIn U)) := by
  have h : (getBaseTrace ([] : QueryLog (duplexSpongeOracle StmtIn U))).length = 0 := rfl
  rintro ((⟨j, _⟩ | ⟨j, _⟩ | ⟨j, _⟩) | ⟨j, _⟩) <;>
    · have hj := j.isLt
      omega

/-- A flag is bad if it records an abort or its trace satisfies `E`. -/
def flagBad (f : DSTraceFlag StmtIn U) : Prop :=
  badOfOptionTrace (StmtIn := StmtIn) (U := U) id f

@[simp] lemma flagBad_none : flagBad (StmtIn := StmtIn) (U := U) none := trivial

/-- A flag pair is bad if either flag is bad. -/
def leftBad (z : DSTraceFlag StmtIn U × DSTraceFlag StmtIn U) : Prop :=
  flagBad z.1 ∨ flagBad z.2

end Flags

/-! ## The bad event on the ghost experiment's output -/

section GhostLeft

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type} {U : Type} [SpongeUnit U] [SpongeSize U] {Salt : Type}

/-- **The bad event on an output of the ghost experiment**: either of its flags is bad. -/
def ghostOutputBad
    (r : Option (BasicFiatShamirGameOutput (oSpec := oSpec) (StmtIn := StmtIn)
        (StmtOut := StmtOut) (pSpec := pSpec) (Salt := Salt)) ×
      DSTraceFlag StmtIn U × DSTraceFlag StmtIn U) : Prop :=
  leftBad r.2

end GhostLeft

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
