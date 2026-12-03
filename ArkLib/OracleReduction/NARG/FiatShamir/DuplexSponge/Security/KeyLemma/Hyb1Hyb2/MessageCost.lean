/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.MessageLayout
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.MessageRawBound
public import VCVio.EvalDist.MeasureTVDist.Bind
public import VCVio.OracleComp.EvalDist.Sum
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.LoggedExecution


/-!
# One codec charge for a complete verifier message squeeze

The first permutation query carries the boundary charge. Every later squeeze query
is a non-boundary query, and a bad successor is charged by the final bad event only.
-/

@[expose] public section

/-!
## Codec-cost composition with a single terminal bad event

The continuation estimate is needed only on supported outcomes of the first law.
Bad-event probabilities compose by total probability, rather than being paid again
at each recursive step. These lemmas do not condition either distribution on goodness.
-/

open OracleComp MeasureTheory
open scoped ENNReal
namespace DuplexSpongeFS.KeyLemma

/-- Average a supported continuation bound, retaining its terminal bad-event charge. -/
theorem ofReal_tvDist_bind_left_le_cost_bad {α β : Type}
    (mx : ProbComp α) (f g : α → ProbComp β) (cost : α → ℝ≥0∞) (bad : β → Prop)
    (h : ∀ a ∈ support mx,
      ENNReal.ofReal (discreteTVDist (f a) (g a)) ≤ cost a + Pr{let y ← f a}[bad y]) :
    ENNReal.ofReal (discreteTVDist (mx >>= f) (mx >>= g)) ≤
      (∑' a, Pr{let x ← mx}[x = a] * cost a) + Pr{let y ← mx >>= f}[bad y] := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  rw [ofReal_discreteTVDist_eq]
  have hae : ∀ᵐ a ∂𝒟[mx], measureETVDist (f a) (g a) ≤ cost a + Pr{let y ← f a}[bad y] :=
    evalDist.ae_of_forall_mem_support mx _ MeasurableSet.of_discrete fun a ha => by
      simpa only [ofReal_discreteTVDist_eq] using h a ha
  refine (measureETVDist_bind_bind_le_lintegral mx f g Measurable.of_discrete
    Measurable.of_discrete _ hae).trans_eq ?_
  rw [lintegral_add_left Measurable.of_discrete, OracleComp.lintegral_evalDist_eq_tsum mx,
    prEvent_bind_eq_lintegral_of_discrete]

/-- One local codec charge plus the expected remaining cost and one final bad event.
The intermediate distribution uses the first law's prefix and the second law's
continuation, so the bad probability stays entirely under the first law. -/
theorem ofReal_tvDist_bind_le_cost_bad {α β : Type}
    (mx my : ProbComp α) (f g : α → ProbComp β)
    (ε : ℝ≥0∞) (cost : α → ℝ≥0∞) (bad : β → Prop)
    (hstep : ENNReal.ofReal (discreteTVDist mx my) ≤ ε)
    (hrest : ∀ a ∈ support mx,
      ENNReal.ofReal (discreteTVDist (f a) (g a)) ≤ cost a + Pr{let y ← f a}[bad y]) :
    ENNReal.ofReal (discreteTVDist (mx >>= f) (my >>= g)) ≤
      ε + (∑' a, Pr{let x ← mx}[x = a] * cost a) + Pr{let y ← mx >>= f}[bad y] := by
  have ht := ENNReal.ofReal_le_ofReal
    (discreteTVDist.triangle (mx >>= f) (mx >>= g) (my >>= g))
  rw [ENNReal.ofReal_add (discreteTVDist.nonneg _ _) (discreteTVDist.nonneg _ _)] at ht
  have hc := ofReal_tvDist_bind_left_le_cost_bad mx f g cost bad hrest
  have hs := (ENNReal.ofReal_le_ofReal (discreteTVDist.bind_le mx my g)).trans hstep
  exact ht.trans ((add_le_add hc hs).trans_eq (by ac_rfl))

/-- Average a constant allowance and an outcome-dependent charge, without requiring
that the charge be observable in the public output. -/
theorem ofReal_tvDist_bind_left_le_const_add_expected {α β : Type}
    (mx : ProbComp α) (f g : α → ProbComp β)
    (C : ℝ≥0∞) (charge : α → ℝ≥0∞)
    (h : ∀ a ∈ support mx,
      ENNReal.ofReal (discreteTVDist (f a) (g a)) ≤ C + charge a) :
    ENNReal.ofReal (discreteTVDist (mx >>= f) (mx >>= g)) ≤
      C + ∑' a, Pr{let x ← mx}[x = a] * charge a := by
  have h0 : ∀ {γ : Type} (mz : ProbComp γ), Pr{let _ ← mz}[False] = 0 :=
    fun mz => prEvent_const_of_not mz id
  have hh := ofReal_tvDist_bind_left_le_cost_bad mx f g
    (fun a => C + charge a) (fun _ => False) (by simpa only [h0, add_zero] using h)
  simp only [h0, add_zero] at hh
  refine hh.trans ?_
  simp_rw [mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right]
  exact add_le_add_left ((mul_le_mul_left (tsum_prEvent_le_one mx) C).trans_eq (one_mul C)) _

end DuplexSpongeFS.KeyLemma

open OracleComp.ProgramLogic.Relational (loggedRun_fst)
open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal
namespace DuplexSpongeFS.KeyLemma
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Backtrack

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {n : ℕ} {pSpec : ProtocolSpec n} [codec : Codec pSpec U] {δ : ℕ}
  [VCVCompatible StmtIn] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Message i)]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {ι α : Type} {oSpec : OracleSpec ι}

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P
local notation "Cache" => OracleSpec.QueryCache (gSpec (U := U) StmtIn pSpec δ)
local notation "RawSpec" => d2sQueryOracles (U := U) (StmtIn := StmtIn) (pSpec := pSpec) (δ := δ)

/-!
## One-query cost composition for the actual logged D2S execution

A continuation bound is required only for successful, good supported successors.
Aborts retain their logs; bad successors are covered by the final bad event.
-/

omit [VCVCompatible StmtIn] in
/-- Compose one raw D2S step with a good-successor continuation estimate.
The bad-event term appears once for the complete computation. -/
theorem verifierMessageRawLogged_query_bind_le
    (ambient : QueryImpl oSpec ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (cont : (duplexSpongeOracle StmtIn U).Range q →
      OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (qs : QState) (cache : Cache) (ε C : ℝ≥0∞)
    (hstep : ENNReal.ofReal (discreteTVDist
      ((simulateQ (verifierMessageCacheRawImpl false ambient)
        ((simulateQ loggingOracle (((d2sQueryStep q).run qs).run)).run)).run cache)
      ((simulateQ (verifierMessageCacheRawImpl true ambient)
        ((simulateQ loggingOracle (((d2sQueryStep q).run qs).run)).run)).run cache)) ≤ ε)
    (hrest : ∀ answer next log cache',
      ((some (answer, next), log), cache') ∈ support
        ((simulateQ (verifierMessageCacheRawImpl false ambient)
          ((simulateQ loggingOracle (((d2sQueryStep q).run qs).run)).run)).run cache) →
      ¬ BadEventDS.E next.trace →
      ENNReal.ofReal (discreteTVDist
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient) (cont answer) next
          cache')
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient) (cont answer) next
          cache')) ≤
      C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
                (cont answer) next cache'}[BadEventDS.E r.1.2.1.trace]) :
    ENNReal.ofReal (discreteTVDist
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
        (query (spec := oSpec + duplexSpongeOracle StmtIn U) (Sum.inr q) >>= cont)
        qs cache)
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient)
        (query (spec := oSpec + duplexSpongeOracle StmtIn U) (Sum.inr q) >>= cont)
        qs cache)) ≤
    ε + C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
                (query (spec := oSpec + duplexSpongeOracle StmtIn U) (Sum.inr q) >>= cont)
                qs cache}[BadEventDS.E r.1.2.1.trace] := by
  let step := fun fiber => (simulateQ (verifierMessageCacheRawImpl fiber ambient)
    ((simulateQ loggingOracle (((d2sQueryStep q).run qs).run)).run)).run cache
  let tail : Bool → ((Option ((duplexSpongeOracle StmtIn U).Range q × QState) ×
      QueryLog RawSpec) × Cache) →
      ProbComp ((Option α × QState × Cache) × QueryLog (oSpec + RawSpec)) :=
    fun fiber r => match r.1.1 with
    | none => pure ((none, qs, r.2), QueryLog.inr r.1.2)
    | some (answer, next) => (fun z => (z.1, QueryLog.inr r.1.2 ++ z.2)) <$>
        statefulRawLoggedRun ambient (verifierMessageCacheRawImpl fiber ambient) (cont answer)
          next r.2
  change ENNReal.ofReal (discreteTVDist (step false >>= tail false) (step true >>= tail true)) ≤
    ε + C + Pr{let r ← step false >>= tail false}[BadEventDS.E r.1.2.1.trace]
  have h := ofReal_tvDist_bind_le_cost_bad (step false) (step true)
    (tail false) (tail true) ε (fun _ => C) (fun r => BadEventDS.E r.1.2.1.trace) hstep ?_
  · refine h.trans ?_
    gcongr
    rw [ENNReal.tsum_mul_right]
    exact (mul_le_mul_left (tsum_prEvent_le_one _) C).trans_eq (one_mul C)
  · rintro ⟨⟨result, log⟩, cache'⟩ hr
    cases result with
    | none => simp only [tail, discreteTVDist.self, ENNReal.ofReal_zero, zero_le]
    | some pair =>
      rcases pair with ⟨answer, next⟩
      dsimp only [tail]
      rw [prEvent_map]
      refine (ENNReal.ofReal_le_ofReal (discreteTVDist.map_le _ _ _)).trans ?_
      by_cases hg : BadEventDS.E next.trace
      · have hb := probEvent_verifierMessageRawLogged_bad_prefix false ambient
          (cont answer) next cache' hg
        change ENNReal.ofReal (discreteTVDist _ _) ≤
          C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
                    (cont answer) next cache'}[BadEventDS.E r.1.2.1.trace]
        rw [hb]
        have hone : ENNReal.ofReal (discreteTVDist
            (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient) (cont answer)
              next cache')
            (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient) (cont answer)
              next cache')) ≤ 1 := by
          simpa using ENNReal.ofReal_le_ofReal (discreteTVDist.le_one _ _)
        exact hone.trans (le_add_left le_rfl)
      · exact hrest answer next log cache' hr hg

/-!
## Zero additional codec cost for verifier absorption

The estimate is continuation-passing: absorption and the rest of the verifier share
one terminal bad-event charge. Goodness is not assumed of the resulting trace.
-/

/-- Absorption away from verifier message boundaries adds no codec cost to a continuation.
Only good supported absorption results require a continuation estimate. -/
theorem verifierMessageRawLogged_absorb_bind_le
    (ambient : QueryImpl oSpec ProbComp) (stmt : StmtIn)
    (cont : CanonicalDuplexSponge U → OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (C : ℝ≥0∞) (ls : List U) (sponge : CanonicalDuplexSponge U)
    (qs : QState) (cache : Cache)
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (hm : qs.trΔ.MirrorsQueryLog qs.trace)
    (hs : HonestScanPrefix (DuplexSpongeFS.Hyb0Hyb1.forwardIndexNabla qs.trace qs.trΔ)
      stmt rem sponge.state)
    (hgood : ¬ BadEventDS.E qs.trace)
    (hno : ∀ k < duplexOpQueryCount (SpongeSize.R U) sponge.absorbPos ls.length,
      ∀ i ∈ verifierMessageIdxList (pSpec := pSpec), exactFitBlocks (U := U)
        (δ := δ) i ≠ rem.length + k + 1)
    (hrest : ∀ z ∈ support (statefulRawRun ambient (verifierMessageCacheRawImpl false ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.absorb sponge ls)) qs cache),
      ∀ answer, z.1 = some answer → ¬ BadEventDS.E z.2.1.trace →
      ENNReal.ofReal (discreteTVDist
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient) (cont answer)
            z.2.1 z.2.2)
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient) (cont answer)
            z.2.1 z.2.2)) ≤
      C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
                 (cont answer) z.2.1 z.2.2}[BadEventDS.E r.1.2.1.trace]) :
    ENNReal.ofReal (discreteTVDist
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.absorb sponge ls) >>= cont) qs
            cache)
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.absorb sponge ls) >>= cont) qs
            cache)) ≤
    C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
               (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.absorb sponge ls) >>=
               cont) qs cache}[BadEventDS.E r.1.2.1.trace] := by
  induction ls generalizing sponge qs cache rem with
  | nil =>
    rw [duplexAbsorb_nil, permWide_pure, pure_bind]
    apply hrest (some sponge, qs, cache) ?_ sponge rfl hgood
    rw [duplexAbsorb_nil, permWide_pure]
    change (some sponge, qs, cache) ∈ support (pure (some sponge, qs, cache) : ProbComp _)
    simp only [support_pure, Set.mem_singleton_iff]
  | cons x xs ih =>
    by_cases hpos : (sponge.absorbPos : ℕ) = (SpongeSize.R U)
    · rw [duplexAbsorb_cons_of_eq sponge x xs hpos, permWide_bind, permWide_query, bind_assoc]
      have hn := hno
      simp only [List.length_cons, hpos, duplexOpQueryCount, eq_self, ite_true] at hn
      have hz := d2sQueryStep_nonboundary_codec_bound_zero sponge.state qs hgood hs
        (by simpa using hn 0 (by omega))
      have hstep := verifierMessageCacheRaw_logged_eq_of_zero ambient _ hz cache
      have hb := verifierMessageRawLogged_query_bind_le ambient (dsPermQuery sponge.state)
        (fun first => permWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.absorb
            (⟨SpongeState.modify first (Vector.set · 0 x (SpongeSize.N_pos U)),
              1, Fin.last (SpongeSize.R U)⟩ : CanonicalDuplexSponge U) xs) >>= cont)
        qs cache 0 C (by rw [hstep, discreteTVDist.self, ENNReal.ofReal_zero]) ?_
      · rw [zero_add] at hb
        exact hb
      · intro first mid log midCache hp hgoodMid
        change CanonicalSpongeState U at first
        have hp' := Set.mem_image_of_mem (fun r => (r.1.1, r.2)) hp
        rw [← support_map, loggedRun_fst] at hp'
        have hraw := OracleComp.ProgramLogic.Relational.mem_support_of_mem_support_loggedRun
          (verifierMessageCacheRawImpl false ambient) cache _ hp
        have hm' := d2sQueryStep_mirrors (dsPermQuery sponge.state) qs hm _ hraw first mid rfl
        have hs' := d2sQueryStep_forward_scan sponge.state qs hm hs _ hraw first mid rfl hgoodMid
        have hcap : (SpongeState.modify first (Vector.set · 0 x (SpongeSize.N_pos
          U))).capacitySegment =
            first.capacitySegment := by
          rw [spongeState_modify_canonical]
          exact capacitySegment_set_of_lt_R first x (SpongeSize.N_pos U) (SpongeSize.R_pos U)
        have hone : 1 < (SpongeSize.R U) + 1 := by have := (SpongeSize.R_pos U); omega
        apply ih _ mid midCache ((sponge.state, first) :: rem) hm'
          (rateOnly_honestScanPrefix_congr_cap hs' hcap) hgoodMid
        · intro k hk i hi
          simp only [Fin.val_one', Nat.mod_eq_of_lt hone] at hk
          simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using hn (k + 1) (by omega) i hi
        · intro z hz answer he hg
          apply hrest z ?_ answer he hg
          rw [duplexAbsorb_cons_of_eq sponge x xs hpos, permWide_bind, permWide_query]
          change z ∈ support ((simulateQ (verifierMessageCacheRawImpl false ambient)
            (((d2sQueryStep (dsPermQuery sponge.state)).run qs).run)).run cache >>= _)
          exact (mem_support_bind_iff _ _ _).mpr ⟨(some (first, mid), midCache), hp', hz⟩
    · rw [duplexAbsorb_cons_of_ne sponge x xs hpos]
      have hlt : sponge.absorbPos < Fin.last (SpongeSize.R U) := by
        rw [Fin.lt_def, Fin.val_last]
        have := sponge.absorbPos.isLt
        omega
      have hcap : (SpongeState.modify sponge.state
          (Vector.set · (sponge.absorbPos : ℕ) x)).capacitySegment =
          sponge.state.capacitySegment := by
        rw [spongeState_modify_canonical]
        exact capacitySegment_set_of_lt_R sponge.state x
          (lt_trans hlt (SpongeSize.R_lt_N (U := U))) hlt
      apply ih _ qs cache rem hm (rateOnly_honestScanPrefix_congr_cap hs hcap) hgood
      · intro k hk
        apply hno k
        simpa only [List.length_cons, duplexOpQueryCount, hpos, ↓reduceIte,
          Fin.val_add_one_of_lt hlt] using hk
      · simpa only [duplexAbsorb_cons_of_ne sponge x xs hpos] using hrest

/-- An actual encoded-message round adds zero codec cost to the remaining verifier.
The continuation is discharged against the next round's complete recorded layout. -/
theorem inheritedProverMessage_logged_bind_le
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (j : pSpec.MessageIdx) (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) (sponge : CanonicalDuplexSponge U)
    (qs : QState) (cache : Cache)
    (layout : InheritedRoundLayout cap stmt π j.1.castSucc sponge qs)
    (hgood : ¬ BadEventDS.E qs.trace)
    (cont : CanonicalDuplexSponge U → OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (C : ℝ≥0∞)
    (hrest : ∀ (answer : CanonicalDuplexSponge U) (next : QState) (cache' : Cache),
      InheritedRoundLayout cap stmt π j.1.succ answer next → ¬ BadEventDS.E next.trace →
      ENNReal.ofReal (discreteTVDist
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient) (cont answer) next
            cache')
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient) (cont answer) next
            cache')) ≤
      C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
                 (cont answer) next cache'}[BadEventDS.E r.1.2.1.trace]) :
    ENNReal.ofReal (discreteTVDist
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.absorb sponge
          ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize (π.2 j)).toList)
          >>= cont) qs cache)
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.absorb sponge
          ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize (π.2 j)).toList)
          >>= cont) qs cache)) ≤
    C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
               (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.absorb sponge
               ((Codec.instSerializeMessage (pSpec := pSpec) (U := U) j).serialize (π.2 j)).toList)
               >>= cont) qs cache}[BadEventDS.E r.1.2.1.trace] := by
  apply verifierMessageRawLogged_absorb_bind_le ambient stmt cont C _ sponge qs cache
    (chainRem layout.chain) layout.mirror (layout.scan hgood) hgood
    (layout.proverMessage_nonboundary hnd)
  intro z hz answer he hg
  obtain ⟨nextLayout⟩ := inheritedProverMessage_raw_layout false ambient hnd j cap stmt π
    sponge qs cache layout z hz answer he
  exact hrest answer z.2.1 z.2.2 nextLayout hg

/-!
## Zero additional codec cost inside verifier squeeze tails

The continuation-passing estimate retains output rate vectors, full logs, inherited
state, and one terminal bad-event charge for the whole remaining execution.
-/

set_option backward.isDefEq.respectTransparency false in
/-- A squeeze segment with no verifier message boundary adds no codec cost to its continuation. -/
theorem verifierMessageRawLogged_squeeze_bind_le
    (ambient : QueryImpl oSpec ProbComp) (stmt : StmtIn) (C : ℝ≥0∞) (len : ℕ)
    (cont : (Vector U len × CanonicalDuplexSponge U) →
      OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (sponge : CanonicalDuplexSponge U) (qs : QState) (cache : Cache)
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (hm : qs.trΔ.MirrorsQueryLog qs.trace)
    (hs : HonestScanPrefix (DuplexSpongeFS.Hyb0Hyb1.forwardIndexNabla qs.trace qs.trΔ)
      stmt rem sponge.state) (hgood : ¬ BadEventDS.E qs.trace)
    (hno : ∀ k < duplexOpQueryCount (SpongeSize.R U) sponge.squeezePos len,
      ∀ i ∈ verifierMessageIdxList (pSpec := pSpec), exactFitBlocks (U := U)
        (δ := δ) i ≠ rem.length + k + 1)
    (hrest : ∀ z ∈ support (statefulRawRun ambient (verifierMessageCacheRawImpl false ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.squeeze sponge len)) qs cache),
      ∀ answer, z.1 = some answer → ¬ BadEventDS.E z.2.1.trace →
      ENNReal.ofReal (discreteTVDist
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient) (cont answer)
            z.2.1 z.2.2)
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient) (cont answer)
            z.2.1 z.2.2)) ≤
      C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
                 (cont answer) z.2.1 z.2.2}[BadEventDS.E r.1.2.1.trace]) :
    ENNReal.ofReal (discreteTVDist
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.squeeze sponge len) >>= cont)
            qs cache)
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.squeeze sponge len) >>= cont)
            qs cache)) ≤
    C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
               (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.squeeze sponge len) >>=
               cont) qs cache}[BadEventDS.E r.1.2.1.trace] := by
  induction len generalizing sponge qs cache rem with
  | zero =>
    rw [duplexSqueeze_zero, permWide_pure, pure_bind]
    apply hrest (some (#v[], sponge), qs, cache) ?_ (#v[], sponge) rfl hgood
    rw [duplexSqueeze_zero, permWide_pure]
    change (some (#v[], sponge), qs, cache) ∈ support
        (pure (some (#v[], sponge), qs, cache) : ProbComp _)
    simp only [support_pure, Set.mem_singleton_iff]
  | succ len ih =>
    by_cases hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U)
    · rw [duplexSqueeze_succ_of_eq sponge len hpos, permWide_bind, permWide_query, bind_assoc]
      simp only [permWide_bind, permWide_pure, bind_assoc, pure_bind]
      have hn := hno
      simp only [hpos, duplexOpQueryCount, eq_self, ite_true] at hn
      have hz := d2sQueryStep_nonboundary_codec_bound_zero sponge.state qs hgood hs
        (by simpa using hn 0 (by omega))
      have hstep := verifierMessageCacheRaw_logged_eq_of_zero ambient _ hz cache
      have hb := verifierMessageRawLogged_query_bind_le ambient (dsPermQuery sponge.state)
        (fun (first : CanonicalSpongeState U) => permWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.squeeze
            (⟨first, 0, (0 : Fin ((SpongeSize.R U) + 1)) + 1⟩ : CanonicalDuplexSponge U) len)
          >>= fun r => cont (r.1.insertIdx 0 (squeezeAt (U := U) first 0), r.2))
        qs cache 0 C (by rw [hstep, discreteTVDist.self, ENNReal.ofReal_zero]) ?_
      · simpa only [zero_add] using hb
      · intro first mid log midCache hp hgoodMid
        change CanonicalSpongeState U at first
        have hp' := Set.mem_image_of_mem (fun r => (r.1.1, r.2)) hp
        rw [← support_map, loggedRun_fst] at hp'
        have hraw := OracleComp.ProgramLogic.Relational.mem_support_of_mem_support_loggedRun
          (verifierMessageCacheRawImpl false ambient) cache _ hp
        have hm' := d2sQueryStep_mirrors (dsPermQuery sponge.state) qs hm _ hraw first mid rfl
        have hs' := d2sQueryStep_forward_scan sponge.state qs hm hs _ hraw first mid rfl hgoodMid
        have hone : 1 < (SpongeSize.R U) + 1 := by have := (SpongeSize.R_pos U); omega
        apply ih
          (fun r : Vector U len × CanonicalDuplexSponge U =>
            cont (r.1.insertIdx 0 (squeezeAt (U := U) first 0), r.2))
          (⟨first, 0, (0 : Fin ((SpongeSize.R U) + 1)) + 1⟩ : CanonicalDuplexSponge U)
          mid midCache ((sponge.state, first) :: rem) hm' hs' hgoodMid
        · intro k hk i hi
          simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.zero_add,
            Nat.mod_eq_of_lt hone] at hk
          simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using hn (k + 1) (by omega) i hi
        · intro z hz answer he hg
          apply hrest (some (answer.1.insertIdx 0 (squeezeAt (U := U) first 0), answer.2), z.2)
            ?_ _ rfl hg
          rw [duplexSqueeze_succ_of_eq sponge len hpos, permWide_bind, permWide_query]
          change _ ∈ support ((simulateQ (verifierMessageCacheRawImpl false ambient)
            (((d2sQueryStep (dsPermQuery sponge.state)).run qs).run)).run cache >>= _)
          apply (mem_support_bind_iff _ _ _).mpr
          refine ⟨(some (first, mid), midCache), hp', ?_⟩
          change _ ∈ support (statefulRawRun ambient (verifierMessageCacheRawImpl false ambient)
            (permWide (oSpec := oSpec) (StmtIn := StmtIn)
              (DuplexSponge.squeeze
                (⟨first, 0, (0 : Fin ((SpongeSize.R U) + 1)) + 1⟩ : CanonicalDuplexSponge U) len
                >>= fun r => pure (r.1.insertIdx 0 (squeezeAt (U := U) first 0), r.2))) mid
                    midCache)
          simp only [bind_pure_comp, permWide, liftComp_map, statefulRawRun_map, support_map]
          exact ⟨z, hz, by simp only [he, Option.map_some]⟩
    · rw [duplexSqueeze_succ_of_ne sponge len hpos]
      simp only [permWide_bind, permWide_pure, bind_assoc, pure_bind]
      have hlt : sponge.squeezePos < Fin.last (SpongeSize.R U) := by
        rw [Fin.lt_def, Fin.val_last]
        have := sponge.squeezePos.isLt
        omega
      apply ih
        (fun r : Vector U len × CanonicalDuplexSponge U =>
          cont (r.1.insertIdx 0 (squeezeAt (U := U) sponge.state sponge.squeezePos), r.2))
        (⟨sponge.state, 0, sponge.squeezePos + 1⟩ : CanonicalDuplexSponge U)
        qs cache rem hm hs hgood
      · intro k hk
        apply hno k
        simpa only [duplexOpQueryCount, hpos, ↓reduceIte, Fin.val_add_one_of_lt hlt] using hk
      · intro z hz answer he hg
        apply hrest (some (answer.1.insertIdx 0 (squeezeAt (U := U) sponge.state sponge.squeezePos),
          answer.2), z.2) ?_ _ rfl hg
        rw [duplexSqueeze_succ_of_ne sponge len hpos]
        simp only [bind_pure_comp, permWide, liftComp_map, statefulRawRun_map, support_map]
        exact ⟨z, hz, by simp only [he, Option.map_some]⟩

set_option backward.isDefEq.respectTransparency false in
/-- A nonempty squeeze with one initial boundary costs only the initial step's charge.
The remaining computation is arbitrary and retains its own continuation allowance. -/
theorem verifierMessageRawLogged_boundary_squeeze_bind_le
    (ambient : QueryImpl oSpec ProbComp) (stmt : StmtIn) (ε C : ℝ≥0∞) (len : ℕ)
    (cont : (Vector U (len + 1) × CanonicalDuplexSponge U) →
      OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (sponge : CanonicalDuplexSponge U) (qs : QState) (cache : Cache)
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (hm : qs.trΔ.MirrorsQueryLog qs.trace)
    (hs : HonestScanPrefix (DuplexSpongeFS.Hyb0Hyb1.forwardIndexNabla qs.trace qs.trΔ)
      stmt rem sponge.state)
    (hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U))
    (hno : ∀ k < duplexOpQueryCount (SpongeSize.R U) 1 len,
      ∀ i ∈ verifierMessageIdxList (pSpec := pSpec), exactFitBlocks (U := U)
        (δ := δ) i ≠ rem.length + k + 2)
    (hstep : ENNReal.ofReal (discreteTVDist
      ((simulateQ (verifierMessageCacheRawImpl false ambient)
        ((simulateQ loggingOracle
            (((d2sQueryStep (dsPermQuery sponge.state)).run qs).run)).run)).run cache)
      ((simulateQ (verifierMessageCacheRawImpl true ambient)
        ((simulateQ loggingOracle
            (((d2sQueryStep (dsPermQuery sponge.state)).run qs).run)).run)).run cache)) ≤ ε)
    (hrest : ∀ z ∈ support (statefulRawRun ambient (verifierMessageCacheRawImpl false ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.squeeze sponge (len + 1))) qs
            cache),
      ∀ answer, z.1 = some answer → ¬ BadEventDS.E z.2.1.trace →
      ENNReal.ofReal (discreteTVDist
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient) (cont answer)
            z.2.1 z.2.2)
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient) (cont answer)
            z.2.1 z.2.2)) ≤
      C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
                 (cont answer) z.2.1 z.2.2}[BadEventDS.E r.1.2.1.trace]) :
    ENNReal.ofReal (discreteTVDist
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.squeeze sponge (len + 1)) >>=
            cont) qs cache)
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn) (DuplexSponge.squeeze sponge (len + 1)) >>=
            cont) qs cache)) ≤
    ε + C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
                   (permWide (oSpec := oSpec) (StmtIn := StmtIn)
                   (DuplexSponge.squeeze sponge (len + 1)) >>= cont) qs cache}[BadEventDS.E
                   r.1.2.1.trace] := by
  rw [duplexSqueeze_succ_of_eq sponge len hpos, permWide_bind, permWide_query, bind_assoc]
  simp only [permWide_bind, permWide_pure, bind_assoc, pure_bind]
  apply verifierMessageRawLogged_query_bind_le ambient (dsPermQuery sponge.state) _
    qs cache ε C hstep
  intro first mid log midCache hp hgoodMid
  change CanonicalSpongeState U at first
  have hp' := Set.mem_image_of_mem (fun r => (r.1.1, r.2)) hp
  rw [← support_map, loggedRun_fst] at hp'
  have hraw := OracleComp.ProgramLogic.Relational.mem_support_of_mem_support_loggedRun
    (verifierMessageCacheRawImpl false ambient) cache _ hp
  have hm' := d2sQueryStep_mirrors (dsPermQuery sponge.state) qs hm _ hraw first mid rfl
  have hs' := d2sQueryStep_forward_scan sponge.state qs hm hs _ hraw first mid rfl hgoodMid
  have hone : 1 < (SpongeSize.R U) + 1 := by have := (SpongeSize.R_pos U); omega
  apply verifierMessageRawLogged_squeeze_bind_le ambient stmt C len
    (fun r : Vector U len × CanonicalDuplexSponge U =>
      cont (r.1.insertIdx 0 (squeezeAt (U := U) first 0), r.2))
    (⟨first, 0, (0 : Fin ((SpongeSize.R U) + 1)) + 1⟩ : CanonicalDuplexSponge U)
    mid midCache ((sponge.state, first) :: rem) hm' hs' hgoodMid
  · intro k hk i hi
    simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.zero_add,
      Nat.mod_eq_of_lt hone] at hk
    have hn := hno k hk i hi
    simp only [List.length_cons]
    omega
  · intro z hz answer he hg
    apply hrest (some (answer.1.insertIdx 0 (squeezeAt (U := U) first 0), answer.2), z.2)
      ?_ _ rfl hg
    rw [duplexSqueeze_succ_of_eq sponge len hpos, permWide_bind, permWide_query]
    change _ ∈ support ((simulateQ (verifierMessageCacheRawImpl false ambient)
      (((d2sQueryStep (dsPermQuery sponge.state)).run qs).run)).run cache >>= _)
    apply (mem_support_bind_iff _ _ _).mpr
    refine ⟨(some (first, mid), midCache), hp', ?_⟩
    change _ ∈ support (statefulRawRun ambient (verifierMessageCacheRawImpl false ambient)
      (permWide (oSpec := oSpec) (StmtIn := StmtIn)
        (DuplexSponge.squeeze
          (⟨first, 0, (0 : Fin ((SpongeSize.R U) + 1)) + 1⟩ : CanonicalDuplexSponge U) len
          >>= fun r => pure (r.1.insertIdx 0 (squeezeAt (U := U) first 0), r.2))) mid midCache)
    simp only [bind_pure_comp, permWide, liftComp_map, statefulRawRun_map, support_map]
    exact ⟨z, hz, by simp only [he, Option.map_some]⟩

set_option backward.isDefEq.respectTransparency false in
/-- A complete verifier message round contributes at most its own decoding bias.
The continuation starts with the next recorded round layout and inherited cache. -/
theorem inheritedVerifierMessage_logged_bind_le
    (decoderBias : Codec.DecoderBias codec)
    (ambient : QueryImpl oSpec ProbComp) (hnd : NondegenerateRounds pSpec)
    (j : pSpec.ChallengeIdx) (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn)
    (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) (sponge : CanonicalDuplexSponge U)
    (qs : QState) (cache : Cache)
    (layout : InheritedRoundLayout cap stmt π j.1.castSucc sponge qs)
    (hgood : ¬ BadEventDS.E qs.trace)
    (cont : (Vector U (verifierMessageSize (pSpec := pSpec) j) × CanonicalDuplexSponge U) →
      OracleComp (oSpec + duplexSpongeOracle StmtIn U) α)
    (C : ℝ≥0∞)
    (hrest : ∀ (answer : Vector U (verifierMessageSize (pSpec := pSpec) j) ×
          CanonicalDuplexSponge U)
        (next : QState) (cache' : Cache),
      InheritedRoundLayout cap stmt π j.1.succ answer.2 next → ¬ BadEventDS.E next.trace →
      ENNReal.ofReal (discreteTVDist
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient) (cont answer) next
            cache')
        (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient) (cont answer) next
            cache')) ≤
      C + Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
                 (cont answer) next cache'}[BadEventDS.E r.1.2.1.trace]) :
    ENNReal.ofReal (discreteTVDist
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.squeeze sponge (verifierMessageSize (pSpec := pSpec) j)) >>= cont)
        qs cache)
      (statefulRawLoggedRun ambient (verifierMessageCacheRawImpl true ambient)
        (permWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.squeeze sponge (verifierMessageSize (pSpec := pSpec) j)) >>= cont)
        qs cache)) ≤
    ENNReal.ofReal (decoderBias.bound j : ℝ) + C +
      Pr{let r ← statefulRawLoggedRun ambient (verifierMessageCacheRawImpl false ambient)
             (permWide (oSpec := oSpec) (StmtIn := StmtIn)
            (DuplexSponge.squeeze sponge (verifierMessageSize (pSpec := pSpec) j)) >>= cont) qs
             cache}[BadEventDS.E r.1.2.1.trace] := by
  have hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U) := by
    rw [layout.squeezeCursor, rateOnlySchedAt_eq_walkPos]
    exact walkPos_squeezeCursor_eq_rate hnd j
  have hlen : (chainRem layout.chain).length = roundEndBlock (U := U) (pSpec := pSpec)
    (δ := δ) j := by
    rw [chainRem_length, rateOnlyRoundEndBlock_eq_schedAt]
    exact layout.blockCount
  obtain ⟨out, hb, hj, _, _, hi, _⟩ := layout.verifierMessage_key hnd hgood
  have hstep :=
    verifierMessageCacheRaw_logged_boundary_le_fresh decoderBias ambient sponge.state
      qs out hb hi cache
  have hstep' : ENNReal.ofReal (discreteTVDist
      ((simulateQ (verifierMessageCacheRawImpl false ambient)
        ((simulateQ loggingOracle
            (((d2sQueryStep (dsPermQuery sponge.state)).run qs).run)).run)).run cache)
      ((simulateQ (verifierMessageCacheRawImpl true ambient)
        ((simulateQ loggingOracle
            (((d2sQueryStep (dsPermQuery sponge.state)).run qs).run)).run)).run cache)) ≤
      ENNReal.ofReal (decoderBias.bound j : ℝ) := by
    apply ENNReal.ofReal_le_ofReal
    refine hstep.trans ?_
    split
    · rw [hj]
    · exact NNReal.zero_le_coe
  generalize hsize : verifierMessageSize (pSpec := pSpec) j = size at cont hrest ⊢
  cases size with
  | zero => exact False.elim (hnd.verifierMessageSize_ne_zero j hsize)
  | succ len =>
    refine verifierMessageRawLogged_boundary_squeeze_bind_le ambient stmt _ C len cont sponge
      qs cache (chainRem layout.chain) layout.mirror (layout.scan hgood) hpos ?_ hstep' ?_
    · intro k hk
      have hend := rateOnlyRoundSqueezeEndBlock_eq_add (δ := δ) hnd j
      simp only [hsize, duplexOpQueryCount, eq_self, ite_true] at hend
      have hn := hno_squeeze (δ := δ) (i := j)
        (j := (chainRem layout.chain).length + k + 1) hnd (by omega) (by omega)
      simpa only [Nat.add_assoc] using hn
    · intro z hz answer he hg
      have hl := inheritedVerifierMessage_raw_layout false ambient hnd j cap stmt π
        sponge qs cache layout
      rw [hsize] at hl
      obtain ⟨nextLayout⟩ := hl z hz answer he
      exact hrest answer z.2.1 z.2.2 nextLayout hg

end DuplexSpongeFS.KeyLemma
