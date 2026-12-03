/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostKeyLog
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostRestoreShape

/-!
# Restoring the trace and table clauses

How one step moves the trace, hash- and permutation-agreement, ambient and phase clauses of the
coupling invariant; an ambient step restores the whole invariant.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS
open OracleComp.RandomPermutation
open DuplexSpongeFS.TraceTransform

noncomputable section

/-! ## Table-level generalities -/

section TableGenerics

variable {T K V : Type} [DecidableEq K] [DecidableEq V] [LawfulTraceTable T K V]

/-- A forward lookup away from the inserted key is unaffected, in both directions. -/
lemma TraceTableOps.inlu_insert_eq_some_iff_of_ne (t : T) (k k' : K) (v v' : V)
    (hne : k' ≠ k) :
    TraceTableOps.inlu (TraceTableOps.insert t k v) k' = some v' ↔
      TraceTableOps.inlu t k' = some v' := by
  simp only [LawfulTraceTable.inlu_eq_some,
    ← TraceTableOps.mem_entries_iff_mem_toMultiSet, TraceTableOps.mem_entries_insert_iff,
    Prod.mk.injEq, hne, false_and, false_or]

end TableGenerics

/-! ## Log-level generalities

How the two projections the invariant reads — the duplex-sponge sub-trace and the ambient
sub-log — react to one appended log entry. -/

section LogGenerics

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] {U : Type} [SpongeUnit U] [SpongeSize U]

omit [VCVCompatible StmtIn] [SpongeUnit U] in
/-- A duplex-sponge occurrence extends the duplex-sponge sub-trace by itself. -/
lemma dsTraceOfLog_untagged_append_ds
    (log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)) (tag : SourceTag)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (r : (duplexSpongeOracle StmtIn U).Range q) :
    dsTraceOfLog (TaggedQueryLog.untagged (log ++ [(tag, ⟨.inr q, r⟩)]))
      = dsTraceOfLog (TaggedQueryLog.untagged log) ++ [⟨q, r⟩] := by
  simp [TaggedQueryLog.untagged, dsTraceOfLog]

omit [VCVCompatible StmtIn] [SpongeUnit U] in
/-- An ambient occurrence leaves the duplex-sponge sub-trace alone. -/
lemma dsTraceOfLog_untagged_append_ambient
    (log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)) (tag : SourceTag)
    (qa : ι) (r : oSpec.Range qa) :
    dsTraceOfLog (TaggedQueryLog.untagged (log ++ [(tag, ⟨.inl qa, r⟩)]))
      = dsTraceOfLog (TaggedQueryLog.untagged log) := by
  simp [TaggedQueryLog.untagged, dsTraceOfLog]

omit [VCVCompatible StmtIn] [SpongeUnit U] in
/-- A duplex-sponge occurrence leaves the ambient sub-log alone. -/
lemma realLogAmbient_append_ds
    (log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)) (tag : SourceTag)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (r : (duplexSpongeOracle StmtIn U).Range q) :
    realLogAmbient (log ++ [(tag, ⟨.inr q, r⟩)]) = realLogAmbient log := by
  simp [realLogAmbient]

omit [VCVCompatible StmtIn] [SpongeUnit U] in
/-- An ambient occurrence extends the ambient sub-log by itself. -/
lemma realLogAmbient_append_ambient
    (log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)) (tag : SourceTag)
    (qa : ι) (r : oSpec.Range qa) :
    realLogAmbient (log ++ [(tag, ⟨.inl qa, r⟩)]) = realLogAmbient log ++ [(tag, ⟨qa, r⟩)] := by
  simp [realLogAmbient]

end LogGenerics

/-! ## Anchor clauses from their local hypotheses -/

section AnchorClauses

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn : Type} [VCVCompatible StmtIn]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {st st' : GhostDS StmtIn pSpec U δ T_H T_P}
  {q : (duplexSpongeOracle StmtIn U).Domain}
  {r : (duplexSpongeOracle StmtIn U).Range q}

/-- **A recorded hash occurrence is the lookup at its statement**, from `mirror` and hash
functionality alone. -/
theorem hashLookup_of_mem_trace_anchored (hmir : st.trΔ.MirrorsQueryLog st.trace)
    (hfun : DuplexSpongeFS.Hyb0Hyb1.HashLogFunctional st.trace) (x : StmtIn)
    (cap : Vector U (SpongeSize.C U))
    (hmem :
      (⟨dsHashQuery x, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ st.trace) :
    TraceTableOps.inlu st.trΔ.h x = some cap := by
  refine (LawfulTraceTable.inlu_eq_some _ _ _).mpr ⟨?_, ?_⟩
  · exact (TraceTableOps.mem_entries_iff_mem_toMultiSet st.trΔ.h (x, cap)).1
      ((hmir.1 x cap).1 hmem)
  · intro w hw
    exact hfun x w cap
      ((hmir.1 x w).2 ((TraceTableOps.mem_entries_iff_mem_toMultiSet st.trΔ.h (x, w)).2 hw))
      hmem

end AnchorClauses

/-! ## The table clauses, generically -/

section Generic

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]

variable {st : GhostDS StmtIn pSpec U δ T_H T_P}
  {s : GhostState oSpec StmtIn pSpec U δ T_H T_P}
  {s' : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)}

omit [∀ i, DecidableEq (pSpec.Message i)]
   in
/-- **A recorded hash occurrence is the unique lookup at its statement.**  `mirror` puts the
occurrence into `tr_∇.h`, and `hashFunctional` upgrades that membership to a successful `inlu`. -/
lemma hashLookup_of_mem_trace (hlive : GhostRelLive st s s') (x : StmtIn)
    (cap : Vector U (SpongeSize.C U))
    (hmem : (⟨dsHashQuery x, cap⟩ : Sigma (duplexSpongeOracle StmtIn U)) ∈ st.trace) :
    TraceTableOps.inlu st.trΔ.h x = some cap := by
  exact hashLookup_of_mem_trace_anchored hlive.mirror hlive.hashFunctional x cap hmem

omit [∀ i, DecidableEq (pSpec.Message i)]
   in
/-- **A hash answer compatible with the index pins every recorded value at its statement.** -/
lemma hash_entry_eq_of_compatible (hlive : GhostRelLive st s s') (x : StmtIn)
    {cap : Vector U (SpongeSize.C U)}
    (hcompat : AnswerCompatible st.trΔ (dsHashQuery x) cap)
    (w : Vector U (SpongeSize.C U)) (hw : (x, w) ∈ TraceTableOps.entries st.trΔ.h) : w = cap := by
  have hmem := (hlive.mirror.1 x w).2 hw
  exact (hcompat w (hashLookup_of_mem_trace hlive x w hmem)).symm

omit [∀ i, DecidableEq (pSpec.Message i)]
   in
/-- **The hash cache and `tr_∇.h` still agree after a hash step.** -/
lemma hashAgree_insert (hlive : GhostRelLive st s s') (x : StmtIn)
    {cap : Vector U (SpongeSize.C U)}
    (hcompat : AnswerCompatible st.trΔ (dsHashQuery x) cap)
    (x' : StmtIn) (v' : Vector U (SpongeSize.C U)) :
    Function.update s'.lazy.hashCache x (some cap) x' = some v' ↔
      TraceTableOps.inlu (TraceTableOps.insert st.trΔ.h x cap) x' = some v' := by
  classical
  by_cases hx : x' = x
  · subst hx
    rw [Function.update_self]
    have hall := hash_entry_eq_of_compatible hlive x' hcompat
    simp only [Option.some.injEq, LawfulTraceTable.inlu_eq_some,
      ← TraceTableOps.mem_entries_iff_mem_toMultiSet, TraceTableOps.mem_entries_insert_iff,
      Prod.mk.injEq, true_and]
    grind
  · rw [Function.update_of_ne hx,
      TraceTableOps.inlu_insert_eq_some_iff_of_ne st.trΔ.h x x' cap v' hx]
    exact hlive.hashAgree x' v'

/-! ### The clauses that only need the two shapes -/

variable {st' : GhostDS StmtIn pSpec U δ T_H T_P}
  {u : GhostState oSpec StmtIn pSpec U δ T_H T_P}
  {t' : RealState (oSpec := oSpec) (StmtIn := StmtIn) (U := U)}
  {q : (duplexSpongeOracle StmtIn U).Domain}
  {r : (duplexSpongeOracle StmtIn U).Range q}

omit [∀ i, DecidableEq (pSpec.Message i)]
   in
/-- **Hash agreement after a step**: the real hash cache still reads `tr_∇.h`. -/
lemma hashAgree_of_step (hlive : GhostRelLive st s s')
    (hgn : st'.trΔ = nablaAfter st.trΔ q r) (hcompat : AnswerCompatible st.trΔ q r)
    (hrl : RealStepLazy s'.lazy t'.lazy q r) :
    ∀ (x : StmtIn) (v : Vector U (SpongeSize.C U)),
      t'.lazy.hashCache x = some v ↔ TraceTableOps.inlu st'.trΔ.h x = some v := by
  rw [hgn]
  rcases q with x0 | sIn | sOut
  · obtain ⟨hc, -⟩ := hrl
    intro x v
    rw [hc]
    exact hashAgree_insert hlive x0 hcompat x v
  · obtain ⟨hc, -⟩ := hrl
    intro x v
    rw [hc]
    exact hlive.hashAgree x v
  · obtain ⟨hc, -⟩ := hrl
    intro x v
    rw [hc]
    exact hlive.hashAgree x v

omit [∀ i, DecidableEq (pSpec.Message i)]
   in
/-- **Permutation agreement after a step**: the real dual table still holds exactly `tr_∇.p`'s
pairs. -/
lemma permAgree_of_step (hlive : GhostRelLive st s s')
    (hgn : st'.trΔ = nablaAfter st.trΔ q r) (hrl : RealStepLazy s'.lazy t'.lazy q r) :
    ∀ a b : CanonicalSpongeState U,
      (a, b) ∈ t'.lazy.permTrace.edges ↔ (a, b) ∈ TraceTableOps.entries st'.trΔ.p := by
  rw [hgn]
  rcases q with x0 | sIn | sOut
  · obtain ⟨-, he⟩ := hrl
    intro a b
    rw [he]
    exact hlive.permAgree a b
  · obtain ⟨-, he⟩ := hrl
    intro a b
    rw [he]
    change (a, b) ∈ (sIn, r) :: s'.lazy.permTrace.edges ↔
      (a, b) ∈ TraceTableOps.entries (TraceTableOps.insert st.trΔ.p sIn r)
    refine Iff.trans List.mem_cons (Iff.trans (or_congr Iff.rfl (hlive.permAgree a b)) ?_)
    exact (TraceTableOps.mem_entries_insert_iff st.trΔ.p sIn r (a, b)).symm
  · obtain ⟨-, he⟩ := hrl
    intro a b
    rw [he]
    change (a, b) ∈ (r, sOut) :: s'.lazy.permTrace.edges ↔
      (a, b) ∈ TraceTableOps.entries (TraceTableOps.insert st.trΔ.p r sOut)
    refine Iff.trans List.mem_cons (Iff.trans (or_congr Iff.rfl (hlive.permAgree a b)) ?_)
    exact (TraceTableOps.mem_entries_insert_iff st.trΔ.p r sOut (a, b)).symm

/-! ### The assembled invariant at an ambient step -/

omit [∀ i, DecidableEq (pSpec.Message i)]
   in
/-- **`GhostRel` is restored after one ambient step.**  The oracle wrapper, the pool and the two
tables are untouched; only the two logs grow, by the same occurrence under the same tag. -/
theorem ghostRelLive_of_ambient_step (hlive : GhostRelLive st s s')
    (hreach : GhostReachable u) {qa : ι}
    {ra : oSpec.Range qa} (hu : u = s.logAmbient ⟨qa, ra⟩)
    (hrlazy : t'.lazy = s'.lazy) (hrlog : t'.log = s'.log ++ [(s'.phase, ⟨.inl qa, ra⟩)])
    (hrph : t'.phase = s'.phase) (hds : s.ds = some st) :
    GhostRel u t' := by
  subst hu
  cases t' with
  | mk lazy log phase =>
    dsimp only at hrlazy hrlog hrph
    subst hrlazy
    subst hrlog
    subst hrph
    refine ⟨st, hds, { hlive with
      reachable := hreach, traceEq := ?_, ambientEq := ?_, keyLog := ?_ }⟩
    · rw [hlive.traceEq, dsTraceOfLog_untagged_append_ambient]
    · rw [ghostLogAmbient_logAmbient, hlive.ambientEq, realLogAmbient_append_ambient,
        hlive.phaseEq]
    · -- Key-log agreement: the `StdTrace` globals do not move and the scan forwards the ambient
      -- occurrence verbatim, which is exactly what `GhostState.logAmbient` records.
      have hamb := scanKeyLog_append_ambient (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec)
        s'.log s'.phase [(⟨qa, ra⟩ : Sigma oSpec)]
      simp only [List.map_cons, List.map_nil] at hamb
      rw [hamb, hlive.keyLog, ← hlive.phaseEq]
      rfl

end Generic

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
