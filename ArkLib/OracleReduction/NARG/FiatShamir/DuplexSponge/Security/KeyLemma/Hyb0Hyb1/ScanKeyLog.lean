/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.CacheOrder

/-!
# The key emission of the `StdTrace` scan

`stdTraceKeyLog` lists the verifier-message keys the `StdTrace` scan emits, as a pure function of
the real log. Under `¬E` its emission on a prefix does not depend on how the log continues.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.KeyLemma DuplexSpongeFS.ProverTransform DuplexSpongeFS.TraceTransform
open DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Hyb0Hyb1
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS

noncomputable section

/-! ## 1. The deterministic emission list -/

section KeyLog

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type} [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [codec : Codec pSpec U] [∀ i, Fintype (pSpec.Message i)] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- **What one real-log entry contributes to the `StdTrace` scan's `gSpec` log**: an ambient entry
contributes itself, and a forward-`p` entry the `gᵢ`-key `backtrackOutputGKey out` exactly when
`BackTrack` returns `.some out` with `out` passing the Item 4(a)iii codec-image gate; all else
contributes nothing. -/
def stdTraceKeyLogEntry
    (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (dsTrΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
    (depthBound : ℕ)
    (te : SourceTag × Sigma (oSpec + duplexSpongeOracle StmtIn U)) :
    Option (SourceTag × GhostLogEntry (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec)
      (U := U) (δ := δ)) :=
  match te with
  | (tag, ⟨.inl q, r⟩) => some (tag, .inl ⟨q, r⟩)
  | (tag, ⟨.inr (.inr (.inl stateIn)), _⟩) =>
      match backTrackFwd (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
          dsTrace dsTrΔ h_trΔ stateIn depthBound with
      | .some out =>
          if stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out then
            some (tag, .inr (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec)
              (U := U) out))
          else none
      | _ => none
  | _ => none

/-- **The `StdTrace` scan's emission list.**  A `GhostLog`-shaped, purely combinatorial function
of the real log: what the scan emits, minus the answers. -/
def stdTraceKeyLog
    (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (dsTrΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
    (depthBound : ℕ)
    (log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)) :
    GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) :=
  log.filterMap (stdTraceKeyLogEntry (oSpec := oSpec) (δ := δ) dsTrace dsTrΔ h_trΔ depthBound)

section Equations

variable (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
  (dsTrΔ : TraceNabla T_H T_P StmtIn U)
  (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
  (depthBound : ℕ) (tag : SourceTag)

@[simp] theorem stdTraceKeyLog_nil :
    stdTraceKeyLog (oSpec := oSpec) (δ := δ) (pSpec := pSpec) dsTrace dsTrΔ h_trΔ depthBound []
      = [] := rfl

/-- **The emission list splits along the log.**  This is what makes the prover phase and the
verifier phase of the trace law separable. -/
theorem stdTraceKeyLog_append
    (l₁ l₂ : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)) :
    stdTraceKeyLog (oSpec := oSpec) (δ := δ) (pSpec := pSpec) dsTrace dsTrΔ h_trΔ depthBound
        (l₁ ++ l₂)
      = stdTraceKeyLog (oSpec := oSpec) (δ := δ) (pSpec := pSpec) dsTrace dsTrΔ h_trΔ
          depthBound l₁
        ++ stdTraceKeyLog (oSpec := oSpec) (δ := δ) (pSpec := pSpec) dsTrace dsTrΔ h_trΔ
          depthBound l₂ :=
  List.filterMap_append ..

/-- One entry's emission, as a list. -/
theorem stdTraceKeyLog_singleton
    (te : SourceTag × Sigma (oSpec + duplexSpongeOracle StmtIn U)) :
    stdTraceKeyLog (oSpec := oSpec) (δ := δ) (pSpec := pSpec) dsTrace dsTrΔ h_trΔ depthBound [te]
      = (stdTraceKeyLogEntry (oSpec := oSpec) (δ := δ) (pSpec := pSpec) dsTrace dsTrΔ h_trΔ
          depthBound te).toList := by
  rw [stdTraceKeyLog, List.filterMap_cons]
  cases stdTraceKeyLogEntry (oSpec := oSpec) (δ := δ) (pSpec := pSpec) dsTrace dsTrΔ h_trΔ
      depthBound te <;> rfl

/-- Ambient entries are emitted verbatim. -/
@[simp] theorem stdTraceKeyLogEntry_oSpec (q : ι) (r : oSpec q) :
    stdTraceKeyLogEntry (oSpec := oSpec) (δ := δ) (pSpec := pSpec) dsTrace dsTrΔ h_trΔ
        depthBound
        (tag, ⟨.inl q, r⟩) = some (tag, .inl ⟨q, r⟩) := rfl

/-- `h`-queries emit nothing. -/
@[simp] theorem stdTraceKeyLogEntry_hash (q : StmtIn)
    (r : duplexSpongeOracle StmtIn U (.inl q)) :
    stdTraceKeyLogEntry (oSpec := oSpec) (δ := δ) (pSpec := pSpec) dsTrace dsTrΔ h_trΔ
        depthBound
        (tag, ⟨.inr (.inl q), r⟩) = none := rfl

/-- `p⁻¹`-queries emit nothing. -/
@[simp] theorem stdTraceKeyLogEntry_permInv (s : CanonicalSpongeState U)
    (r : duplexSpongeOracle StmtIn U (.inr (.inr s))) :
    stdTraceKeyLogEntry (oSpec := oSpec) (δ := δ) (pSpec := pSpec) dsTrace dsTrΔ h_trΔ
        depthBound
        (tag, ⟨.inr (.inr (.inr s)), r⟩) = none := rfl

end Equations

/-- **A forward-`p` entry's emission depends on the globals only through `BackTrack`**: two sets
of globals whose `BackTrack` agrees at the entry's start state emit the same thing there. -/
theorem stdTraceKeyLogEntry_perm_congr
    {dsTrace₁ dsTrace₂ : QueryLog (duplexSpongeOracle StmtIn U)}
    {dsTrΔ₁ dsTrΔ₂ : TraceNabla T_H T_P StmtIn U}
    {h₁ : dsTrΔ₁.IsSubsetOfQueryLog dsTrace₁} {h₂ : dsTrΔ₂.IsSubsetOfQueryLog dsTrace₂}
    {d₁ d₂ : ℕ} (tag : SourceTag) (s : CanonicalSpongeState U)
    (r : duplexSpongeOracle StmtIn U (.inr (.inl s)))
    (h : backTrackFwd (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
        dsTrace₁ dsTrΔ₁ h₁ s d₁
      = backTrackFwd (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
        dsTrace₂ dsTrΔ₂ h₂ s d₂) :
    stdTraceKeyLogEntry (oSpec := oSpec) (δ := δ) (pSpec := pSpec) dsTrace₁ dsTrΔ₁ h₁ d₁
        (tag, ⟨.inr (.inr (.inl s)), r⟩)
      = stdTraceKeyLogEntry (oSpec := oSpec) (δ := δ) (pSpec := pSpec) dsTrace₂ dsTrΔ₂ h₂ d₂
        (tag, ⟨.inr (.inr (.inl s)), r⟩) := by
  simp only [stdTraceKeyLogEntry, h]

end KeyLog

/-! ## 2. The scan's emission on a tagged real log -/

section ScanKeyLog

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type} [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [codec : Codec pSpec U] [∀ i, Fintype (pSpec.Message i)] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local notation "RealLogₗ" => TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)

/-- **The `StdTrace` scan's emission list against the globals of a raw duplex-sponge trace**
`tr`: `tr_∇ = stdTraceDelta tr` and depth bound `|tr| + 1` [CO25, §5.5.1]. -/
def scanKeyLogRaw (tr : QueryLog (duplexSpongeOracle StmtIn U)) (seg : RealLogₗ) :
    GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) :=
  stdTraceKeyLog (oSpec := oSpec) (δ := δ) (pSpec := pSpec) tr
    (stdTraceDelta (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (U := U) tr)
    (TraceNabla.ofQueryLogForwardOnly_isSubset _) (tr.length + 1) seg

/-- **The `StdTrace` scan's emission list on a *segment* of a tagged real log**, against the
`StdTrace` globals of the whole log `glob`. -/
def scanKeyLogOn (glob seg : RealLogₗ) :
    GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) :=
  scanKeyLogRaw (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec)
    (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) glob.untagged) seg

/-- **The `StdTrace` scan's emission list on a whole tagged real log.**  The coupling invariant's
key-log clause says this is the ghost's own log. -/
def scanKeyLog (l : RealLogₗ) :
    GhostLog (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) :=
  scanKeyLogOn (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) l l

/-- The emission splits along the segment. -/
theorem scanKeyLogRaw_append (tr : QueryLog (duplexSpongeOracle StmtIn U))
    (l₁ l₂ : RealLogₗ) :
    scanKeyLogRaw (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) tr (l₁ ++ l₂)
      = scanKeyLogRaw (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) tr l₁
        ++ scanKeyLogRaw (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) tr l₂ :=
  stdTraceKeyLog_append _ _ _ _ _ _

/-- The emission splits along the segment. -/
theorem scanKeyLogOn_append (glob l₁ l₂ : RealLogₗ) :
    scanKeyLogOn (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) glob (l₁ ++ l₂)
      = scanKeyLogOn (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) glob l₁
        ++ scanKeyLogOn (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) glob l₂ :=
  scanKeyLogRaw_append _ _ _

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- The duplex-sponge sub-trace splits along the tagged log. -/
theorem dsTraceOfLog_untagged_append' (l₁ l₂ : RealLogₗ) :
    dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) (l₁ ++ l₂).untagged
      = dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) l₁.untagged
        ++ dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) l₂.untagged := by
  simp [TaggedQueryLog.untagged, dsTraceOfLog]

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- The duplex-sponge sub-trace of a one-entry duplex-sponge segment. -/
theorem dsTraceOfLog_untagged_dsSingleton (tag : SourceTag)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (r : (duplexSpongeOracle StmtIn U).Range q) :
    dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (TaggedQueryLog.untagged [(tag, (⟨Sum.inr q, r⟩ :
          Sigma (oSpec + duplexSpongeOracle StmtIn U)))])
      = [(⟨q, r⟩ : Sigma (duplexSpongeOracle StmtIn U))] := rfl

/-- **The globals are read only through the duplex-sponge sub-trace.**  Two logs with the same
duplex-sponge part fix the same `StdTrace` globals, hence the same emission on any segment. -/
theorem scanKeyLogOn_congr_glob {glob₁ glob₂ : RealLogₗ} (seg : RealLogₗ)
    (h : dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) glob₁.untagged
      = dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) glob₂.untagged) :
    scanKeyLogOn (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) glob₁ seg
      = scanKeyLogOn (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) glob₂ seg :=
  congrArg (fun tr => scanKeyLogRaw (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) tr seg) h

/-! ### Ambient segments -/

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- An ambient occurrence leaves the `StdTrace` globals alone. -/
theorem dsTraceOfLog_untagged_ambientSegment (tag : SourceTag) (A : QueryLog oSpec) :
    dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (TaggedQueryLog.untagged (A.map fun e => (tag, (⟨Sum.inl e.1, e.2⟩ :
          Sigma (oSpec + duplexSpongeOracle StmtIn U))))) = [] := by
  simp [TaggedQueryLog.untagged, dsTraceOfLog, List.filterMap_map]

/-- **An ambient segment is forwarded verbatim.** -/
theorem scanKeyLogRaw_ambientSegment (tr : QueryLog (duplexSpongeOracle StmtIn U))
    (tag : SourceTag) (A : QueryLog oSpec) :
    scanKeyLogRaw (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) tr
        (A.map fun e => (tag, (⟨Sum.inl e.1, e.2⟩ :
          Sigma (oSpec + duplexSpongeOracle StmtIn U))))
      = A.map fun e => (tag, (Sum.inl e : GhostLogEntry (oSpec := oSpec) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U) (δ := δ))) := by
  simp [scanKeyLogRaw, stdTraceKeyLog, List.filterMap_map, Function.comp_def, stdTraceKeyLogEntry]

/-- **The emission after an ambient append.**  The old emission, followed by the appended
occurrences under the given tag: the globals do not move
(`dsTraceOfLog_untagged_ambientSegment`) and the scan forwards ambient entries verbatim. -/
theorem scanKeyLog_append_ambient (l : RealLogₗ) (tag : SourceTag) (A : QueryLog oSpec) :
    scanKeyLog (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec)
        (l ++ A.map fun e => (tag, (⟨Sum.inl e.1, e.2⟩ :
          Sigma (oSpec + duplexSpongeOracle StmtIn U))))
      = scanKeyLog (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) l
        ++ A.map fun e => (tag, (Sum.inl e : GhostLogEntry (oSpec := oSpec) (StmtIn := StmtIn)
            (pSpec := pSpec) (U := U) (δ := δ))) := by
  have hglob : dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
      (TaggedQueryLog.untagged (l ++ A.map fun e => (tag, (⟨Sum.inl e.1, e.2⟩ :
        Sigma (oSpec + duplexSpongeOracle StmtIn U)))))
      = dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) l.untagged := by
    rw [dsTraceOfLog_untagged_append', dsTraceOfLog_untagged_ambientSegment, List.append_nil]
  have hamb : scanKeyLogOn (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) l
      (A.map fun e => (tag, (⟨Sum.inl e.1, e.2⟩ :
        Sigma (oSpec + duplexSpongeOracle StmtIn U))))
      = A.map fun e => (tag, (Sum.inl e : GhostLogEntry (oSpec := oSpec) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U) (δ := δ))) :=
    scanKeyLogRaw_ambientSegment _ tag A
  rw [scanKeyLog, scanKeyLogOn_append,
    scanKeyLogOn_congr_glob (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) l hglob,
    scanKeyLogOn_congr_glob (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) _ hglob, hamb]
  rfl

end ScanKeyLog

/-! ## 3. Prefix stability -/

section Stable

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type} [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [codec : Codec pSpec U] [∀ i, Fintype (pSpec.Message i)] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]

local notation "RealLogₗ" => TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)

omit [∀ i, Fintype (pSpec.Message i)] in
/-- **Prefix stability with the `StdTrace` globals on both sides.**  The `BackTrack` call `StdTrace`
makes at a forward-`p` occurrence is the same whether the trace stops right after that
occurrence or continues. -/
theorem backTrackFwd_stdTrace_boundary
    {pre post : QueryLog (duplexSpongeOracle StmtIn U)}
    {σ y : CanonicalSpongeState U}
    (hE : ¬ E (pre ++ (⟨dsPermQuery σ, y⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) :: post)) :
    backTrackFwd (δ := δ) (pSpec := pSpec)
        (pre ++ (⟨dsPermQuery σ, y⟩ :
          Sigma (duplexSpongeOracle StmtIn U)) :: post)
        (stdTraceDelta (T_H := T_H) (T_P := T_P) _)
        (TraceNabla.ofQueryLogForwardOnly_isSubset _) σ
        ((pre ++ (⟨dsPermQuery σ, y⟩ :
          Sigma (duplexSpongeOracle StmtIn U)) :: post).length + 1)
      = backTrackFwd (δ := δ) (pSpec := pSpec) pre
        (stdTraceDelta (T_H := T_H) (T_P := T_P) _)
        (TraceNabla.ofQueryLogForwardOnly_isSubset _) σ (pre.length + 1) :=
  backTrackFwd_prefix_stable hE
    (forwardFirstCover_ofQueryLogForwardOnly (T_H := T_H) (T_P := T_P) _)
    (forwardFirstCover_ofQueryLogForwardOnly (T_H := T_H) (T_P := T_P) _)
    (Nat.lt_succ_self _) (Nat.lt_succ_self _)

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- `¬E` restricted along the tagged log. -/
theorem not_E_dsTraceOfLog_prefix {l₁ l₂ : RealLogₗ}
    (h : ¬ E (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) (l₁ ++ l₂).untagged)) :
    ¬ E (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) l₁.untagged) := by
  rw [dsTraceOfLog_untagged_append'] at h
  exact not_E_prefix h

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
/-- The duplex-sponge sub-trace of a one-entry forward-`p` segment. -/
theorem dsTraceOfLog_untagged_permSingleton (tag : SourceTag) {σ : CanonicalSpongeState U}
    (y : duplexSpongeOracle StmtIn U (dsPermQuery σ)) :
    dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (TaggedQueryLog.untagged [(tag, (⟨Sum.inr (dsPermQuery σ), y⟩ :
          Sigma (oSpec + duplexSpongeOracle StmtIn U)))])
      = [(⟨dsPermQuery σ, y⟩ : Sigma (duplexSpongeOracle StmtIn U))] := rfl

/-- **The emission at a single entry does not see how the log continues.** -/
theorem scanKeyLogOn_singleton_stable {pre post : RealLogₗ}
    (e : SourceTag × Sigma (oSpec + duplexSpongeOracle StmtIn U))
    (hE : ¬ E (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
      (pre ++ [e] ++ post).untagged)) :
    scanKeyLogOn (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) (pre ++ [e] ++ post) [e]
      = scanKeyLogOn (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) (pre ++ [e]) [e] := by
  obtain ⟨tag, ⟨q, r⟩⟩ := e
  rcases q with qa | qd
  · rfl
  rcases qd with x | σ | sOut
  · rfl
  case _ =>
    -- permutation: prefix stability at the boundary sends both calls to the prefix's
    have hbig : dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (pre ++ [(tag, (⟨Sum.inr (dsPermQuery σ), r⟩ :
          Sigma (oSpec + duplexSpongeOracle StmtIn U)))] ++ post).untagged
        = dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) pre.untagged
          ++ (⟨dsPermQuery σ, r⟩ : Sigma (duplexSpongeOracle StmtIn U)) ::
            dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) post.untagged := by
      rw [dsTraceOfLog_untagged_append', dsTraceOfLog_untagged_append',
        dsTraceOfLog_untagged_permSingleton]
      rw [List.append_assoc]
      rfl
    have hsmall : dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (pre ++ [(tag, (⟨Sum.inr (dsPermQuery σ), r⟩ :
          Sigma (oSpec + duplexSpongeOracle StmtIn U)))]).untagged
        = dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) pre.untagged
          ++ (⟨dsPermQuery σ, r⟩ : Sigma (duplexSpongeOracle StmtIn U)) :: [] := by
      rw [dsTraceOfLog_untagged_append', dsTraceOfLog_untagged_permSingleton]
    rw [scanKeyLogOn, scanKeyLogOn, hbig, hsmall, scanKeyLogRaw, scanKeyLogRaw]
    erw [stdTraceKeyLog_singleton, stdTraceKeyLog_singleton]
    refine congrArg Option.toList ?_
    refine stdTraceKeyLogEntry_perm_congr (oSpec := oSpec) (δ := δ) tag σ r ?_
    rw [backTrackFwd_stdTrace_boundary (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec)
        (hbig ▸ hE),
      backTrackFwd_stdTrace_boundary (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec)
        (post := []) (hsmall ▸ not_E_dsTraceOfLog_prefix (l₂ := post) hE)]
  · rfl

/-- **Prefix stability of the emission list.**  Under `¬E` of the whole log's duplex-sponge
trace, what the scan emits on a prefix is what it would emit if the log stopped there. -/
theorem scanKeyLogOn_prefix_stable :
    ∀ (pre post : RealLogₗ),
      ¬ E (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) (pre ++ post).untagged) →
      scanKeyLogOn (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) (pre ++ post) pre
        = scanKeyLog (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) pre := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil => intro post _; rfl
  | append_singleton pre' e ih =>
      intro post hE
      have hassoc : pre' ++ [e] ++ post = pre' ++ ([e] ++ post) := List.append_assoc ..
      have hEmid : ¬ E (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
          (TaggedQueryLog.untagged (pre' ++ [e]))) :=
        not_E_dsTraceOfLog_prefix (l₂ := post) hE
      rw [scanKeyLogOn_append, scanKeyLog, scanKeyLogOn_append,
        scanKeyLogOn_singleton_stable (T_H := T_H) (T_P := T_P) (δ := δ) (pSpec := pSpec) e hE]
      refine congrArg (· ++ _) ?_
      rw [hassoc, ih ([e] ++ post) (by rw [← hassoc]; exact hE)]
      exact (ih [e] hEmid).symm

end Stable

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
