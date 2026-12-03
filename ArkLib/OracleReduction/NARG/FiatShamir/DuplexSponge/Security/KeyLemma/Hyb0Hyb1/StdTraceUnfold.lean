/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.ProverTransform
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Games
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GameNormalForms

/-!
# Entry-wise form of the `StdTrace` map

`d2sTraceSalted` ([CO25, §5.5]) as a fold of a one-entry handler, with its per-entry equations,
and the agreement of its codec gate and key remap with those of `Hyb₁`.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.Hyb0Hyb1

open Backtrack Lookahead DSTraceStorage TraceTransform ProverTransform

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type} [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [codec : Codec pSpec U]
  [∀ i, Fintype (pSpec.Message i)]
  {δ : ℕ}

noncomputable section

variable {T_H T_P Salt : Type} [SaltCodec U δ Salt]
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

/-- **[CO25, §5.5.1]** Item 4(a)v — the salted-FS trace entries emitted by one forward-`p` step: the
`tr_std` entries newly appended by `stdTraceHandlePQuery` (`st → st'`), line-4-remapped by
`stdTraceEntryToFSQuerySalted?` and tagged with the tag of the forward-`p` log entry. -/
noncomputable def stdTraceNewFSEntries
    (tag : SourceTag)
    (st st' : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec) :=
  (st'.trStd.drop st.trStd.length).filterMap fun e =>
    match stdTraceEntryToFSQuerySalted? (δ := δ) (StmtIn := StmtIn)
        (pSpec := pSpec) (U := U) (Salt := Salt) e with
    | none => none
    | some mapped => some (tag, ⟨.inr mapped.1, mapped.2⟩)

/-- **[CO25, §5.5.2]** One step of the `D2STrace` scan over a tagged DSFS log entry: ambient
entries are forwarded with their tag, `h` and `p⁻¹` entries are skipped, and a forward-`p` entry
runs `stdTraceHandlePQuery` and emits the salted remaps of the newly appended `tr_std` entries. -/
noncomputable def stdTraceStep
    (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (dsTrΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
    (depthBound : ℕ)
    (te : SourceTag × Sigma (oSpec + duplexSpongeOracle StmtIn U))
    (st : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    UnitSampleM U
      (StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) ×
        TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)) :=
  match te with
  | (tag, entry) =>
    match entry with
    | ⟨.inl query, response⟩ => pure (st, [(tag, ⟨.inl query, response⟩)])
    | ⟨.inr (.inr (.inl stateIn)), _stateOut⟩ => do
        let st' ← stdTraceHandlePQuery (δ := δ) (StmtIn := StmtIn) (n := n)
          (pSpec := pSpec) (U := U) dsTrace dsTrΔ h_trΔ depthBound stateIn st
        pure (st', stdTraceNewFSEntries (oSpec := oSpec) (δ := δ) (StmtIn := StmtIn)
          (pSpec := pSpec) (U := U) (Salt := Salt) tag st st')
    | _ => pure (st, [])

/-- **[CO25, §5.5.2]** The `D2STrace` scan: `stdTraceStep` folded over the tagged DSFS log,
threading the `StdTrace` accumulator and concatenating the emitted salted-FS entries in order.
This is the fold `d2sTraceSalted` runs (`d2sTraceSalted_eq_scan`). -/
noncomputable def stdTraceScan
    (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (dsTrΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
    (depthBound : ℕ) :
    TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U) →
      StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) →
      UnitSampleM U
        (StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) ×
          TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec))
  | [], st => pure (st, [])
  | te :: rest, st => do
      let r ← stdTraceStep (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P) (Salt := Salt)
        dsTrace dsTrΔ h_trΔ depthBound te st
      let r' ← stdTraceScan dsTrace dsTrΔ h_trΔ depthBound rest r.1
      pure (r'.1, r.2 ++ r'.2)

/-- **The `StdTrace` scan is a fold.**  The tail-recursive worker of `d2sTraceSalted` is the
`stdTraceScan` fold, with the running output accumulator `out` prepended to the fold's output. -/
theorem d2sTraceSalted_go_eq_scan
    (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (dsTrΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
    (depthBound : ℕ)
    (remaining : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U))
    (st : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (out : TaggedQueryLog (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)) :
    d2sTraceSalted.go (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P) (Salt := Salt)
        dsTrace dsTrΔ h_trΔ depthBound remaining st out
      = (do
          let r ← stdTraceScan (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
            (Salt := Salt)
            dsTrace dsTrΔ h_trΔ depthBound remaining st
          pure (out ++ r.2)) := by
  induction remaining generalizing st out with
  | nil => simp [d2sTraceSalted.go, stdTraceScan]
  | cons te rest ih =>
    obtain ⟨tag, q, r⟩ := te
    rcases q with q | q | q | q
    all_goals
      simp only [d2sTraceSalted.go, stdTraceScan, stdTraceStep, stdTraceNewFSEntries,
        pure_bind, bind_assoc, ih, List.append_assoc, List.nil_append]
    rfl

/-! ## The two codec-image predicates -/

omit [DecidableEq StmtIn] [SpongeUnit U] [SpongeSize U] in
/-- `StdTrace`'s `φ⁻¹` parser is literally the §5.8 codec-bridge parser applied to the
`BackTrack` output's round index and encoded-message prefix. -/
theorem stdTraceProverMessagesBefore?_eq_hybEncodedProverMessagesBefore?
    (q : StdTraceQuery (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    stdTraceProverMessagesBefore? (StmtIn := StmtIn) (pSpec := pSpec) (U := U) q
      = hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
          q.roundIdx q.encodedProverMessages :=
  rfl

omit [DecidableEq StmtIn] [SpongeUnit U] [SpongeSize U] in
/-- `StdTrace`'s Item 4(a)iii gate is exactly "the `φ⁻¹` parse succeeds". -/
theorem stdTraceInCodecImage_eq_isSome
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out
      = (hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
          out.roundIdx out.encodedProverMessages).isSome := by
  have hEq : stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out
      = (match hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
            out.roundIdx out.encodedProverMessages with
          | some _ => true
          | none => false) := rfl
  rw [hEq]
  cases hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
    out.roundIdx out.encodedProverMessages <;> rfl

omit [DecidableEq StmtIn] [SpongeUnit U] [SpongeSize U] in
/-- **The two codec-image predicates agree**: `stdTraceInCodecImage` ([CO25, §5.5.1 Item
4(a)iii]) and `d2sInCodecImagePredicate` ([CO25, §5.4 Items 4(d)/(e)]) are the same Boolean on
every `BackTrack` output. -/
theorem stdTraceInCodecImage_iff_d2sInCodecImagePredicate
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true
      ↔ d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true := by
  rw [stdTraceInCodecImage_eq_isSome]
  constructor
  · intro h
    obtain ⟨msgs, hmsgs⟩ := Option.isSome_iff_exists.mp h
    unfold d2sInCodecImagePredicate backtrackOutputProverMessagesInImage
    rw [List.all_eq_true]
    rintro ⟨j, hj⟩ -
    have hlt : j.1 < out.roundIdx.1 := of_decide_eq_true (List.mem_filter.mp hj).2
    simp only [proverMessageInSerializeImage, decide_eq_true_eq]
    exact ⟨msgs ⟨⟨j.1.1, hlt⟩, j.2⟩,
      hybEncodedProverMessagesBefore?_serialize (pSpec := pSpec) (U := U)
        out.roundIdx out.encodedProverMessages hmsgs j.1 j.2 hlt⟩
  · exact hybEncodedProverMessagesBefore?_isSome_of_d2sInCodecImagePredicate out

/-! ## The `gᵢ`-query key and the line-4 remap -/

/-- The `gᵢ`-query key `⟨i, (𝕩, τ̂, α̂_{<i})⟩` that `d2sQueryG` issues for a `BackTrack` output
([CO25, §5.4 Item 4(e)i], `ProverTransform.d2sHandleBacktrackSome`). -/
def backtrackOutputGKey
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    (i : pSpec.ChallengeIdx) × (gSpecInterface (U := U) StmtIn pSpec δ i).Query :=
  ⟨out.roundIdx, (out.stmt, out.salt, out.encodedProverMessages)⟩

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeSize U]
  [∀ i, Fintype (pSpec.Message i)] in
/-- The verifier-message query key retains all four fields of a successful BackTrack output. -/
theorem backtrackOutputGKey_injective : Function.Injective
    (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) := by
  intro a b hk
  rcases a with ⟨i, stmt, salt, msgs⟩
  rcases b with ⟨i', stmt', salt', msgs'⟩
  simp only [backtrackOutputGKey, Sigma.mk.injEq] at hk
  obtain ⟨rfl, hrest⟩ := hk
  have heq : (stmt, salt, msgs) = (stmt', salt', msgs') := eq_of_heq hrest
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  rfl

omit [DecidableEq StmtIn] [SpongeSize U] in
/-- **The two line-4 remaps agree entry-wise.**  `StdTrace`'s salted-FS remap of a `tr_std`
entry is `Hyb₁`'s line-4 remap of the `gSpec` log entry with key `backtrackOutputGKey` of the
entry's `BackTrack` output and answer the entry's `ρ̂ᵢ`. -/
theorem stdTraceEntryToFSQuerySalted?_eq_hyb1RemapEntry?
    (entry : StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    (stdTraceEntryToFSQuerySalted? (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
        (Salt := Salt) entry).map
        (fun m => (⟨.inr m.1, m.2⟩ : Sigma (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec)))
      = hyb1RemapEntry? (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          (δ := δ) (Salt := Salt)
          ⟨.inr (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
            entry.query), entry.response⟩ := by
  rcases hp : hybEncodedProverMessagesBefore? (pSpec := pSpec) (U := U)
      entry.query.roundIdx entry.query.encodedProverMessages with _ | mb <;>
    simp [stdTraceEntryToFSQuerySalted?, hyb1RemapEntry?, backtrackOutputGKey,
      stdTraceProverMessagesBefore?_eq_hybEncodedProverMessagesBefore?, hp]

omit [DecidableEq StmtIn] [SpongeSize U] in
/-- **Line-4 bridge, list form.**  The salted-FS entries emitted by a forward-`p` step are
exactly `Hyb₁`'s line-4 remap of the `gSpec` log entries the §5.4 oracle wrapper would have logged
for the same `tr_std` entries. -/
theorem stdTraceNewFSEntries_eq_hyb1Remap
    (tag : SourceTag)
    (st st' : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    stdTraceNewFSEntries (oSpec := oSpec) (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
        (Salt := Salt) tag st st'
      = (st'.trStd.drop st.trStd.length).filterMap fun e =>
          (hyb1RemapEntry? (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
            (δ := δ) (Salt := Salt)
            ⟨.inr (backtrackOutputGKey (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
              e.query), e.response⟩).map (fun m => (tag, m)) := by
  rw [stdTraceNewFSEntries]
  refine List.filterMap_congr fun e _ => ?_
  rw [← stdTraceEntryToFSQuerySalted?_eq_hyb1RemapEntry?]
  cases stdTraceEntryToFSQuerySalted? (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
    (Salt := Salt) e <;> rfl

/-! ## Branch equations for the forward-`p` handler -/

section Handler

variable (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
  (dsTrΔ : TraceNabla T_H T_P StmtIn U)
  (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
  (depthBound : ℕ) (stateIn : CanonicalSpongeState U)
  (st : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))

/-- `BackTrack` succeeded but the tuple fails the codec-image gate — entry skipped, state
unchanged ([CO25, §5.5.1 Item 4(a)iii]). -/
theorem stdTraceHandlePQuery_notInImage
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (h : backTrackFwd (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
        dsTrace dsTrΔ h_trΔ stateIn depthBound = .some out)
    (hImg : stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = false) :
    stdTraceHandlePQuery (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
        dsTrace dsTrΔ h_trΔ depthBound stateIn st = pure st := by
  simp [stdTraceHandlePQuery, stdTraceHandleBacktrackTuple, h, hImg]

/-- `tr_std^LA` hit: exactly one entry is appended to `tr_std`; the memo is unchanged
(Item 4(a)ivA). -/
theorem stdTraceHandlePQuery_memoHit
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    {rhoHat : Vector U (verifierMessageSize out.roundIdx)}
    (h : backTrackFwd (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
        dsTrace dsTrΔ h_trΔ stateIn depthBound = .some out)
    (hImg : stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (hMemo : lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
        st.trStdLA out = some rhoHat) :
    stdTraceHandlePQuery (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
        dsTrace dsTrΔ h_trΔ depthBound stateIn st
      = pure (st.appendEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out rhoHat) := by
  simp [stdTraceHandlePQuery, stdTraceHandleBacktrackTuple, stdTraceLookupOrLookAhead,
    h, hImg, hMemo]

/-- `tr_std^LA` miss: `LookAhead(tr_∇.p, s_in, i)` is consulted; both `err` and `noResult`
abort, and on `some ρ̂ᵢ` the entry is appended to both `tr_std` and `tr_std^LA`
(Items 4(a)ivB-D). -/
theorem stdTraceHandlePQuery_memoMiss
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (h : backTrackFwd (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
        dsTrace dsTrΔ h_trΔ stateIn depthBound = .some out)
    (hImg : stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (hMemo : lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
        st.trStdLA out = none) :
    stdTraceHandlePQuery (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
        dsTrace dsTrΔ h_trΔ depthBound stateIn st
      = (do
          let rhoHat? ← lookAhead (pSpec := pSpec) (U := U) dsTrΔ.p stateIn out.roundIdx
          match rhoHat? with
          | .err => failure
          | .noResult => failure
          | .some rhoHat =>
              pure (st.appendMemoAndEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
                out rhoHat)) := by
  simp only [stdTraceHandlePQuery, stdTraceHandleBacktrackTuple, stdTraceLookupOrLookAhead,
    h, hImg, hMemo, ite_true]
  rfl

end Handler

/-! ## Forward-`p` delta normal form -/

/-- Apply a forward-`p` delta to the `StdTrace` accumulator: `none` leaves it unchanged,
`some (e, false)` appends `e` to `tr_std` only (memo hit), `some (e, true)` appends it to both
`tr_std` and `tr_std^LA` (memo miss followed by a successful `LookAhead`). -/
def stdTraceApplyDelta
    (st : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (d : Option (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) × Bool)) :
    StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) :=
  match d with
  | none => st
  | some (e, false) => st.appendEntry e.query e.response
  | some (e, true) => st.appendMemoAndEntry e.query e.response

/-- The delta computed by one forward-`p` step of `StdTrace`: the (optional) new `tr_std` entry
together with a flag saying whether it must also be memoized in `tr_std^LA`.  Failure of this
computation is exactly a `StdTrace` abort. -/
noncomputable def stdTracePQueryDelta
    (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (dsTrΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
    (depthBound : ℕ) (stateIn : CanonicalSpongeState U)
    (st : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    UnitSampleM U
      (Option (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) × Bool)) :=
  match backTrackFwd (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
      dsTrace dsTrΔ h_trΔ stateIn depthBound with
  | .err => failure
  | .noResult => pure none
  | .some out =>
      if stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out then
        match lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
            st.trStdLA out with
        | some rhoHat => pure (some ({ query := out, response := rhoHat }, false))
        | none => do
            let rhoHat? ← lookAhead (pSpec := pSpec) (U := U) dsTrΔ.p stateIn out.roundIdx
            match rhoHat? with
            | .err => failure
            | .noResult => failure
            | .some rhoHat => pure (some ({ query := out, response := rhoHat }, true))
      else pure none

/-- **Forward-`p` normal form.**  One forward-`p` step either aborts or computes a delta and
applies it, appending at most one entry to `tr_std`. -/
theorem stdTraceHandlePQuery_eq_applyDelta
    (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
    (dsTrΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
    (depthBound : ℕ) (stateIn : CanonicalSpongeState U)
    (st : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)) :
    stdTraceHandlePQuery (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
        dsTrace dsTrΔ h_trΔ depthBound stateIn st
      = (do
          let d ← stdTracePQueryDelta (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec)
            (U := U) dsTrace dsTrΔ h_trΔ depthBound stateIn st
          pure (stdTraceApplyDelta (StmtIn := StmtIn) (pSpec := pSpec) (U := U) st d)) := by
  unfold stdTraceHandlePQuery stdTracePQueryDelta
  rcases hbt : backTrackFwd (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec) (U := U)
      dsTrace dsTrΔ h_trΔ stateIn depthBound with _ | _ | out
  · simp
  · simp [stdTraceApplyDelta]
  · by_cases hImg : stdTraceInCodecImage (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out
    · rcases hMemo : lookupStdTraceMemo (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          st.trStdLA out with _ | rhoHat
      · simp only [stdTraceHandleBacktrackTuple, stdTraceLookupOrLookAhead, hImg, hMemo,
          ite_true, bind_assoc]
        refine bind_congr fun rhoHat? => ?_
        cases rhoHat? <;> simp [stdTraceApplyDelta]
      · simp [stdTraceHandleBacktrackTuple, stdTraceLookupOrLookAhead, hImg, hMemo,
          stdTraceApplyDelta]
    · simp [stdTraceHandleBacktrackTuple, hImg, stdTraceApplyDelta]

/-! ## `d2sTraceSalted` as a fold with global parameters -/

/-- **`d2sTraceSalted` as a fold, with the globals made explicit.**  `d2sTraceSalted log` is the
`stdTraceScan` fold over `log` from the empty accumulator, with `dsTrace := dsTraceOfLog
log.untagged`, `dsTrΔ := stdTraceDelta dsTrace` and `depthBound := dsTrace.length + 1` read off
the full log. -/
theorem d2sTraceSalted_eq_scan
    (log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)) :
    d2sTraceSalted (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P) (Salt := Salt) log
      = (do
          let r ← stdTraceScan (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
            (Salt := Salt)
            (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) log.untagged)
            (stdTraceDelta (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (U := U)
              (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) log.untagged))
            (TraceNabla.ofQueryLogForwardOnly_isSubset _)
            ((dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn)
              (U := U) log.untagged).length + 1)
            log (⟨[], []⟩ :
              StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
          pure r.2) := by
  rw [d2sTraceSalted]
  exact (d2sTraceSalted_go_eq_scan _ _ _ _ _ _ _).trans (by simp)

/-! ## Structural consequences: counting, tags, ambient entries -/

omit [DecidableEq StmtIn] [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [∀ i, Fintype (pSpec.Message i)] in
/-- Applying a delta appends at most one entry to `tr_std`. -/
theorem stdTraceApplyDelta_trStd
    (st : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (d : Option (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) × Bool)) :
    (stdTraceApplyDelta (StmtIn := StmtIn) (pSpec := pSpec) (U := U) st d).trStd
      = st.trStd ++ (d.map Prod.fst).toList := by
  rcases d with _ | ⟨e, b⟩
  · simp [stdTraceApplyDelta]
  · cases b <;>
      simp [stdTraceApplyDelta, StdTraceState.appendEntry, StdTraceState.appendMemoAndEntry]

omit [DecidableEq StmtIn] [SpongeUnit U] [SpongeSize U] in
/-- The salted-FS entries emitted by a forward-`p` step are the line-4 remap of the delta. -/
theorem stdTraceNewFSEntries_applyDelta
    (tag : SourceTag)
    (st : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (d : Option (StdTraceEntry (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) × Bool)) :
    stdTraceNewFSEntries (oSpec := oSpec) (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
        (Salt := Salt) tag st
        (stdTraceApplyDelta (StmtIn := StmtIn) (pSpec := pSpec) (U := U) st d)
      = (d.map Prod.fst).toList.filterMap fun e =>
          match stdTraceEntryToFSQuerySalted? (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec)
              (U := U) (Salt := Salt) e with
          | none => none
          | some m => some (tag, (⟨.inr m.1, m.2⟩ :
              Sigma (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec))) := by
  rw [stdTraceNewFSEntries, stdTraceApplyDelta_trStd, List.drop_left]

section StepEquations

variable (dsTrace : QueryLog (duplexSpongeOracle StmtIn U))
  (dsTrΔ : TraceNabla T_H T_P StmtIn U)
  (h_trΔ : dsTrΔ.IsSubsetOfQueryLog dsTrace)
  (depthBound : ℕ) (tag : SourceTag)
  (st : StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))

/-- Ambient `oSpec` entries are forwarded verbatim, with their tag. -/
theorem stdTraceStep_oSpec (q : ι) (r : oSpec q) :
    stdTraceStep (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P) (Salt := Salt)
        dsTrace dsTrΔ h_trΔ depthBound (tag, ⟨.inl q, r⟩) st
      = pure (st, [(tag, ⟨.inl q, r⟩)]) := rfl

/-- `h`-queries are skipped. -/
theorem stdTraceStep_hash (q : StmtIn)
    (r : duplexSpongeOracle StmtIn U (.inl q)) :
    stdTraceStep (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P) (Salt := Salt)
        dsTrace dsTrΔ h_trΔ depthBound (tag, ⟨.inr (.inl q), r⟩) st
      = pure (st, []) := rfl

/-- `p⁻¹`-queries are skipped. -/
theorem stdTraceStep_permInv (s : CanonicalSpongeState U)
    (r : duplexSpongeOracle StmtIn U (.inr (.inr s))) :
    stdTraceStep (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P) (Salt := Salt)
        dsTrace dsTrΔ h_trΔ depthBound (tag, ⟨.inr (.inr (.inr s)), r⟩) st
      = pure (st, []) := rfl

/-- Forward-`p` entries go through `stdTraceHandlePQuery`; the newly appended `tr_std` entries
are line-4-remapped and tagged with the entry's own tag. -/
theorem stdTraceStep_forwardPerm (s : CanonicalSpongeState U)
    (r : duplexSpongeOracle StmtIn U (.inr (.inl s))) :
    stdTraceStep (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P) (Salt := Salt)
        dsTrace dsTrΔ h_trΔ depthBound (tag, ⟨.inr (.inr (.inl s)), r⟩) st
      = (do
          let st' ← stdTraceHandlePQuery (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec)
            (U := U) dsTrace dsTrΔ h_trΔ depthBound s st
          pure (st', stdTraceNewFSEntries (oSpec := oSpec) (δ := δ) (StmtIn := StmtIn)
            (pSpec := pSpec) (U := U) (Salt := Salt) tag st st')) := rfl

/-- Forward-`p` step in delta normal form: at most one salted-FS entry is emitted. -/
theorem stdTraceStep_forwardPerm_delta (s : CanonicalSpongeState U)
    (r : duplexSpongeOracle StmtIn U (.inr (.inl s))) :
    stdTraceStep (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P) (Salt := Salt)
        dsTrace dsTrΔ h_trΔ depthBound (tag, ⟨.inr (.inr (.inl s)), r⟩) st
      = (do
          let d ← stdTracePQueryDelta (δ := δ) (StmtIn := StmtIn) (n := n) (pSpec := pSpec)
            (U := U) dsTrace dsTrΔ h_trΔ depthBound s st
          pure (stdTraceApplyDelta (StmtIn := StmtIn) (pSpec := pSpec) (U := U) st d,
            (d.map Prod.fst).toList.filterMap fun e =>
              match stdTraceEntryToFSQuerySalted? (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec)
                  (U := U) (Salt := Salt) e with
              | none => none
              | some m => some (tag, (⟨.inr m.1, m.2⟩ :
                  Sigma (oSpec + fsVerifierMessageOracle (StmtIn × Salt) pSpec))))) := by
  rw [stdTraceStep_forwardPerm, stdTraceHandlePQuery_eq_applyDelta, bind_assoc]
  exact bind_congr fun d => by simp only [pure_bind, stdTraceNewFSEntries_applyDelta]

end StepEquations

/-! ## `runHybridTraceMap` -/

/-- **`runHybridTraceMap` on `d2sTraceSalted`.**  Running the §5.8 line-4 trace map in
`ProbComp` (interpreting the auxiliary `Unit →ₒ U` oracle uniformly) is the uniform
interpretation of the `stdTraceScan` fold. -/
theorem runHybridTraceMap_d2sTraceSalted [instSampleable : SampleableType U]
    (log : TaggedQueryLog (oSpec + duplexSpongeOracle StmtIn U)) :
    KeyLemma.runHybridTraceMap (instSampleable := instSampleable)
        (oSpec := oSpec) (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (Salt := Salt)
        (d2sTraceSalted (oSpec := oSpec) (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)
          (T_H := T_H) (T_P := T_P) (Salt := Salt)) log
      = simulateQ (d2sUnitSampleImpl (instSampleable := instSampleable) (U := U))
          ((do
            let r ← stdTraceScan (oSpec := oSpec) (δ := δ) (T_H := T_H) (T_P := T_P)
              (Salt := Salt)
              (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) log.untagged)
              (stdTraceDelta (T_H := T_H) (T_P := T_P) (StmtIn := StmtIn) (U := U)
                (dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn) (U := U) log.untagged))
              (TraceNabla.ofQueryLogForwardOnly_isSubset _)
              ((dsTraceOfLog (oSpec := oSpec) (StmtIn := StmtIn)
              (U := U) log.untagged).length + 1)
              log (⟨[], []⟩ :
              StdTraceState (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
            pure r.2)).run := by
  rw [KeyLemma.runHybridTraceMap, d2sTraceSalted_eq_scan]

end

end DuplexSpongeFS.Hyb0Hyb1
