/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostHistory
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb0Hyb1.GhostInvariant

/-!
# Delivered pools from reachable histories

On a good final trace, the reachable history determines each key's delivered rate blocks and
pending frontier, giving the pool-chain clauses of the coupling invariant.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1.GhostHistory
open DuplexSpongeFS.Backtrack DuplexSpongeFS.DSTraceStorage DuplexSpongeFS.Lookahead
open DuplexSpongeFS.Hyb0Hyb1 DuplexSpongeFS.KeyLemma.Hyb0Hyb1 DuplexSpongeFS.BadEventDS

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  {trace : QueryLog (duplexSpongeOracle StmtIn U)}
  {table : TraceNabla T_H T_P StmtIn U}

/-- On a clean trace, every recorded edge is the chain step of the mirrored table. -/
lemma recorded_chain_step (hE : ¬ E trace) (mirror : table.MirrorsQueryLog trace)
    {a b : CanonicalSpongeState U} (edge : HasPermEdge trace a b) :
    chainStep (U := U) table.p a = some b := by
  have lookup := inlu_p_eq_some_of_not_E trace table hE
    (isSubsetOfQueryLog_of_mirrorsQueryLog trace table mirror) ((mirror.2 a b).mp edge)
  exact chainStep_of_single
    ((successorCandidates_eq_singleton_iff_inlu table.p a b).mpr lookup)
    (no_self_loop_of_not_E trace hE edge)

/-- On a clean trace, a recorded rate-only path can be read in the mirrored table, with every
rate and its endpoint. -/
lemma source_path_readout (hE : ¬ E trace) (mirror : table.MirrorsQueryLog trace)
    {start finish : CanonicalSpongeState U} {rates : List (Vector U (SpongeSize.R U))}
    (path : RateOnlySourcePath trace start rates finish) :
    ChainStates (U := U) table.p start rates.length = some finish ∧
      ∀ j block, rates[j]? = some block →
        ∃ state, ChainStates (U := U) table.p start (j + 1) = some state ∧
          state.rateSegment = block := by
  induction path with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro j block h
    simp at h
  | @snoc rates state out path edge ih =>
    have step := recorded_chain_step hE mirror (Or.inl edge)
    have endpoint : ChainStates (U := U) table.p start (rates.length + 1) = some out := by
      rw [chainStates_succ, ih.1, Option.bind_some, step]
    refine ⟨by simpa using endpoint, ?_⟩
    intro j block h
    by_cases hj : j < rates.length
    · exact ih.2 j block (by simpa [List.getElem?_append, hj] using h)
    · have hlen : j < (rates ++ [out.rateSegment]).length :=
        List.getElem?_eq_some_iff.mp h |>.1
      have he : j = rates.length := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      subst j
      have hb : out.rateSegment = block := by simpa using h
      exact ⟨out, endpoint, hb⟩

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1.GhostHistory
open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS DuplexSpongeFS.Hyb0Hyb1
noncomputable section
section PopSplit

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [codec : Codec pSpec U] {δ : ℕ}

omit [SpongeSize U] [VCVCompatible U] [DecidableEq U] in
/-- `GhostTail.advance?` keeps the key, advances the block index by one and keeps the last
index `nextIdx + remaining`. -/
lemma advance?_sum {t t' : GhostTail StmtIn pSpec U δ}
    (h : t.advance? = some t') :
    t'.key = t.key ∧ t'.nextIdx = t.nextIdx + 1 ∧
      t'.nextIdx + t'.remaining = t.nextIdx + t.remaining := by
  obtain ⟨hk, hi, hr⟩ := GhostTail.advance?_spec h
  exact ⟨hk, hi, by omega⟩

omit [VCVCompatible U] in
/-- The keys of the residual list, with the consumed key in front, are a permutation of the keys
of the original list. -/
lemma popGhostTailByInput_keys_perm
    {cache : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))}
    {stateIn : CanonicalSpongeState U}
    {tail : GhostTail StmtIn pSpec U δ}
    {rest : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))}
    {α : Type} (f : GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) → α)
    (hpop : popGhostTailByInput cache stateIn = some (tail, rest)) :
    List.Perm (cache.map f) (f ⟨stateIn, tail⟩ :: rest.map f) := by
  obtain ⟨pre, suf, hcache, hrest⟩ :=
    popGhostTailByInput_decomposition cache stateIn tail rest hpop
  rw [hcache, hrest, List.map_append, List.map_append, List.map_cons]
  exact List.perm_middle

end PopSplit

/-! ## The two drawing faces, as facts about the carrier -/

section DrawFaces

variable {StmtIn : Type} [DecidableEq StmtIn] {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [codec : Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  {pool : BlockPool StmtIn pSpec U δ}
  {st st' : GhostDS StmtIn pSpec U δ T_H T_P}
  {sIn sOut : CanonicalSpongeState U} {b : Vector U (SpongeSize.R U)}

omit [VCVCompatible U] in
/-- **`GhostPoolConsistent` at the cache-pop face** (`ghostPop`): the consumed entry is replaced
by its advanced tail at the new output, and the pool grows by the block that entry named. -/
theorem ghostPoolConsistent_pop
    {tail : GhostTail StmtIn pSpec U δ}
    {cacheTail : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ))}
    (h : GhostPoolConsistent (T_H := T_H) (T_P := T_P) pool st)
    (hpop : popGhostTailByInput st.pendingP sIn = some (tail, cacheTail))
    (hpending : st'.pendingP =
      (match tail.advance? with
        | none => cacheTail
        | some successor => ⟨sOut, successor⟩ :: cacheTail)) :
    GhostPoolConsistent (T_H := T_H) (T_P := T_P)
      (Function.update pool tail.key (pool tail.key ++ [b])) st' := by
  classical
  obtain ⟨e₀, he₀, -, htail₀⟩ :=
    popGhostTailByInput_some_mem st.pendingP sIn tail cacheTail hpop
  have hundrawn : (pool tail.key).length = tail.nextIdx := by
    have hu := h.pendingUndrawn e₀ he₀; rw [htail₀] at hu; exact hu
  have hnd : (tail.key :: cacheTail.map (fun e => e.tail.key)).Nodup :=
    ((popGhostTailByInput_keys_perm (fun e => e.tail.key) hpop).nodup_iff).mp h.pendingKeysNodup
  have hne : ∀ e ∈ cacheTail, e.tail.key ≠ tail.key := by
    intro e he heq
    exact (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_map_of_mem he)
  have hsub := popGhostTailByInput_rest_subset st.pendingP sIn tail cacheTail hpop
  refine ⟨?_, ?_⟩
  · rw [hpending]
    apply forall_pending_advance
    · intro e he
      rw [Function.update_of_ne (hne e he)]
      exact h.pendingUndrawn e (hsub e he)
    · intro successor hadv
      obtain ⟨hkey, hidx, -⟩ := GhostTail.advance?_spec hadv
      change (Function.update pool tail.key (pool tail.key ++ [b]) successor.key).length
        = successor.nextIdx
      simp only [hkey, hidx, Function.update_self, List.length_append, List.length_singleton,
        hundrawn]
  · rw [hpending]
    rcases hadv : tail.advance? with _ | succ
    · exact (List.nodup_cons.mp hnd).2
    · obtain ⟨hk, -, -⟩ := advance?_sum hadv
      change (succ.key :: cacheTail.map (fun e => e.tail.key)).Nodup
      rw [hk]
      exact hnd

omit [VCVCompatible U] in
/-- **`GhostPoolConsistent` at the synthesis face** (`ghostSynthesis`): block `0` of an undrawn,
unpending key is drawn and its remaining `L_V(i) − 1` blocks become one pending tail. -/
theorem ghostPoolConsistent_synthesis
    {κ : GKey StmtIn pSpec U δ}
    (h : GhostPoolConsistent (T_H := T_H) (T_P := T_P) pool st)
    (hnil : pool κ = [])
    (hunpend : ∀ e ∈ st.pendingP, e.tail.key ≠ κ)
    (hpending : st'.pendingP =
      (match ghostTailOfCount? κ 1 (blockCount (U := U) (δ := δ) κ - 1) with
        | none => st.pendingP
        | some t => st.pendingP ++ [⟨sOut, t⟩])) :
    GhostPoolConsistent (T_H := T_H) (T_P := T_P)
      (Function.update pool κ (pool κ ++ [b])) st' := by
  classical
  have hold : ∀ e ∈ st.pendingP,
      (Function.update pool κ (pool κ ++ [b]) e.tail.key).length = e.tail.nextIdx := by
    intro e he
    rw [Function.update_of_ne (hunpend e he)]
    exact h.pendingUndrawn e he
  refine ⟨?_, ?_⟩
  · rw [hpending]
    apply forall_pending_counted _ _ _ _ _ _ hold
    intro tail htail
    obtain ⟨hkey, hidx, -⟩ := ghostTailOfCount?_spec htail
    change (Function.update pool κ (pool κ ++ [b]) tail.key).length = tail.nextIdx
    simp only [hkey, hidx, Function.update_self, hnil, List.nil_append, List.length_singleton]
  · rw [hpending]
    rcases hcnt : ghostTailOfCount? κ 1 (blockCount (U := U) (δ := δ) κ - 1) with _ | t
    · exact h.pendingKeysNodup
    · have hspec : t.key = κ := (ghostTailOfCount?_spec hcnt).1
      rw [List.map_append, List.map_cons, List.map_nil]
      refine (List.perm_append_singleton _ _).nodup_iff.mpr ?_
      refine List.nodup_cons.mpr ⟨?_, h.pendingKeysNodup⟩
      intro hmem
      obtain ⟨e, he, hkey⟩ := List.mem_map.mp hmem
      exact hunpend e he (by rw [hkey, hspec])

end DrawFaces

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1
open DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage
open DuplexSpongeFS.Backtrack DuplexSpongeFS.BadEventDS DuplexSpongeFS.Hyb0Hyb1
noncomputable section
variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [Codec pSpec U] {δ : ℕ}
  {T_H T_P : Type} [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
omit [VCVCompatible StmtIn]

local notation "DS" => GhostDS StmtIn pSpec U δ T_H T_P
local notation "GS" => GhostState oSpec StmtIn pSpec U δ T_H T_P
local notation "Key" => GKey StmtIn pSpec U δ
local notation "Pool" => BlockPool StmtIn pSpec U δ
local notation "Entry" => GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)
local notation "Tail" => GhostTail StmtIn pSpec U δ
local notation "keyOf" => backtrackOutputGKey (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)

omit [VCVCompatible StmtIn] [∀ i, Fintype (pSpec.Message i)]
  [∀ i, DecidableEq (pSpec.Message i)] [DecidableEq StmtIn] [DecidableEq U] in
/-- At the next undelivered index, a block draw appends exactly its returned block to the
pool. -/
lemma draw_at_frontier {κ : Key} {j : ℕ} {pool : Pool}
    {bp : Vector U (SpongeSize.R U) × Pool} (hj : j = (pool κ).length)
    (hdraw : bp ∈ support ((BlockPool.draw κ j).run pool)) :
    bp.2 = Function.update pool κ (pool κ ++ [bp.1]) := by
  rw [BlockPool.draw_eq, StateT.run_bind] at hdraw
  obtain ⟨p, hext, heq⟩ := (mem_support_bind_iff _ _ _).mp hdraw
  have heq' := (mem_support_pure_iff _ _).mp heq
  subst heq'
  obtain ⟨bs, hn, hs, hu⟩ := BlockPool.extend_run_structure hext
  have hone : bs.length = 1 := by omega
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hone
  have hread : p.1.getD j (Vector.replicate (SpongeSize.R U) (0 : U)) = b := by
    rw [hs, hj]
    simp [List.getD_eq_getElem?_getD]
  rw [hu, hread, hs]

omit [∀ i, DecidableEq (pSpec.Message i)] in
lemma GhostPoolConsistent.of_face (hnd : NondegenerateRounds pSpec)
    (st next : DS) (s : GS) (pool : Pool)
    (event : Sigma (duplexSpongeOracle StmtIn U))
    (h : GhostPoolConsistent (T_H := T_H) (T_P := T_P) s.pool st)
    (hb : BirthDeliveryLedger (T_H := T_H) (T_P := T_P) s.pool st)
    (hm : st.trΔ.MirrorsQueryLog st.trace) (hgood : ¬ E st.trace)
    (hhash : HashLogFunctional st.trace) (hf : DeliveryFace st s event next pool) :
    GhostPoolConsistent (T_H := T_H) (T_P := T_P) pool next := by
  rcases hf with ⟨hp, rfl, -⟩ | hpop | hsynth
  · exact ⟨fun e he => h.pendingUndrawn e (hp ▸ he), hp.symm ▸ h.pendingKeysNodup⟩
  · obtain ⟨input, output, tail, rest, bp, -, hpop, hbp, rfl, -, hp⟩ := hpop
    obtain ⟨e, he, -, ht⟩ := popGhostTailByInput_some_mem st.pendingP input tail rest hpop
    have hundrawn : tail.nextIdx = (s.pool tail.key).length := by
      have hi := h.pendingUndrawn e he
      rw [ht] at hi
      exact hi.symm
    rw [draw_at_frontier hundrawn hbp]
    exact ghostPoolConsistent_pop h hpop hp
  · obtain ⟨input, output, out, bp, -, -, hbt, himg, hin, -, hbp, rfl, -, hp⟩ := hsynth
    have hnil := BirthDeliveryLedger.synthesis_empty hnd s.pool st hb hm hgood hhash
      input out hbt hin
    have hindex : 0 = (s.pool (keyOf out)).length := by rw [hnil]; rfl
    rw [draw_at_frontier hindex hbp]
    refine ghostPoolConsistent_synthesis h hnil ?_ hp
    intro e he hkey
    have hnon := (hb.2 e he).1
    rw [hkey, hnil] at hnon
    exact hnon rfl

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- On a clean reachable state with a functional hash log, the pool is consistent with the
pending references (`GhostPoolConsistent`). -/
lemma GhostReachable.allocation {s : GS} (hs : GhostReachable s)
    (hnd : NondegenerateRounds pSpec) :
    ∀ (st : DS), s.ds = some st → ¬ E st.trace → HashLogFunctional st.trace →
      GhostPoolConsistent (T_H := T_H) (T_P := T_P) s.pool st := by
  apply hs.native_invariant (fun st pool => ¬ E st.trace → HashLogFunctional st.trace →
    GhostPoolConsistent (T_H := T_H) (T_P := T_P) pool st)
  · intro hgood hhash
    constructor
    · intro e he; exact (List.not_mem_nil he).elim
    · simp
  · intro impl st s hds history ih q z hz next hn hgood hhash
    obtain ⟨ht, hf⟩ := deliveryFace_of_support impl q st s hds hz hn
    have hpreGood : ¬ E st.trace := fun he => hgood (ht ▸ E_mono_append st.trace [⟨q, z.1⟩] he)
    have hpreHash := (history.table_invariants st hds).2.2
    obtain ⟨hm, hledger⟩ := history.ledger st hds
    exact GhostPoolConsistent.of_face hnd st next s z.2.pool ⟨q, z.1⟩
      (ih hpreGood hpreHash) hledger hm hpreGood hpreHash hf

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- One ghost step on a clean trace preserves `PendingFrontiers` of the pending inputs. -/
lemma pendingFrontiers_of_face (st next : DS) (s : GS) (pool : Pool)
    (event : Sigma (duplexSpongeOracle StmtIn U))
    (h : GhostHistory.PendingFrontiers st.trace (st.pendingP.map (·.stateIn)))
    (hm : st.trΔ.MirrorsQueryLog st.trace)
    (ht : next.trace = st.trace ++ [event]) (hgood : ¬ E next.trace)
    (hf : DeliveryFace st s event next pool) :
    GhostHistory.PendingFrontiers next.trace (next.pendingP.map (·.stateIn)) := by
  rcases hf with ⟨hp, -, hpop⟩ | hpop | hsynth
  · rw [hp, ht]
    rcases event with ⟨stmt | input | output, answer⟩
    · exact h.hash stmt answer
    · apply h.forward_survivors (List.Sublist.refl _)
      intro hi
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hi
      exact (popGhostTailByInput_eq_none_iff _ _ |>.mp (hpop input answer rfl)) e he heq
    · exact h.inverse output answer (ht ▸ hgood)
  · obtain ⟨input, output, tail, rest, bp, rfl, hpop, -, -, -, hp⟩ := hpop
    obtain ⟨pre, post, hc, hr⟩ :=
      popGhostTailByInput_decomposition st.pendingP input tail rest hpop
    have hsub : (rest.map (·.stateIn)).Sublist (st.pendingP.map (·.stateIn)) := by
      rw [hc, hr]
      exact (List.Sublist.refl pre).append (List.sublist_cons_self ⟨input, tail⟩ post) |>.map _
    have hperm := popGhostTailByInput_keys_perm (fun e => e.stateIn) hpop
    have hnd : (input :: rest.map (·.stateIn)).Nodup := hperm.nodup_iff.mp h.distinct
    have hin : input ∈ st.pendingP.map (·.stateIn) :=
      hperm.mem_iff.mpr (by simp)
    have hh := h.forward hsub (List.nodup_cons.mp hnd).1
      (h.unseen input hin output) (ht ▸ hgood)
    rw [hp, ht]
    cases ha : tail.advance?
    · exact hh.1
    · exact hh.2
  · obtain ⟨input, output, out, bp, rfl, hpop, -, -, hinlu, -, -, -, -, hp⟩ := hsynth
    have hpreGood : ¬ E st.trace := by
      intro he
      exact hgood (ht ▸ E_mono_append st.trace [⟨dsPermQuery input, output⟩] he)
    have hfresh : ¬ HasPermEdge st.trace input output := by
      intro he
      have hsome := inlu_p_eq_some_of_not_E st.trace st.trΔ hpreGood
        (isSubsetOfQueryLog_of_mirrorsQueryLog _ _ hm) ((hm.2 input output).mp he)
      simp [hinlu] at hsome
    have hremoved : input ∉ st.pendingP.map (·.stateIn) := by
      intro hi
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hi
      exact (popGhostTailByInput_eq_none_iff _ _ |>.mp hpop) e he heq
    have hh := h.forward (List.Sublist.refl _) hremoved hfresh (ht ▸ hgood)
    rw [hp, ht]
    cases ha : ghostTailOfCount? (keyOf out) 1
        (blockCount (U := U) (δ := δ) (keyOf out) - 1)
    · exact hh.1
    · simp only [List.map_append, List.map_cons, List.map_nil]
      exact hh.2.perm (List.perm_append_singleton _ _).symm

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- Every live clean execution has pairwise distinct, unqueried pending frontiers. -/
lemma GhostReachable.frontiers {s : GS} (hs : GhostReachable s) :
    ∀ (st : DS), s.ds = some st → ¬ E st.trace →
      GhostHistory.PendingFrontiers st.trace (st.pendingP.map (·.stateIn)) := by
  apply hs.native_invariant (fun st _ => ¬ E st.trace →
    GhostHistory.PendingFrontiers st.trace (st.pendingP.map (·.stateIn)))
  · intro hgood
    refine ⟨by simp, ?_, ?_⟩ <;> simp
  · intro impl st s hds history ih q z hz next hn hgood
    obtain ⟨ht, hf⟩ := deliveryFace_of_support impl q st s hds hz hn
    have hpreGood : ¬ E st.trace := fun he => hgood (ht ▸ E_mono_append st.trace [⟨q, z.1⟩] he)
    exact pendingFrontiers_of_face st next s z.2.pool ⟨q, z.1⟩
      (ih hpreGood) (history.table_invariants st hds).1 ht hgood hf

/-- A recorded source firing of `κ` and a rate-only path from it delivering exactly `rates`. -/
def ExactJourney (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (κ : Key) (rates : List (Vector U (SpongeSize.R U))) (finish : CanonicalSpongeState U) : Prop :=
  ∃ start out, keyOf out = κ ∧ RecordedSourceFiring T_H T_P out trace start ∧
    RateOnlySourcePath trace start rates finish

omit [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] [VCVCompatible U] in
lemma ExactJourney.append {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {κ : Key} {rates : List (Vector U (SpongeSize.R U))} {finish : CanonicalSpongeState U}
    (h : ExactJourney (T_H := T_H) (T_P := T_P) trace κ rates finish)
    (post : QueryLog (duplexSpongeOracle StmtIn U)) :
    ExactJourney (T_H := T_H) (T_P := T_P) (trace ++ post) κ rates finish := by
  obtain ⟨start, out, hk, hs, hp⟩ := h
  exact ⟨start, out, hk, hs.append post, hp.mono (List.subset_append_left _ _)⟩

omit [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] [VCVCompatible U] in
lemma ExactJourney.advance {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {κ : Key} {rates : List (Vector U (SpongeSize.R U))} {finish : CanonicalSpongeState U}
    (h : ExactJourney (T_H := T_H) (T_P := T_P) trace κ rates finish)
    (answer : CanonicalSpongeState U) :
    ExactJourney (T_H := T_H) (T_P := T_P)
      (trace ++ [⟨dsPermQuery finish, answer⟩]) κ (rates ++ [answer.rateSegment]) answer := by
  obtain ⟨start, out, hk, hs, hp⟩ := h
  exact ⟨start, out, hk, hs.append _, hp.append_edge answer⟩

/-- Every drawn key's blocks are the rates of an exact journey (ending at the frontier for a
pending key), within budget, and an unfinished key still has a pending reference. -/
structure PoolHistory (pool : Pool) (st : DS) : Prop where
  drawn : ∀ κ, pool κ ≠ [] → ∃ finish,
    ExactJourney (T_H := T_H) (T_P := T_P) st.trace κ (pool κ) finish
  pending : ∀ e ∈ st.pendingP,
    ExactJourney (T_H := T_H) (T_P := T_P) st.trace e.tail.key (pool e.tail.key) e.stateIn
  bounded : ∀ κ, (pool κ).length ≤ blockCount (U := U) (δ := δ) κ
  unfinished : ∀ κ, pool κ ≠ [] → (pool κ).length < blockCount (U := U) (δ := δ) κ →
    ∃ e ∈ st.pendingP, e.tail.key = κ

omit [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible U] in
lemma PoolHistory.pop (st next : DS) (pool : Pool) (input output : CanonicalSpongeState U)
    (tail : Tail) (rest : List Entry) (b : Vector U (SpongeSize.R U))
    (h : PoolHistory (T_H := T_H) (T_P := T_P) pool st)
    (ha : GhostPoolConsistent (T_H := T_H) (T_P := T_P) pool st)
    (hb : BirthDeliveryLedger (T_H := T_H) (T_P := T_P) pool st)
    (hpop : popGhostTailByInput st.pendingP input = some (tail, rest))
    (ht : next.trace = st.trace ++ [⟨dsPermQuery input, output⟩])
    (hrate : output.rateSegment = b)
    (hp : next.pendingP = match tail.advance? with
      | none => rest | some successor => ⟨output, successor⟩ :: rest) :
    PoolHistory (T_H := T_H) (T_P := T_P)
      (Function.update pool tail.key (pool tail.key ++ [b])) next := by
  obtain ⟨entry, he, hi, htail⟩ := popGhostTailByInput_some_mem st.pendingP input tail rest hpop
  have hpath := h.pending entry he
  have hbudget := (hb.2 entry he).2.2.1
  have hindex := ha.pendingUndrawn entry he
  rw [htail] at hpath hbudget hindex
  rw [hi] at hpath
  have hnd := (popGhostTailByInput_keys_perm (fun e => e.tail.key) hpop).nodup_iff.mp
    ha.pendingKeysNodup
  have hother : ∀ e ∈ rest, e.tail.key ≠ tail.key := by
    intro e he hk
    exact (List.nodup_cons.mp hnd).1 (hk ▸ List.mem_map_of_mem he)
  have hnew : ExactJourney (T_H := T_H) (T_P := T_P) next.trace tail.key
      (pool tail.key ++ [b]) output := by
    rw [ht, ← hrate]
    exact hpath.advance output
  have hhold : ∀ e ∈ rest,
      ExactJourney (T_H := T_H) (T_P := T_P) next.trace e.tail.key
        (Function.update pool tail.key (pool tail.key ++ [b]) e.tail.key) e.stateIn := by
    intro e he
    rw [Function.update_of_ne (hother e he), ht]
    exact (h.pending e (popGhostTailByInput_rest_subset _ _ _ _ hpop e he)).append _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro κ hn
    by_cases hk : κ = tail.key
    · subst κ
      exact ⟨output, by simpa only [Function.update_self] using hnew⟩
    · rw [Function.update_of_ne hk] at hn ⊢
      obtain ⟨finish, hf⟩ := h.drawn κ hn
      exact ⟨finish, by rw [ht]; exact hf.append _⟩
  · rw [hp]
    apply forall_pending_advance _ _ _ _ hhold
    intro successor hs
    obtain ⟨hk, -, -⟩ := GhostTail.advance?_spec hs
    change ExactJourney (T_H := T_H) (T_P := T_P) next.trace successor.key
      (Function.update pool tail.key (pool tail.key ++ [b]) successor.key) output
    simpa only [hk, Function.update_self] using hnew
  · intro κ
    by_cases hk : κ = tail.key
    · subst κ
      simp only [Function.update_self, List.length_append, List.length_singleton]
      omega
    · rw [Function.update_of_ne hk]; exact h.bounded κ
  · intro κ hn hlt
    by_cases hk : κ = tail.key
    · subst κ
      simp only [Function.update_self, List.length_append, List.length_singleton] at hlt
      cases hs : tail.advance? with
      | none =>
        have hz : tail.remaining = 0 := (advance?_eq_none_iff).mp hs
        omega
      | some successor =>
        refine ⟨⟨output, successor⟩, ?_, (GhostTail.advance?_spec hs).1⟩
        rw [hp, hs]; exact List.mem_cons_self
    · rw [Function.update_of_ne hk] at hn hlt
      obtain ⟨e, he, hekey⟩ := h.unfinished κ hn hlt
      have htailne : e.tail ≠ tail := by
        intro heq; exact hk (hekey.symm.trans (congrArg GhostTail.key heq))
      have hr := mem_rest_of_popGhostTailByInput _ _ _ _ hpop e he htailne
      refine ⟨e, ?_, hekey⟩
      rw [hp]
      cases tail.advance? <;> simp [hr]

omit [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)] [VCVCompatible U] in
lemma PoolHistory.synthesis (st next : DS) (pool : Pool)
    (input output : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (b : Vector U (SpongeSize.R U))
    (h : PoolHistory (T_H := T_H) (T_P := T_P) pool st)
    (hm : st.trΔ.MirrorsQueryLog st.trace)
    (hbt : backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv input
      (st.trace.length + 1) = .some out)
    (hnil : pool (keyOf out) = [])
    (hunpend : ∀ e ∈ st.pendingP, e.tail.key ≠ keyOf out)
    (hcount : 0 < blockCount (U := U) (δ := δ) (keyOf out))
    (ht : next.trace = st.trace ++ [⟨dsPermQuery input, output⟩])
    (hrate : output.rateSegment = b)
    (hp : next.pendingP = match ghostTailOfCount? (keyOf out) 1
        (blockCount (U := U) (δ := δ) (keyOf out) - 1) with
      | none => st.pendingP | some tail => st.pendingP ++ [⟨output, tail⟩]) :
    PoolHistory (T_H := T_H) (T_P := T_P)
      (Function.update pool (keyOf out) (pool (keyOf out) ++ [b])) next := by
  have hnew : ExactJourney (T_H := T_H) (T_P := T_P) next.trace (keyOf out) [b] output := by
    rw [ht, ← hrate]
    exact ⟨input, out, rfl, RecordedSourceFiring.of_query st.trace st.trΔ st.h_inv
      (ForwardFirstCover.of_mirrorsQueryLog hm) input output out hbt,
      RateOnlySourcePath.nil.append_edge output⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro κ hn
    by_cases hk : κ = keyOf out
    · subst κ
      exact ⟨output, by simpa only [Function.update_self, hnil, List.nil_append] using hnew⟩
    · rw [Function.update_of_ne hk] at hn ⊢
      obtain ⟨finish, hf⟩ := h.drawn κ hn
      exact ⟨finish, by rw [ht]; exact hf.append _⟩
  · rw [hp]
    apply forall_pending_counted
    · intro e he
      rw [Function.update_of_ne (hunpend e he), ht]
      exact (h.pending e he).append _
    · intro tail hc
      have hk := (ghostTailOfCount?_spec hc).1
      change ExactJourney (T_H := T_H) (T_P := T_P) next.trace tail.key
        (Function.update pool (keyOf out) (pool (keyOf out) ++ [b]) tail.key) output
      simpa only [hk, Function.update_self, hnil, List.nil_append] using hnew
  · intro κ
    by_cases hk : κ = keyOf out
    · subst κ
      simp only [Function.update_self, hnil, List.nil_append, List.length_singleton]
      exact hcount
    · rw [Function.update_of_ne hk]; exact h.bounded κ
  · intro κ hn hlt
    by_cases hk : κ = keyOf out
    · subst κ
      simp only [Function.update_self, hnil, List.nil_append, List.length_singleton] at hlt
      cases hc : ghostTailOfCount? (keyOf out) 1
          (blockCount (U := U) (δ := δ) (keyOf out) - 1) with
      | none =>
        have hz : blockCount (U := U) (δ := δ) (keyOf out) - 1 = 0 := by
          cases hh : blockCount (U := U) (δ := δ) (keyOf out) - 1 <;>
            simp [ghostTailOfCount?, hh] at hc ⊢
        omega
      | some tail =>
        refine ⟨⟨output, tail⟩, ?_, (ghostTailOfCount?_spec hc).1⟩
        rw [hp, hc]; exact List.mem_append_right _ (by simp)
    · rw [Function.update_of_ne hk] at hn hlt
      obtain ⟨e, he, hekey⟩ := h.unfinished κ hn hlt
      refine ⟨e, ?_, hekey⟩
      rw [hp]
      cases ghostTailOfCount? (keyOf out) 1
          (blockCount (U := U) (δ := δ) (keyOf out) - 1) <;> simp [he]

omit [∀ i, DecidableEq (pSpec.Message i)] in
lemma PoolHistory.of_face (hnd : NondegenerateRounds pSpec)
    (st next : DS) (s : GS) (pool : Pool)
    (event : Sigma (duplexSpongeOracle StmtIn U))
    (h : PoolHistory (T_H := T_H) (T_P := T_P) s.pool st)
    (ha : GhostPoolConsistent (T_H := T_H) (T_P := T_P) s.pool st)
    (hb : BirthDeliveryLedger (T_H := T_H) (T_P := T_P) s.pool st)
    (hm : st.trΔ.MirrorsQueryLog st.trace) (hgood : ¬ E st.trace)
    (hhash : HashLogFunctional st.trace)
    (ht : next.trace = st.trace ++ [event]) (hf : DeliveryFace st s event next pool) :
    PoolHistory (T_H := T_H) (T_P := T_P) pool next := by
  rcases hf with ⟨hp, rfl, -⟩ | hpop | hsynth
  · refine ⟨?_, ?_, h.bounded, ?_⟩
    · intro κ hn
      obtain ⟨finish, hj⟩ := h.drawn κ hn
      exact ⟨finish, by rw [ht]; exact hj.append _⟩
    · intro e he
      rw [ht]
      exact (h.pending e (hp ▸ he)).append _
    · intro κ hn hl
      obtain ⟨e, he, hk⟩ := h.unfinished κ hn hl
      exact ⟨e, hp ▸ he, hk⟩
  · obtain ⟨input, output, tail, rest, bp, rfl, hpop, hbp, rfl, hrate, hp⟩ := hpop
    obtain ⟨e, he, -, htail⟩ := popGhostTailByInput_some_mem st.pendingP input tail rest hpop
    have hi : tail.nextIdx = (s.pool tail.key).length := by
      have hi := ha.pendingUndrawn e he; rw [htail] at hi; exact hi.symm
    rw [draw_at_frontier hi hbp]
    exact h.pop st next s.pool input output tail rest bp.1 ha hb hpop ht hrate hp
  · obtain ⟨input, output, out, bp, rfl, -, hbt, -, hin, hcount, hbp, rfl, hrate, hp⟩ := hsynth
    have hnil := BirthDeliveryLedger.synthesis_empty hnd s.pool st hb hm hgood hhash
      input out hbt hin
    have hi : 0 = (s.pool (keyOf out)).length := by rw [hnil]; rfl
    rw [draw_at_frontier hi hbp]
    refine h.synthesis st next s.pool input output out bp.1 hm hbt hnil ?_ hcount ht hrate hp
    intro e he hekey
    have hnon := (hb.2 e he).1
    rw [hekey, hnil] at hnon
    exact hnon rfl

omit [∀ i, DecidableEq (pSpec.Message i)] in
lemma GhostReachable.pool_history {s : GS} (hs : GhostReachable s)
    (hnd : NondegenerateRounds pSpec) :
    ∀ (st : DS), s.ds = some st → ¬ E st.trace → HashLogFunctional st.trace →
      PoolHistory (T_H := T_H) (T_P := T_P) s.pool st := by
  apply hs.native_invariant (fun st pool => ¬ E st.trace → HashLogFunctional st.trace →
    PoolHistory (T_H := T_H) (T_P := T_P) pool st)
  · intro hgood hhash
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro κ hn; exact (hn rfl).elim
    · intro e he; exact (List.not_mem_nil he).elim
    · intro κ; exact Nat.zero_le _
    · intro κ hn; exact (hn rfl).elim
  · intro impl st s hds history ih q z hz next hn hgood hhash
    obtain ⟨ht, hf⟩ := deliveryFace_of_support impl q st s hds hz hn
    have hpreGood : ¬ E st.trace := fun he => hgood (ht ▸ E_mono_append st.trace [⟨q, z.1⟩] he)
    have hpreHash := (history.table_invariants st hds).2.2
    obtain ⟨hm, hledger⟩ := history.ledger st hds
    exact PoolHistory.of_face hnd st next s z.2.pool ⟨q, z.1⟩ (ih hpreGood hpreHash)
      (history.allocation hnd st hds hpreGood hpreHash) hledger hm hpreGood hpreHash ht hf

omit [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
  [∀ i, Fintype (pSpec.Message i)] [VCVCompatible U] in
lemma source_start_unique (st : DS) (hnd : NondegenerateRounds pSpec)
    (hm : st.trΔ.MirrorsQueryLog st.trace) (hgood : ¬ E st.trace)
    (hhash : HashLogFunctional st.trace) {κ : Key}
    {a b : CanonicalSpongeState U}
    {outA outB : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (hkA : keyOf outA = κ) (hkB : keyOf outB = κ)
    (ha : RecordedSourceFiring T_H T_P outA st.trace a)
    (hb : RecordedSourceFiring T_H T_P outB st.trace b) : a = b := by
  have ho := backtrackOutputGKey_injective (hkA.trans hkB.symm)
  subst outB
  exact backTrackFwd_some_state_unique' hnd hgood hhash
    (ha.reconstruct st.trΔ st.h_inv (ForwardFirstCover.of_mirrorsQueryLog hm) hgood)
    (hb.reconstruct st.trΔ st.h_inv (ForwardFirstCover.of_mirrorsQueryLog hm) hgood)

omit [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] [VCVCompatible U] in
lemma PoolHistory.has_source {pool : Pool} {st : DS}
    (h : PoolHistory (T_H := T_H) (T_P := T_P) pool st) (κ : Key) (hn : pool κ ≠ []) :
    ∃ start out finish, keyOf out = κ ∧ RecordedSourceFiring T_H T_P out st.trace start ∧
      RateOnlySourcePath st.trace start (pool κ) finish := by
  obtain ⟨finish, start, out, hk, hs, hp⟩ := h.drawn κ hn
  exact ⟨start, out, finish, hk, hs, hp⟩

noncomputable def PoolHistory.keyState {pool : Pool} {st : DS}
    (h : PoolHistory (T_H := T_H) (T_P := T_P) pool st) (κ : Key) :
    Option (CanonicalSpongeState U) :=
  if hn : pool κ ≠ [] then some (Classical.choose (h.has_source κ hn)) else none

omit [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] [VCVCompatible U] in
lemma PoolHistory.keyState_some {pool : Pool} {st : DS}
    (h : PoolHistory (T_H := T_H) (T_P := T_P) pool st) (κ : Key)
    (start : CanonicalSpongeState U) (hk : h.keyState κ = some start) :
    ∃ out finish, keyOf out = κ ∧ RecordedSourceFiring T_H T_P out st.trace start ∧
      RateOnlySourcePath st.trace start (pool κ) finish := by
  unfold PoolHistory.keyState at hk
  split at hk
  · cases Option.some.inj hk
    exact Classical.choose_spec (h.has_source κ ‹_›)
  · contradiction

omit [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] [VCVCompatible U] in
lemma PoolHistory.keyState_isSome {pool : Pool} {st : DS}
    (h : PoolHistory (T_H := T_H) (T_P := T_P) pool st) (κ : Key) (hn : pool κ ≠ []) :
    (h.keyState κ).isSome := by simp [PoolHistory.keyState, hn]

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- On a clean reachable state, the pool satisfies `GhostPoolChain` for some key-state map. -/
lemma GhostReachable.pool_chain {s : GS} (hs : GhostReachable s) (hnd : NondegenerateRounds pSpec)
    (st : DS) (hds : s.ds = some st) (hgood : ¬ E st.trace) :
    ∃ keyState, GhostPoolChain (T_H := T_H) (T_P := T_P) keyState s.pool st := by
  have hi := hs.table_invariants st hds
  have hp := hs.pool_history hnd st hds hgood hi.2.2
  have ha := hs.allocation hnd st hds hgood hi.2.2
  have hb := (hs.ledger st hds).2
  refine ⟨hp.keyState, ?_⟩
  constructor
  · refine ⟨?_, hp.bounded⟩
    intro κ start hk j b hj
    obtain ⟨out, finish, -, -, hpath⟩ := hp.keyState_some κ start hk
    exact (GhostHistory.source_path_readout hgood hi.1 hpath).2 j b hj
  · exact hp.keyState_isSome
  · intro e he
    obtain ⟨start, hk⟩ := Option.isSome_iff_exists.mp (hp.keyState_isSome e.tail.key (hb.2 e he).1)
    obtain ⟨outA, finish, hkA, hsrcA, -⟩ := hp.keyState_some e.tail.key start hk
    obtain ⟨other, outB, hkB, hsrcB, hpath⟩ := hp.pending e he
    have heq := source_start_unique st hnd hi.1 hgood hi.2.2 hkA hkB hsrcA hsrcB
    subst other
    refine ⟨start, hk, ?_⟩
    have hread := (GhostHistory.source_path_readout hgood hi.1 hpath).1
    simpa only [ha.pendingUndrawn e he] using hread
  · intro κ start hk
    obtain ⟨out, finish, -, hsrc, -⟩ := hp.keyState_some κ start hk
    exact hsrc.capAnchored
  · intro κ hk hno
    have hnon : s.pool κ ≠ [] := by
      intro hnil
      simp [PoolHistory.keyState, hnil] at hk
    have hle := hp.bounded κ
    by_contra hne
    have hlt : (s.pool κ).length < blockCount (U := U) (δ := δ) κ := by omega
    obtain ⟨e, he, hekey⟩ := hp.unfinished κ hnon hlt
    exact hno e he hekey
  · intro e he; exact (hb.2 e he).2.2.1
  · intro input out hf
    have hn := hs.firing_nonempty hnd st hds hgood input out hf
    obtain ⟨start, hk⟩ := Option.isSome_iff_exists.mp (hp.keyState_isSome _ hn)
    obtain ⟨oldOut, finish, ho, hsrc, -⟩ := hp.keyState_some (keyOf out) start hk
    have hout := backtrackOutputGKey_injective ho
    subst oldOut
    have hrec := hsrc.reconstruct
      (DuplexSpongeFS.TraceTransform.stdTraceDelta (T_H := T_H) (T_P := T_P) st.trace)
      (TraceNabla.ofQueryLogForwardOnly_isSubset st.trace)
      (forwardFirstCover_ofQueryLogForwardOnly st.trace) hgood
    have heq : start = input := backTrackFwd_some_state_unique' hnd hgood hi.2.2 hrec hf.2.1
    exact ⟨hn, by simpa only [heq] using hk⟩

omit [∀ i, DecidableEq (pSpec.Message i)] in
/-- On a clean reachable state, all ghost-side clauses of the coupling invariant hold. -/
lemma GhostReachable.certificates {s : GS} (hs : GhostReachable s) (hnd : NondegenerateRounds pSpec)
    (st : DS) (hds : s.ds = some st) (hgood : ¬ E st.trace) :
    (st.trΔ.MirrorsQueryLog st.trace ∧ st.trΔ.IsNormalizedSubindex st.trace ∧
      HashLogFunctional st.trace) ∧
    GhostCacheInvariant st ∧ GhostPoolConsistent s.pool st ∧
    (∃ keyState, GhostPoolChain (T_H := T_H) (T_P := T_P) keyState s.pool st) ∧
    GhostKeyAnchored s.pool st ∧ GhostPendingDrawn s.pool st ∧ GhostPendingWalks st := by
  have hi := hs.table_invariants st hds
  have hf := hs.frontiers st hds hgood
  have ha := hs.allocation hnd st hds hgood hi.2.2
  have hb := (hs.ledger st hds).2
  refine ⟨hi, ?_, ⟨ha.pendingUndrawn, ha.pendingKeysNodup⟩,
    hs.pool_chain hnd st hds hgood, hs.key_anchored st hds hgood, ?_, ?_⟩
  · refine ⟨hf.distinct, ?_, ?_⟩
    · intro e he
      obtain ⟨start, hor⟩ := hf.origin e.stateIn (List.mem_map_of_mem he)
      exact ⟨start, mem_getBaseTrace_of_permutationForwardFirst hor⟩
    · intro e he out hout
      exact hf.unseen e.stateIn (List.mem_map_of_mem he) out
        (Or.inl ((getBaseTrace_sublist _).subset hout))
  · intro e he; exact (hb.2 e he).1
  · exact hs.pending_walk st hds hgood

end

/-! ## Registration of public verifier-message keys

Drawn and pending keys are logged, and on a clean history every logged key has drawn blocks. -/

noncomputable section
variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type} [VCVCompatible StmtIn] [DecidableEq StmtIn]
  {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U] [DecidableEq U]
  [codec : Codec pSpec U] {δ : ℕ} {T_H T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)]
local notation "Key" => GKey StmtIn pSpec U δ
local notation "Pool" => BlockPool StmtIn pSpec U δ
local notation "DS" => GhostDS StmtIn pSpec U δ T_H T_P
local notation "GS" => GhostState oSpec StmtIn pSpec U δ T_H T_P

/-- Every drawn key and every pending tail's key has been logged. -/
structure KeyRegistry (s : GS) : Prop where
  drawn : ∀ κ, s.pool κ ≠ [] → κ ∈ s.loggedKeys
  pending : ∀ st, s.ds = some st → ∀ e ∈ st.pendingP, e.tail.key ∈ s.loggedKeys

/-!
Every ghost step preserves the registration of drawn keys.
-/

omit [VCVCompatible StmtIn] [∀ i, Fintype (pSpec.Message i)]
  [∀ i, DecidableEq (pSpec.Message i)] [DecidableEq StmtIn] [DecidableEq U] in
/-- A draw at a registered key keeps every drawn key registered. -/
lemma registered_draw {keys : List Key} (pool : Pool)
    (old : ∀ κ, pool κ ≠ [] → κ ∈ keys) (κ : Key) (registered : κ ∈ keys)
    {j : ℕ} {bp : Vector U (SpongeSize.R U) × Pool}
    (hb : bp ∈ support ((BlockPool.draw κ j).run pool)) :
    ∀ k, bp.2 k ≠ [] → k ∈ keys := by
  intro k hn
  by_cases hk : k = κ
  · exact hk ▸ registered
  · rw [(draw_support hb).2.2 k hk] at hn
    exact old k hn

omit [VCVCompatible StmtIn] [∀ i, Fintype (pSpec.Message i)]
  [∀ i, DecidableEq (pSpec.Message i)] in
/-- A pop draws only from its registered pending key. -/
lemma drawn_pop_registered {s : GS} (st : DS)
    (old : ∀ κ, s.pool κ ≠ [] → κ ∈ s.loggedKeys)
    (input : CanonicalSpongeState U)
    (tail : GhostTail StmtIn pSpec U δ)
    (rest : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (hk : tail.key ∈ s.loggedKeys) {z : CanonicalSpongeState U × GS}
    (hz : z ∈ support (ghostPop input tail rest st s)) :
    ∀ κ, z.2.pool κ ≠ [] → κ ∈ z.2.loggedKeys := by
  rw [ghostPop] at hz
  obtain ⟨bp, hbp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨cap, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have heq := (mem_support_pure_iff _ _).mp hz
  subst heq
  exact registered_draw s.pool old tail.key hk hbp

omit [VCVCompatible StmtIn] [∀ i, Fintype (pSpec.Message i)]
  [∀ i, DecidableEq (pSpec.Message i)] in
/-- Synthesis at an already logged key keeps every drawn key registered. -/
lemma drawn_synthesis_registered {s : GS} (st : DS)
    (old : ∀ κ, s.pool κ ≠ [] → κ ∈ s.loggedKeys)
    (input : CanonicalSpongeState U) (κ : Key) (hk : κ ∈ s.loggedKeys)
    {z : CanonicalSpongeState U × GS} (hz : z ∈ support (ghostSynthesis input κ st s)) :
    ∀ κ, z.2.pool κ ≠ [] → κ ∈ z.2.loggedKeys := by
  rw [ghostSynthesis] at hz
  split at hz
  · have heq := (mem_support_pure_iff _ _).mp hz
    subst heq
    exact old
  · obtain ⟨bp, hbp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨cap, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have heq := (mem_support_pure_iff _ _).mp hz
    subst heq
    exact registered_draw s.pool old κ hk hbp

omit [VCVCompatible StmtIn] [∀ i, DecidableEq (pSpec.Message i)] in
/-- Each duplex-sponge step preserves drawn-key registration. -/
lemma ghostDSStep_drawn_registered {s : GS} (st : DS)
    (old : ∀ κ, s.pool κ ≠ [] → κ ∈ s.loggedKeys)
    (pending : ∀ e ∈ st.pendingP, e.tail.key ∈ s.loggedKeys)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    {z : (duplexSpongeOracle StmtIn U).Range q × GS}
    (hz : z ∈ support (ghostDSStep q st s)) :
    ∀ κ, z.2.pool κ ≠ [] → κ ∈ z.2.loggedKeys := by
  classical
  rcases q with stmt | input | output
  · simp only [ghostDSStep, ghostHash] at hz
    split at hz
    all_goals
      simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
      aesop (add simp [GhostState.setDS])
  · simp only [ghostDSStep, ghostForward] at hz
    split at hz
    · rename_i a hp
      rcases a with ⟨tail, rest⟩
      simp only [ghostNoResult, hp] at hz
      obtain ⟨e, he, -, htail⟩ := popGhostTailByInput_some_mem _ _ _ _ hp
      exact drawn_pop_registered st old input tail rest (htail ▸ pending e he) hz
    · rename_i hpop
      split at hz
      · have heq := (mem_support_pure_iff _ _).mp hz
        subst heq
        exact old
      · simp only [ghostNoResult, hpop] at hz
        split at hz
        all_goals
          simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
          aesop (add simp [GhostState.setDS])
      · rename_i out hb
        simp only [ghostBacktrackSome] at hz
        split at hz
        · rename_i hi
          have hlogged (k : Key) (hk : s.pool k ≠ []) :
              k ∈ (s.logKey (backtrackOutputGKey out)).loggedKeys := by
            rw [loggedKeys_logKey]
            exact List.mem_append_left _ (old k hk)
          split at hz
          · have heq := (mem_support_pure_iff _ _).mp hz
            subst heq
            exact hlogged
          · exact drawn_synthesis_registered st hlogged input _
              (by simp [GhostState.loggedKeys, GhostState.logKey]) hz
        · split at hz
          all_goals
            simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
            aesop (add simp [GhostState.setDS])
  · simp only [ghostDSStep, ghostPermInv] at hz
    split at hz
    all_goals
      simp only [mem_support_bind_iff, mem_support_pure_iff] at hz
      aesop (add simp [GhostState.setDS])

omit [VCVCompatible StmtIn] [∀ i, DecidableEq (pSpec.Message i)] in
/-- On a reachable state, every drawn key has been logged. -/
lemma GhostReachable.drawn_registry {s : GS} (hs : GhostReachable s) :
    ∀ κ, s.pool κ ≠ [] → κ ∈ s.loggedKeys := by
  apply hs.observed_invariant (fun _ pool keys => ∀ κ, pool κ ≠ [] → κ ∈ keys)
    (fun κ hk => (hk rfl).elim)
  intro impl st s hds hs ih q z hz
  rw [ghostImpl_dsSlot impl st s q hds] at hz
  exact ghostDSStep_drawn_registered st ih
    (fun e he => ih e.tail.key ((hs.ledger st hds).2.2 e he).1) q hz

omit [VCVCompatible StmtIn] [∀ i, DecidableEq (pSpec.Message i)] in
/-- Every reachable state satisfies `KeyRegistry`; pending keys are registered because they have
drawn blocks. -/
lemma GhostReachable.keyRegistry {s : GS} (hs : GhostReachable s) : KeyRegistry s :=
  ⟨hs.drawn_registry, fun st hds e he =>
    hs.drawn_registry e.tail.key ((hs.ledger st hds).2.2 e he).1⟩

omit [VCVCompatible StmtIn]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)] in
/-- Consuming a pending block does not issue a new public verifier-message query. -/
lemma ghostPop_loggedKeys (input : CanonicalSpongeState U)
    (tail : GhostTail StmtIn pSpec U δ)
    (rest : List (GhostCacheEntry (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)))
    (st : DS) (s : GS) {z : CanonicalSpongeState U × GS}
    (hz : z ∈ support (ghostPop input tail rest st s)) : z.2.loggedKeys = s.loggedKeys := by
  rw [ghostPop] at hz
  obtain ⟨bp, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨cap, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have heq := (mem_support_pure_iff _ _).mp hz
  subst heq
  rfl

omit [VCVCompatible StmtIn]
  [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)] in
/-- The synthesis body retains the key already recorded by its caller. -/
lemma ghostSynthesis_loggedKeys (input : CanonicalSpongeState U) (κ : Key)
    (st : DS) (s : GS) {z : CanonicalSpongeState U × GS}
    (hz : z ∈ support (ghostSynthesis input κ st s)) : z.2.loggedKeys = s.loggedKeys := by
  rw [ghostSynthesis] at hz
  split at hz
  · have heq := (mem_support_pure_iff _ _).mp hz
    subst heq
    rfl
  · obtain ⟨bp, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨cap, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    have heq := (mem_support_pure_iff _ _).mp hz
    subst heq
    rfl

omit [VCVCompatible StmtIn] [∀ i, Fintype (pSpec.Message i)] [∀ i, DecidableEq (pSpec.Message i)] in
/-- An unrecognized scan emits no verifier-message query. -/
lemma ghostNoResult_loggedKeys (input : CanonicalSpongeState U)
    (st : DS) (s : GS) {z : CanonicalSpongeState U × GS}
    (hz : z ∈ support (ghostNoResult input st s)) : z.2.loggedKeys = s.loggedKeys := by
  rw [ghostNoResult] at hz
  split at hz
  · exact ghostPop_loggedKeys _ _ _ _ _ hz
  · split at hz
    · have heq := (mem_support_pure_iff _ _).mp hz
      subst heq
      rfl
    · obtain ⟨answer, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have heq := (mem_support_pure_iff _ _).mp hz
      subst heq
      rfl

omit [VCVCompatible StmtIn] [∀ i, DecidableEq (pSpec.Message i)] in
/-- A recognized scan logs its key before either the table-hit or synthesis branch. -/
lemma ghostBacktrackSome_loggedKeys (input : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U))
    (st : DS) (s : GS) {z : CanonicalSpongeState U × GS}
    (hz : z ∈ support (ghostBacktrackSome input out st s)) :
    z.2.loggedKeys = if d2sInCodecImagePredicate (StmtIn := StmtIn)
        (pSpec := pSpec) (U := U) out then
      s.loggedKeys ++ [backtrackOutputGKey out] else s.loggedKeys := by
  rw [ghostBacktrackSome] at hz
  split at hz
  · rename_i hi
    rw [ite_eq_left hi]
    split at hz
    · have heq := (mem_support_pure_iff _ _).mp hz
      subst heq
      simp [GhostState.loggedKeys, GhostState.setDS, GhostState.logKey]
    · simpa [GhostState.loggedKeys, GhostState.logKey] using
        ghostSynthesis_loggedKeys _ _ _ _ hz
  · rename_i hi
    rw [ite_eq_right hi]
    split at hz
    · have heq := (mem_support_pure_iff _ _).mp hz
      subst heq
      rfl
    · obtain ⟨answer, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have heq := (mem_support_pure_iff _ _).mp hz
      subst heq
      rfl

omit [VCVCompatible StmtIn] [∀ i, DecidableEq (pSpec.Message i)] in
/-- Every newly logged key is the codec-image `BackTrack` output key of this forward query. -/
lemma ghostDSStep_loggedKey {s : GS} (st : DS)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    {z : (duplexSpongeOracle StmtIn U).Range q × GS}
    (hz : z ∈ support (ghostDSStep q st s)) (κ : Key) (hk : κ ∈ z.2.loggedKeys) :
    κ ∈ s.loggedKeys ∨ ∃ (input : CanonicalSpongeState U)
      (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)),
      q = dsPermQuery input ∧
      backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv input
        (st.trace.length + 1) = .some out ∧
      d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true ∧
      backtrackOutputGKey out = κ := by
  rcases q with stmt | input | output
  rotate_left
  · simp only [ghostDSStep, ghostForward] at hz
    split at hz
    · exact Or.inl (ghostNoResult_loggedKeys _ _ _ hz ▸ hk)
    · split at hz
      · have heq := (mem_support_pure_iff _ _).mp hz
        subst heq
        exact Or.inl hk
      · exact Or.inl (ghostNoResult_loggedKeys _ _ _ hz ▸ hk)
      · rename_i out hb
        have hl := ghostBacktrackSome_loggedKeys _ _ _ _ hz
        by_cases hi : d2sInCodecImagePredicate (StmtIn := StmtIn)
            (pSpec := pSpec) (U := U) out = true
        · rw [ite_eq_left hi] at hl
          rw [hl, List.mem_append, List.mem_singleton] at hk
          rcases hk with hk | hk
          · exact Or.inl hk
          · exact Or.inr ⟨input, out, rfl, hb, hi, hk.symm⟩
        · rw [ite_eq_right hi] at hl
          exact Or.inl (hl ▸ hk)
  all_goals
    simp only [ghostDSStep, ghostHash, ghostPermInv] at hz
    split at hz
    · have heq := (mem_support_pure_iff _ _).mp hz
      subst heq
      exact Or.inl hk
    · obtain ⟨answer, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      have heq := (mem_support_pure_iff _ _).mp hz
      subst heq
      exact Or.inl hk

/-- Key `κ` is the codec-image output key of a recorded source firing. -/
def KeySource (trace : QueryLog (duplexSpongeOracle StmtIn U)) (κ : Key) : Prop :=
  ∃ (input : CanonicalSpongeState U)
    (out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)),
    backtrackOutputGKey out = κ ∧ RecordedSourceFiring T_H T_P out trace input ∧
      d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true

omit [VCVCompatible StmtIn] [VCVCompatible U] [∀ i, DecidableEq (pSpec.Message i)]
  [DecidableEq (GKey StmtIn pSpec U δ)] in
/-- `KeySource` is stable under trace extension. -/
lemma KeySource.append {trace : QueryLog (duplexSpongeOracle StmtIn U)} {κ : Key}
    (h : KeySource (T_H := T_H) (T_P := T_P) trace κ)
    (later : QueryLog (duplexSpongeOracle StmtIn U)) :
    KeySource (T_H := T_H) (T_P := T_P) (trace ++ later) κ := by
  obtain ⟨input, out, hk, hs, hi⟩ := h
  exact ⟨input, out, hk, hs.append later, hi⟩

omit [VCVCompatible StmtIn] [∀ i, DecidableEq (pSpec.Message i)] in
/-- On a reachable live state, every logged key has a `KeySource` in the trace. -/
lemma GhostReachable.logged_source {s : GS} (hs : GhostReachable s) :
    ∀ (st : DS), s.ds = some st → ∀ κ ∈ s.loggedKeys,
      KeySource (T_H := T_H) (T_P := T_P) st.trace κ := by
  apply hs.observed_invariant
    (fun ds _ keys => ∀ st, ds = some st → ∀ κ ∈ keys,
      KeySource (T_H := T_H) (T_P := T_P) st.trace κ)
    (by intro st hds κ hk; exact (List.not_mem_nil hk).elim)
  intro impl st s hds hs ih q z hz next hn κ hk
  have ht := (tables_of_support impl q st s hds hz hn).1
  have hraw : z ∈ support (ghostDSStep q st s) := by
    rw [ghostImpl_dsSlot impl st s q hds] at hz
    exact hz
  rcases ghostDSStep_loggedKey st q hraw κ hk with hold | hnew
  · rw [ht]
    exact (ih st hds κ hold).append _
  · obtain ⟨input, out, hq, hb, hi, hkey⟩ := hnew
    subst q
    rw [ht]
    exact ⟨input, out, hkey, RecordedSourceFiring.of_query st.trace st.trΔ st.h_inv
      (ForwardFirstCover.of_mirrorsQueryLog (hs.table_invariants st hds).1)
      input z.1 out hb, hi⟩

omit [VCVCompatible StmtIn] [∀ i, DecidableEq (pSpec.Message i)] in
/-- On a clean nondegenerate history, every logged key has a nonempty delivered pool. -/
lemma GhostReachable.logged_nonempty {s : GS} (hs : GhostReachable s)
    (hnd : NondegenerateRounds pSpec) (st : DS) (hds : s.ds = some st)
    (hgood : ¬ E st.trace) (κ : Key) (hk : κ ∈ s.loggedKeys) : s.pool κ ≠ [] := by
  obtain ⟨input, out, hkey, hsrc, hi⟩ := hs.logged_source st hds κ hk
  rw [← hkey]
  apply hs.firing_nonempty hnd st hds hgood input out
  have hm : ∃ answer, (⟨dsPermQuery input, answer⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ st.trace := by
    obtain ⟨pre, answer, post, ht, -⟩ := hsrc
    exact ⟨answer, by rw [ht]; simp⟩
  refine ⟨hm, ?_, ?_⟩
  · exact hsrc.reconstruct
      (DuplexSpongeFS.TraceTransform.stdTraceDelta (T_H := T_H) (T_P := T_P) st.trace)
      (TraceNabla.ofQueryLogForwardOnly_isSubset st.trace)
      (forwardFirstCover_ofQueryLogForwardOnly st.trace) hgood
  · exact (DuplexSpongeFS.Hyb0Hyb1.stdTraceInCodecImage_iff_d2sInCodecImagePredicate
      (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out).mpr hi

omit [VCVCompatible StmtIn] [∀ i, DecidableEq (pSpec.Message i)] in
/-- On a clean reachable state, a key about to be synthesized is neither drawn nor logged. -/
lemma GhostReachable.synthesis_key_fresh {s : GS} (hs : GhostReachable s)
    (hnd : NondegenerateRounds pSpec) (st : DS) (hds : s.ds = some st)
    (hgood : ¬ E st.trace) {input : CanonicalSpongeState U}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (hbt : backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv input
      (st.trace.length + 1) = .some out)
    (hmiss : TraceTableOps.inlu st.trΔ.p input = none) :
    s.pool (backtrackOutputGKey out) = [] ∧ backtrackOutputGKey out ∉ s.loggedKeys := by
  have hpool := GhostKeyAnchored.pool_eq_nil_of_synthesis
    (hs.key_anchored st hds hgood) hnd hgood (hs.table_invariants st hds).2.2 hbt hmiss
  exact ⟨hpool, fun hk => hs.logged_nonempty hnd st hds hgood _ hk hpool⟩

omit [VCVCompatible StmtIn] [∀ i, DecidableEq (pSpec.Message i)] in
/-- On a clean reachable state, a codec-image `BackTrack` output at a forward-table hit has an
already logged key. -/
lemma GhostReachable.codec_hit_logged {s : GS} (hs : GhostReachable s)
    (hnd : NondegenerateRounds pSpec) (st : DS) (hds : s.ds = some st)
    (hgood : ¬ E st.trace) {input answer : CanonicalSpongeState U}
    {out : BacktrackOutput (δ := δ) (StmtIn := StmtIn) (pSpec := pSpec) (U := U)}
    (hbt : backTrackFwd (δ := δ) (pSpec := pSpec) st.trace st.trΔ st.h_inv input
      (st.trace.length + 1) = .some out)
    (hi : d2sInCodecImagePredicate (StmtIn := StmtIn) (pSpec := pSpec) (U := U) out = true)
    (hhit : TraceTableOps.inlu st.trΔ.p input = some answer) :
    backtrackOutputGKey out ∈ s.loggedKeys := by
  have hm := (hs.table_invariants st hds).1
  have hedge := (hm.2 input answer).mpr (TraceTableOps.mem_entries_of_inlu_eq_some hhit)
  have hforward := mem_getBaseTrace_permFwd_of_capAnchored hgood
    (capAnchored_of_backTrackFwd_some hbt) hedge
  have hentry := (getBaseTrace_sublist st.trace).subset hforward
  have hstd : backTrackFwdStd (T_H := T_H) (T_P := T_P) (δ := δ)
      (pSpec := pSpec) st.trace input = .some out := by
    have comparison := backTrackFwd_eq_of_prefix_of_capRank_le
      (pSpec := pSpec) (δ := δ) (pre := st.trace) (post := [])
      (trΔ₁ := st.trΔ)
      (trΔ₂ := TraceNabla.ofQueryLogForwardOnly (T_H := T_H) (T_P := T_P) st.trace)
      (by simpa only [List.append_nil] using hgood)
      (ForwardFirstCover.of_mirrorsQueryLog hm)
      (by simpa only [List.append_nil] using
        (forwardFirstCover_ofQueryLogForwardOnly (T_H := T_H) (T_P := T_P) st.trace))
      (s := input) (by simpa only [List.append_nil] using
        capRank_le_length_getBaseTrace (tr := st.trace) input.capacitySegment)
      (h₁ := st.h_inv) (h₂ := by simpa only [List.append_nil] using
        (TraceNabla.ofQueryLogForwardOnly_isSubset (T_H := T_H) (T_P := T_P) st.trace))
      (Nat.lt_succ_self _) (by simpa only [List.append_nil] using
        (Nat.lt_succ_self st.trace.length))
    convert comparison.trans hbt using 1
    exact (backTrackFwd_congr_trace (List.append_nil st.trace) _ _ input _).symm
  have hpool := hs.firing_nonempty hnd st hds hgood input out
    ⟨⟨answer, hentry⟩, hstd, (stdTraceInCodecImage_iff_d2sInCodecImagePredicate out).mpr hi⟩
  exact hs.keyRegistry.drawn _ hpool

end
end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
