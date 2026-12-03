/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.SpongeSteps
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Backtrack
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.ScheduleArith

/-!
# Rate-block layout of an honest duplex operation [CO25, Claim 5.24]

`rateBlocks` and `absorbBlocks` split an absorbed string at rate boundaries. Their
flattening, block-size and length laws connect the recorded blocks to
`Bounds.duplexOpQueryCount`. The `writeUnits` algebra recovers the written rate units.

`ChainWalkPerm` and `ChainWalk` track the previous permutation
answer and recorded `(input, output, block)` links. `LayoutInv` relates the running
state to `writeUnits prev 0 pend`; `ChainLinked` records the corresponding relation at
each query. Absorb fills blocks; squeeze writes no units, so its later query blocks
are empty. The block-list uniqueness theorem identifies this recorded layout with the
pure block decomposition.

These invariants supply the rate-remainder, squeeze-agreement and message-window
readback laws used by BackTrack. The bare permutation walk is established before its
lift to the ambient interface, keeping oracle routing explicit.
-/

@[expose] public section

/-! # Cache-independent layout primitives

These elementary writes concern only the permutation state and support both the semantic
layout proof and the rate-only verifier walk.
-/

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

section RateOnlyZeroRemainder

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- The canonical sponge state immediately after its hash capacity has been sampled. -/
def rateOnlyStartSponge (cap : Vector U (SpongeSize.C U)) : CanonicalDuplexSponge U :=
  { state := ((Vector.replicate (SpongeSize.R U) (0 : U)) ++ cap).cast (by simp),
    absorbPos := 0,
    squeezePos := Fin.last (SpongeSize.R U) }

omit [SpongeUnit U] in
/-- The rate segment reads off the first `R` coordinates of the state. -/
lemma rateSegment_toList_getElem (w : CanonicalSpongeState U) (k : ℕ) (hk : k < (SpongeSize.R U)) :
    (CanonicalSpongeState.rateSegment (U := U) w).toList[k]'(by simpa using hk)
      = w[k]'(lt_trans hk (SpongeSize.R_lt_N (U := U))) := by
  have hmin : min (SpongeSize.R U) (SpongeSize.N U) = (SpongeSize.R U) :=
    Nat.min_eq_left (le_of_lt (SpongeSize.R_lt_N (U := U)))
  simp only [CanonicalSpongeState.rateSegment, CanonicalSpongeState.takeExact,
    Vector.getElem_toList, Vector.getElem_cast, Vector.take_eq_extract]
  rw [Vector.getElem_extract (by rw [hmin]; omega)]
  simp

omit [SpongeUnit U] in
/-- Writing a list leaves coordinates outside its write interval unchanged. -/
lemma rateOnly_writeUnits_getElem_of_outside (l : List U) :
    ∀ (v : CanonicalSpongeState U) (p k : Nat) (hk : k < (SpongeSize.N U)),
      (k < p ∨ p + l.length ≤ k) → (writeUnits v p l)[k] = v[k] := by
  induction l with
  | nil => intro v p k hk _; rw [writeUnits_nil]
  | cons x xs ih =>
      intro v p k hk h
      have hout : k < p + 1 ∨ (p + 1) + xs.length ≤ k := by
        simp only [List.length_cons] at h
        omega
      have hne : k ≠ p := by
        simp only [List.length_cons] at h
        omega
      rw [writeUnits]
      by_cases hp : p < (SpongeSize.N U)
      · rw [dite_eq_left hp, ih _ _ _ hk hout, Vector.getElem_set_ne]
        omega
      · rw [dite_eq_right hp, ih _ _ _ hk hout]

omit [SpongeUnit U] in
/-- A prefix write leaves the later rate suffix unchanged. -/
lemma rateOnly_writeUnits_rateSegment_drop (v : CanonicalSpongeState U) (l : List U) (m : Nat)
    (hlm : l.length ≤ m) (hmR : m ≤ (SpongeSize.R U)) :
    (CanonicalSpongeState.rateSegment (U := U) (writeUnits v 0 l)).toList.drop m
      = (CanonicalSpongeState.rateSegment (U := U) v).toList.drop m := by
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have hkR : m + k < (SpongeSize.R U) := by
    simp only [List.length_drop, Vector.length_toList] at hk
    omega
  rw [List.getElem_drop, List.getElem_drop, rateSegment_toList_getElem _ _ hkR,
    rateSegment_toList_getElem _ _ hkR]
  exact rateOnly_writeUnits_getElem_of_outside l v 0 (m + k)
    (lt_trans hkR (SpongeSize.R_lt_N (U := U))) (Or.inr (by omega))

/-- The permutation state created by `start` has an all-zero rate suffix. -/
lemma rateOnly_startState_rateSegment_drop (a : Vector U (SpongeSize.C U))
    (h : (SpongeSize.R U) + (SpongeSize.C U) = (SpongeSize.N U)) (m : Nat) (hm : m ≤
      (SpongeSize.R U)) :
    (CanonicalSpongeState.rateSegment (U := U)
      ((Vector.replicate (SpongeSize.R U) (0 : U) ++ a).cast h)).toList.drop m
      = List.replicate ((SpongeSize.R U) - m) (0 : U) := by
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have hkR : m + k < (SpongeSize.R U) := by
    simp only [List.length_drop, Vector.length_toList] at hk
    omega
  rw [List.getElem_drop, rateSegment_toList_getElem _ _ hkR]
  simp only [Vector.getElem_cast, Vector.getElem_append_left hkR,
    Vector.getElem_replicate, List.getElem_replicate]

/-- The zero-remainder fact used by the Backtrack layout argument. -/
theorem rateOnly_zeroRemainder_of_writeUnits_start (a : Vector U (SpongeSize.C U))
    (h : (SpongeSize.R U) + (SpongeSize.C U) = (SpongeSize.N U)) (l : List U) (m : Nat)
    (hlm : l.length ≤ m) (hmR : m ≤ (SpongeSize.R U)) :
    (CanonicalSpongeState.rateSegment (U := U)
      (writeUnits ((Vector.replicate (SpongeSize.R U) (0 : U) ++ a).cast h) 0 l)).toList.drop m
      = List.replicate ((SpongeSize.R U) - m) (0 : U) := by
  rw [rateOnly_writeUnits_rateSegment_drop _ l m hlm hmR,
    rateOnly_startState_rateSegment_drop a h m hmR]

end RateOnlyZeroRemainder

end DuplexSpongeFS.KeyLemma


open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

/-! ## 1. Cutting an absorbed string into rate blocks -/

/-! ## 2. `writeUnits` algebra and the rate-segment content lemmas

`StackBridge` §6 supplies the *locality* half of the write algebra
(`writeUnits_getElem_of_outside`, `writeUnits_rateSegment_drop`): what a write leaves alone.
Here is the other half — what a write puts there — together with the sequential decomposition
`writeUnits_append` that the block induction runs on. -/

section WriteUnits

variable {U : Type} [SpongeUnit U] [SpongeSize U]

omit [SpongeUnit U] in
/-- The `cons` equation of `writeUnits`, as a rewrite. -/
lemma writeUnits_cons (v : CanonicalSpongeState U) (p : ℕ) (x : U) (xs : List U) :
    writeUnits v p (x :: xs)
      = writeUnits (if h : p < (SpongeSize.N U) then Vector.set v p x h else v) (p + 1) xs := rfl

omit [SpongeUnit U] in
/-- Writing a single in-range unit is a `Vector.set`. -/
lemma writeUnits_singleton_of_lt (v : CanonicalSpongeState U) (p : ℕ) (x : U)
    (h : p < (SpongeSize.N U)) : writeUnits v p [x] = Vector.set v p x h := by
  rw [writeUnits_cons, dite_eq_left h, writeUnits_nil]

omit [SpongeUnit U] in
/-- **Writes compose**: writing `l₁ ++ l₂` from `p` is writing `l₁` from `p` and then `l₂` from
`p + |l₁|`.  This is what cuts an absorbed string at a rate-block boundary. -/
lemma writeUnits_append (v : CanonicalSpongeState U) (p : ℕ) (l₁ l₂ : List U) :
    writeUnits v p (l₁ ++ l₂) = writeUnits (writeUnits v p l₁) (p + l₁.length) l₂ := by
  induction l₁ generalizing v p with
  | nil => rw [List.nil_append, writeUnits_nil, List.length_nil, Nat.add_zero]
  | cons x xs ih =>
      rw [List.cons_append, writeUnits_cons, writeUnits_cons, ih, List.length_cons,
        show p + (xs.length + 1) = p + 1 + xs.length from by omega]

omit [SpongeUnit U] in
/-- **What a write puts there**: inside the written window, the state reads back the written
units. -/
lemma writeUnits_getElem_of_inside (l : List U) :
    ∀ (v : CanonicalSpongeState U) (p k : ℕ) (hk : k < (SpongeSize.N U)) (h1 : p ≤ k)
      (h2 : k < p + l.length) (_hN : p + l.length ≤ (SpongeSize.N U)),
      (writeUnits v p l)[k] = l[k - p]'(by omega) := by
  induction l with
  | nil => intro _ p k _ h1 h2 _; simp only [List.length_nil] at h2; omega
  | cons x xs ih =>
      intro v p k hk h1 h2 hN
      have hpN : p < (SpongeSize.N U) := by
        simp only [List.length_cons] at hN
        omega
      rw [writeUnits_cons, dite_eq_left hpN]
      rcases Nat.eq_or_lt_of_le h1 with hkp | hkp
      · subst hkp
        rw [rateOnly_writeUnits_getElem_of_outside xs _ (p + 1) p hk (Or.inl (by omega)),
          Vector.getElem_set_self]
        simp
      · have h2' : k < p + 1 + xs.length := by
          simp only [List.length_cons] at h2
          omega
        have hN' : p + 1 + xs.length ≤ (SpongeSize.N U) := by
          simp only [List.length_cons] at hN
          omega
        rw [ih _ (p + 1) k hk (by omega) h2' hN']
        have hkey : k - p = (k - (p + 1)) + 1 := by omega
        simp only [hkey, List.getElem_cons_succ]

omit [SpongeUnit U] in
/-- **The content of a written window, read back off the rate segment.**  Together with
`StackBridge.writeUnits_rateSegment_drop` (which says the *untouched* suffix is unchanged)
this pins the whole rate segment of a chain input state. -/
lemma writeUnits_rateSegment_slice (v : CanonicalSpongeState U) (p : ℕ) (l : List U)
    (h : p + l.length ≤ (SpongeSize.R U)) :
    ((CanonicalSpongeState.rateSegment (U := U) (writeUnits v p l)).toList.drop p).take l.length
      = l := by
  have hRN : (SpongeSize.R U) < (SpongeSize.N U) := (SpongeSize.R_lt_N (U := U))
  refine List.ext_getElem (by simp; omega) fun k hk _ => ?_
  simp only [List.length_take, List.length_drop, Vector.length_toList] at hk
  have hkl : k < l.length := by omega
  rw [List.getElem_take, List.getElem_drop, rateSegment_toList_getElem _ (p + k) (by omega),
    writeUnits_getElem_of_inside l v p (p + k) (by omega) (by omega) (by omega) (by omega)]
  congr 1
  omega

omit [SpongeUnit U] in
/-- **A full block write determines the whole rate segment.**  When `l` fills the rate, the state
`writeUnits v 0 l` has rate segment exactly `l` — this is what makes a chain input state's rate
units, as read by `Backtrack.chainRateUnits`, equal the block absorbed into it. -/
lemma rateSegment_writeUnits_of_length_eq (v : CanonicalSpongeState U) (l : List U)
    (hl : l.length = (SpongeSize.R U)) :
    (CanonicalSpongeState.rateSegment (U := U) (writeUnits v 0 l)).toList = l := by
  have h := writeUnits_rateSegment_slice v 0 l (by omega)
  rwa [List.drop_zero, hl, List.take_of_length_le (by simp)] at h

end WriteUnits

/-! ## 3. The layout-tracking walk

`ChainWalk` tracks the rate layout needed at each permutation query.
The successful source squeeze certificate also records the exact counter and final cursors.
The layout walk carries

* `prev` — the previous permutation answer (or, at the start of the walk, the state
  `DuplexSponge.start` built), i.e. the state the current rate block began life as;
* `ch` — the chain of `(input state, output state, block)` triples, most recent first.

The one constructor that matters is `query_perm`: a permutation query may only be made at
`writeUnits prev 0 blk` for some block `blk` of rate units, and it pushes the link
`(that state, the answer, blk)` while resetting the running answer to the query's answer.  That
single discipline is what `Backtrack`'s chain reconstruction reads back.

The block `blk` is *chosen at the query*, not carried as an index: a lazy absorb writes into the
rate between queries, and those writes are invisible to the computation, so no index could track
them.  The invariant that the sponge's state is `writeUnits prev 0 pend` for the *running* `pend`
is carried instead by `LayoutInv`, in the postconditions of `chainWalk_absorb` and
`chainWalk_squeeze`. -/

/-- One link of the reconstructed permutation chain: the query's input state, its answer, and the
block of rate units that had been written into the input state since the previous answer. -/
abbrev ChainLink (U : Type) [SpongeUnit U] [SpongeSize U] : Type :=
  CanonicalSpongeState U × CanonicalSpongeState U × List U

section ChainBlocks

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- The units a recorded chain wrote into its blocks, **oldest block first**.  The chain itself is
accumulated most-recent-first, so this reverses it. -/
def chainBlocks (ch : List (ChainLink U)) : List U := (ch.reverse.map fun t => t.2.2).flatten

@[simp] lemma chainBlocks_nil : chainBlocks ([] : List (ChainLink U)) = [] := rfl

@[simp] lemma chainBlocks_cons (t : ChainLink U) (ch : List (ChainLink U)) :
    chainBlocks (t :: ch) = chainBlocks ch ++ t.2.2 := by
  simp [chainBlocks]

@[simp] lemma chainBlocks_append (l ch : List (ChainLink U)) :
    chainBlocks (l ++ ch) = chainBlocks ch ++ chainBlocks l := by
  induction l with
  | nil => simp
  | cons t ts ih =>
      rw [List.cons_append, chainBlocks_cons, ih, chainBlocks_cons, List.append_assoc]

/-- The blocks of a chain whose links are all full account for exactly one rate block per link. -/
lemma rateOnly_chainBlocks_length_of_full {new : List (ChainLink U)}
    (h : ∀ u ∈ new, u.2.2.length = (SpongeSize.R U)) :
    (chainBlocks new).length = (SpongeSize.R U) * new.length := by
  induction new with
  | nil => simp
  | cons t ts ih =>
      rw [chainBlocks_cons, List.length_append, ih fun u hu => h u (List.mem_cons_of_mem _ hu),
        h t (List.mem_cons_self ..), List.length_cons, Nat.mul_succ]

/-- **The layout invariant.**  The sponge's state is the previous permutation answer with `pend`
written into its rate from position `0`, the absorb cursor sits at the end of `pend`, and the
squeeze cursor is either exhausted (so the next squeeze permutes) or `pend` is empty (so nothing
would be lost by squeezing in place). -/
structure LayoutInv (sponge : CanonicalDuplexSponge U) (prev : CanonicalSpongeState U)
    (pend : List U) : Prop where
  /-- The state is the previous answer with the current block's units written into it. -/
  state : sponge.state = writeUnits prev 0 pend
  /-- The absorb cursor is at the end of the current block's units. -/
  absorbPos : (sponge.absorbPos : ℕ) = pend.length
  /-- Either the rate is exhausted for squeezing, or nothing has been written into it. -/
  squeezeArmed : (sponge.squeezePos : ℕ) = (SpongeSize.R U) ∨ pend = []

/-- A block never overflows the rate. -/
lemma LayoutInv.pend_length_le {sponge : CanonicalDuplexSponge U}
    {prev : CanonicalSpongeState U} {pend : List U} (h : LayoutInv sponge prev pend) :
    pend.length ≤ (SpongeSize.R U) := by
  rw [← h.absorbPos]
  exact Nat.lt_succ_iff.mp sponge.absorbPos.isLt

end ChainBlocks

section ChainWalk

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U]

/-- **The layout-tracking walk at the bare permutation spec.**  Every query is made at
`writeUnits prev 0 blk` for some block `blk`, and pushes the link `(that state, the answer, blk)`
onto the chain while making the answer the new `prev`. -/
inductive ChainWalkPerm {α : Type} :
    OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α →
      CanonicalSpongeState U → List (ChainLink U) →
      (α → CanonicalSpongeState U → List (ChainLink U) → Prop) → Prop where
  | pure {x : α} {prev : CanonicalSpongeState U} {ch : List (ChainLink U)}
      {post} (h : post x prev ch) : ChainWalkPerm (pure x) prev ch post
  | query_bind {s prev : CanonicalSpongeState U} {blk : List U} {ch : List (ChainLink U)}
      {k : CanonicalSpongeState U → OracleComp _ α} {post}
      (hs : s = writeUnits prev 0 blk)
      (hk : ∀ a : CanonicalSpongeState U, ChainWalkPerm (k a) a ((s, a, blk) :: ch) post) :
      ChainWalkPerm ((liftM (OracleSpec.query
        (spec := forwardPermutationOracle (CanonicalSpongeState U)) s) :
          OracleComp _ _) >>= k) prev ch post

/-- Weaken the postcondition of a `ChainWalkPerm`. -/
theorem ChainWalkPerm.mono_post {α : Type}
    {w : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α}
    {prev : CanonicalSpongeState U} {ch : List (ChainLink U)} {post post'}
    (h : ChainWalkPerm (U := U) w prev ch post)
    (hpost : ∀ x prev' ch', post x prev' ch' → post' x prev' ch') :
    ChainWalkPerm (U := U) w prev ch post' := by
  induction h with
  | pure h => exact ChainWalkPerm.pure (hpost _ _ _ h)
  | query_bind hs _ ih => exact ChainWalkPerm.query_bind hs fun a => ih a hpost

/-- Sequential composition of layout-tracking walks. -/
theorem ChainWalkPerm.bind {α β : Type}
    {w : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α}
    {k : α → OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) β}
    {prev : CanonicalSpongeState U} {ch : List (ChainLink U)}
    {post' : α → CanonicalSpongeState U → List (ChainLink U) → Prop}
    {post : β → CanonicalSpongeState U → List (ChainLink U) → Prop}
    (h : ChainWalkPerm (U := U) w prev ch post')
    (hk : ∀ x prev' ch', post' x prev' ch' → ChainWalkPerm (k x) prev' ch' post) :
    ChainWalkPerm (U := U) (w >>= k) prev ch post := by
  induction h with
  | pure h => rw [pure_bind]; exact hk _ _ _ h
  | query_bind hs _ ih => rw [bind_assoc]; exact ChainWalkPerm.query_bind hs fun a => ih a hk

/-- **The layout-tracking walk at the narrow verifier spec.**  Same discipline as
`ChainWalkPerm`, extended by the ambient (`oSpec`) query slot, which touches no sponge state. -/
inductive ChainWalk {α : Type} :
    OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α →
      CanonicalSpongeState U → List (ChainLink U) →
      (α → CanonicalSpongeState U → List (ChainLink U) → Prop) → Prop where
  | pure {x : α} {prev : CanonicalSpongeState U} {ch : List (ChainLink U)}
      {post} (h : post x prev ch) : ChainWalk (pure x) prev ch post
  | query_oSpec {qo : ι} {k : oSpec.Range qo → OracleComp _ α}
      {prev : CanonicalSpongeState U} {ch : List (ChainLink U)} {post}
      (hk : ∀ u, ChainWalk (k u) prev ch post) :
      ChainWalk ((liftM (OracleSpec.query
        (spec := oSpec + duplexSpongeForwardOracle StmtIn U) (Sum.inl qo)) :
          OracleComp _ _) >>= k) prev ch post
  | query_perm {s prev : CanonicalSpongeState U} {blk : List U} {ch : List (ChainLink U)}
      {k : CanonicalSpongeState U → OracleComp _ α} {post}
      (hs : s = writeUnits prev 0 blk)
      (hk : ∀ a : CanonicalSpongeState U, ChainWalk (k a) a ((s, a, blk) :: ch) post) :
      ChainWalk ((liftM (OracleSpec.query
        (spec := oSpec + duplexSpongeForwardOracle StmtIn U) (Sum.inr (Sum.inr s))) :
          OracleComp _ _) >>= k) prev ch post

/-- Weaken the postcondition of a `ChainWalk`. -/
theorem ChainWalk.mono_post {α : Type}
    {w : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α}
    {prev : CanonicalSpongeState U} {ch : List (ChainLink U)} {post post'}
    (h : ChainWalk w prev ch post)
    (hpost : ∀ x prev' ch', post x prev' ch' → post' x prev' ch') :
    ChainWalk (oSpec := oSpec) w prev ch post' := by
  induction h with
  | pure h => exact ChainWalk.pure (hpost _ _ _ h)
  | query_oSpec _ ih => exact ChainWalk.query_oSpec fun u => ih u hpost
  | query_perm hs _ ih => exact ChainWalk.query_perm hs fun a => ih a hpost

/-- Lift a bare-spec layout-tracking walk into the narrow verifier spec. -/
theorem ChainWalk.of_perm {α : Type}
    {A : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α}
    {prev : CanonicalSpongeState U} {ch : List (ChainLink U)} {post}
    (h : ChainWalkPerm (U := U) A prev ch post) :
    ChainWalk (oSpec := oSpec) (StmtIn := StmtIn) (U := U) (liftM A) prev ch post := by
  induction h with
  | pure h => exact ChainWalk.pure h
  | query_bind hs _ ih => exact ChainWalk.query_perm hs fun a => ih a

end ChainWalk

/-! ## 4. Absorbing and squeezing are layout-tracking walks -/

section AbsorbSqueeze

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U]

/-- **The honest absorb, block by block.**  Absorbing `ls` from a sponge in layout
`(prev, pend)` is a layout-tracking walk: it makes exactly one permutation query per rate
block boundary it crosses, the `j`-th query is made at `writeUnits (previous answer) 0 (j-th
block)` — the first at `writeUnits prev 0 (pend ++ head block)` — every block it closes is a
**full** rate block, and the units written since the walk started are exactly `pend ++ ls`
(`chainBlocks ch' ++ pend' = chainBlocks ch ++ pend ++ ls`). -/
theorem chainWalk_absorb_counted (sponge : CanonicalDuplexSponge U) (ls : List U)
    (prev : CanonicalSpongeState U) (pend : List U) (ch : List (ChainLink U))
    (hinv : LayoutInv sponge prev pend) :
    ChainWalk (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
      (liftM (DuplexSponge.absorb sponge ls)) prev ch
      (fun sp prev' ch' =>
        (∃ pend', LayoutInv sp prev' pend'
          ∧ chainBlocks ch' ++ pend' = chainBlocks ch ++ pend ++ ls
          ∧ (pend' = [] → pend ++ ls = []))
        ∧ ∃ new, ch' = new ++ ch ∧ (∀ t ∈ new, t.2.2.length = (SpongeSize.R U))
          ∧ new.length = duplexOpQueryCount (SpongeSize.R U) sponge.absorbPos ls.length) := by
  have hR : 0 < (SpongeSize.R U) := (SpongeSize.R_pos U)
  have hone : ((1 : Fin ((SpongeSize.R U) + 1)) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  induction ls generalizing sponge prev pend ch with
  | nil =>
      rw [duplexAbsorb_nil]
      exact ChainWalk.pure
        ⟨⟨pend, hinv, by simp, fun h => by simp [h]⟩, [], rfl, by simp, rfl⟩
  | cons x xs ih =>
      by_cases hpos : (sponge.absorbPos : ℕ) = (SpongeSize.R U)
      · rw [duplexAbsorb_cons_of_eq sponge x xs hpos]
        refine ChainWalk.query_perm hinv.state fun a => ?_
        refine ChainWalk.mono_post (ih _ a [x] _ ?_) ?_
        · refine ⟨?_, ?_, Or.inl (Fin.val_last _)⟩
          · change SpongeState.modify a (Vector.set · 0 x) = writeUnits a 0 [x]
            rw [spongeState_modify_canonical,
              writeUnits_singleton_of_lt _ _ _ (SpongeSize.N_pos U)]
          · change ((1 : Fin ((SpongeSize.R U) + 1)) : ℕ) = ([x] : List U).length
            rw [hone, List.length_singleton]
        · rintro sp prev' ch' ⟨⟨pend', h1, h2, h5⟩, new, h3, h4, hcount⟩
          refine ⟨⟨pend', h1, ?_, fun hp => absurd (h5 hp) (by simp)⟩,
            new ++ [(sponge.state, a, pend)], ?_, ?_, ?_⟩
          · rw [h2]; simp
          · rw [h3]; simp; rfl
          · intro t ht
            rcases List.mem_append.mp ht with ht' | ht'
            · exact h4 t ht'
            · rw [List.mem_singleton.mp ht']
              exact hinv.absorbPos.symm.trans hpos
          · rw [List.length_cons, hpos, duplexOpQueryCount, ite_eq_left rfl]
            simp only [List.length_append, List.length_singleton, hcount, hone,
              Nat.add_comm]
      · rw [duplexAbsorb_cons_of_ne sponge x xs hpos]
        have hle : (sponge.absorbPos : ℕ) ≤ (SpongeSize.R U) :=
          Nat.lt_succ_iff.mp sponge.absorbPos.isLt
        have hposlt : sponge.absorbPos < Fin.last (SpongeSize.R U) := by
          rw [Fin.lt_def, Fin.val_last]
          omega
        have hval : ((sponge.absorbPos + 1 : Fin ((SpongeSize.R U) + 1)) : ℕ)
            = (sponge.absorbPos : ℕ) + 1 := Fin.val_add_one_of_lt hposlt
        have hlt : (sponge.absorbPos : ℕ) < (SpongeSize.N U) :=
          lt_of_le_of_lt hle (SpongeSize.R_lt_N (U := U))
        refine ChainWalk.mono_post (ih _ prev (pend ++ [x]) ch ?_) ?_
        · refine ⟨?_, ?_, Or.inl (Fin.val_last _)⟩
          · change SpongeState.modify sponge.state (Vector.set · (sponge.absorbPos : ℕ) x)
              = writeUnits prev 0 (pend ++ [x])
            rw [spongeState_modify_canonical, writeUnits_append, Nat.zero_add, ← hinv.state,
              writeUnits_singleton_of_lt _ _ _ (hinv.absorbPos ▸ hlt)]
            simp only [hinv.absorbPos]
          · change ((sponge.absorbPos + 1 : Fin ((SpongeSize.R U) + 1)) : ℕ) = (pend ++ [x]).length
            rw [hval, hinv.absorbPos, List.length_append, List.length_singleton]
        · rintro sp prev' ch' ⟨⟨pend', h1, h2, h5⟩, new, h3, h4, hcount⟩
          refine ⟨⟨pend', h1, by rw [h2]; simp, fun hp => absurd (h5 hp) (by simp)⟩,
            new, h3, h4, ?_⟩
          rw [List.length_cons, duplexOpQueryCount, ite_eq_right hpos]
          simpa only [hval] using hcount

/-- **A squeeze from an empty block writes nothing at all.**  Every permutation query it makes is
at the previous answer *unmodified*, so every chain link it creates carries the empty block. -/
theorem chainWalkPerm_squeeze_nil_counted (sponge : CanonicalDuplexSponge U) (len : ℕ)
    (prev : CanonicalSpongeState U) (ch : List (ChainLink U))
    (hinv : LayoutInv sponge prev []) :
    ChainWalkPerm (U := U) (DuplexSponge.squeeze sponge len) prev ch
      (fun r prev' ch' => LayoutInv r.2 prev' []
        ∧ ∃ new, ch' = new ++ ch ∧ (∀ t ∈ new, t.2.2 = [])
          ∧ new.length = duplexOpQueryCount (SpongeSize.R U) sponge.squeezePos len) := by
  induction len generalizing sponge prev ch with
  | zero =>
      rw [duplexSqueeze_zero]
      exact ChainWalkPerm.pure ⟨hinv, [], rfl, by simp, by simp [duplexOpQueryCount]⟩
  | succ n ih =>
      by_cases hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U)
      · rw [duplexSqueeze_succ_of_eq sponge n hpos]
        refine ChainWalkPerm.query_bind hinv.state fun a => ?_
        refine ChainWalkPerm.bind (ih ⟨a, 0, (0 : Fin ((SpongeSize.R U) + 1)) + 1⟩ a
          ((sponge.state, a, []) :: ch) ⟨rfl, by simp, Or.inr rfl⟩)
          fun rs prev' ch' hrs => ?_
        obtain ⟨k1, new, k3, k4, hcount⟩ := hrs
        refine ChainWalkPerm.pure
          ⟨k1, new ++ [(sponge.state, a, [])], by rw [k3]; simp, ?_, ?_⟩
        · intro t ht
          rcases List.mem_append.mp ht with ht' | ht'
          · exact k4 t ht'
          · rw [List.mem_singleton.mp ht']
        · rw [hpos, duplexOpQueryCount, ite_eq_left rfl]
          have hone : 1 < (SpongeSize.R U) + 1 := by have := (SpongeSize.R_pos U); omega
          simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.zero_add,
            Nat.mod_eq_of_lt hone] at hcount
          simp only [List.length_append, List.length_singleton, hcount, Nat.add_comm]
      · rw [duplexSqueeze_succ_of_ne sponge n hpos]
        refine ChainWalkPerm.bind
          (ih ⟨sponge.state, 0, sponge.squeezePos + 1⟩ prev ch ⟨hinv.state, by simp, Or.inr rfl⟩)
          fun rs prev' ch' hrs => ?_
        obtain ⟨k1, new, k3, k4, hcount⟩ := hrs
        refine ChainWalkPerm.pure ⟨k1, new, k3, k4, ?_⟩
        have hlt : sponge.squeezePos < Fin.last (SpongeSize.R U) := by
          rw [Fin.lt_def, Fin.val_last]
          have := sponge.squeezePos.isLt
          omega
        rw [duplexOpQueryCount, ite_eq_right hpos]
        simpa only [Fin.val_add_one_of_lt hlt] using hcount

end AbsorbSqueeze

/-! ## 5. The reconstructed chain, and the `Backtrack` payoff

`ChainLinked` is the chain-side reading of the `ChainWalk` discipline: *every* link's input state
is the previous link's output with that link's block written into its rate from position `0`.
Every `ChainWalk` maintains it (`ChainWalk.chainLinked`), and the three obligations of
`Backtrack.RoundPassesThrough` / `RoundExactFit` that concern the chain's rate segments follow
from it directly. -/

section ChainLinked

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- **The reconstructed chain is linked.**  Read most-recent-first, each link's input state is the
previous link's output with that link's block written into its rate from position `0`; the oldest
link is built on `base` (on the honest walk, the state `DuplexSponge.start` produced).  The second
index is the running output — the state the *next* link will be built on. -/
inductive ChainLinked (base : CanonicalSpongeState U) :
    List (ChainLink U) → CanonicalSpongeState U → Prop where
  | nil : ChainLinked base [] base
  | cons {ts : List (ChainLink U)} {prev : CanonicalSpongeState U}
      (h : ChainLinked base ts prev) (blk : List U) (out : CanonicalSpongeState U) :
      ChainLinked base ((writeUnits prev 0 blk, out, blk) :: ts) out

/-- Inversion at the most recent link. -/
lemma ChainLinked.head {base : CanonicalSpongeState U} {t : ChainLink U}
    {ts : List (ChainLink U)} {out : CanonicalSpongeState U}
    (h : ChainLinked base (t :: ts) out) :
    ∃ prev, ChainLinked base ts prev ∧ t.1 = writeUnits prev 0 t.2.2 ∧ t.2.1 = out := by
  cases h with
  | cons h blk o => exact ⟨_, h, rfl, rfl⟩

/-! ### The chain's input states, and the content of the message window -/

/-- The chain's input states, **oldest first** — the list `Backtrack`'s `seq.inputState` is. -/
def chainInputs (ch : List (ChainLink U)) : List (CanonicalSpongeState U) :=
  ch.reverse.map fun t => t.1

@[simp] lemma chainInputs_nil : chainInputs ([] : List (ChainLink U)) = [] := rfl

@[simp] lemma chainInputs_cons (t : ChainLink U) (ch : List (ChainLink U)) :
    chainInputs (t :: ch) = chainInputs ch ++ [t.1] := by
  simp [chainInputs]

@[simp] lemma chainInputs_length (ch : List (ChainLink U)) :
    (chainInputs (U := U) ch).length = ch.length := by
  simp [chainInputs]

omit [SpongeUnit U] in
/-- `Backtrack.chainRateUnits` is a `flatMap`, hence additive. -/
lemma chainRateUnits_append (l₁ l₂ : List (CanonicalSpongeState U)) :
    Backtrack.chainRateUnits (l₁ ++ l₂)
      = Backtrack.chainRateUnits l₁ ++ Backtrack.chainRateUnits l₂ := by
  simp [Backtrack.chainRateUnits]

omit [SpongeUnit U] in
lemma chainRateUnits_singleton (v : CanonicalSpongeState U) :
    Backtrack.chainRateUnits [v] = (CanonicalSpongeState.rateSegment (U := U) v).toList := by
  simp [Backtrack.chainRateUnits]

lemma chainInputs_append (l ch : List (ChainLink U)) :
    chainInputs (U := U) (l ++ ch) = chainInputs ch ++ chainInputs l := by
  simp [chainInputs]

/-- Every link of a linked chain has its input state a write of its own block into *some* state.
This is the only consequence of `ChainLinked` the content lemmas below need. -/
lemma ChainLinked.exists_writeUnits {base : CanonicalSpongeState U} {ch : List (ChainLink U)}
    {out : CanonicalSpongeState U} (h : ChainLinked base ch out) :
    ∀ t ∈ ch, ∃ v, t.1 = writeUnits v 0 t.2.2 := by
  induction h with
  | nil => intro t ht; simp at ht
  | cons hlink blk o ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨_, rfl⟩
      · exact ih t ht'

/-- **The chain's rate units are its blocks.**  When every link closed a *full* rate block — which
`chainWalk_absorb` guarantees for an absorb epoch — the rate segments `Backtrack` reads back are
exactly the units that were absorbed. -/
lemma chainRateUnits_chainInputs_of_blocks {ch : List (ChainLink U)}
    (h : ∀ t ∈ ch, (∃ v, t.1 = writeUnits v 0 t.2.2) ∧ t.2.2.length = (SpongeSize.R U)) :
    Backtrack.chainRateUnits (chainInputs ch) = chainBlocks ch := by
  induction ch with
  | nil => rfl
  | cons t ts ih =>
      obtain ⟨⟨v, hv⟩, hlen⟩ := h t (List.mem_cons_self ..)
      rw [chainInputs_cons, chainRateUnits_append, chainRateUnits_singleton,
        ih fun u hu => h u (List.mem_cons_of_mem _ hu), chainBlocks_cons, hv,
        rateSegment_writeUnits_of_length_eq v t.2.2 hlen]

/-! ### The recorded blocks *are* the pure cut of §1 -/

/-- The blocks a chain segment recorded, **oldest first**. -/
def chainBlockList (ch : List (ChainLink U)) : List (List U) := ch.reverse.map fun t => t.2.2

@[simp] lemma chainBlockList_flatten (ch : List (ChainLink U)) :
    (chainBlockList (U := U) ch).flatten = chainBlocks ch := rfl

end ChainLinked

/-! ### Every layout-tracking walk maintains `ChainLinked` -/

section ChainLinkedWalk

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U]

/-- **A `ChainWalkPerm` maintains `ChainLinked`.** -/
theorem ChainWalkPerm.chainLinked {α : Type}
    {w : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α}
    {prev : CanonicalSpongeState U} {ch : List (ChainLink U)} {post}
    (base : CanonicalSpongeState U) (h : ChainWalkPerm (U := U) w prev ch post) :
    ChainLinked base ch prev →
      ChainWalkPerm (U := U) w prev ch
        (fun x prev' ch' => post x prev' ch' ∧ ChainLinked base ch' prev') := by
  induction h with
  | pure h => exact fun hlink => ChainWalkPerm.pure ⟨h, hlink⟩
  | query_bind hs _ ih =>
      exact fun hlink => ChainWalkPerm.query_bind hs fun a =>
        ih a (by rw [hs]; exact ChainLinked.cons hlink _ a)

/-- **A `ChainWalk` maintains `ChainLinked`.**  Every permutation query the honest walk makes
extends the chain by a link whose input state is the previous answer with the block written into
it — which is the whole content of `Backtrack`'s reconstruction. -/
theorem ChainWalk.chainLinked {α : Type}
    {w : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α}
    {prev : CanonicalSpongeState U} {ch : List (ChainLink U)} {post}
    (base : CanonicalSpongeState U) (h : ChainWalk w prev ch post) :
    ChainLinked base ch prev →
      ChainWalk (oSpec := oSpec) w prev ch
        (fun x prev' ch' => post x prev' ch' ∧ ChainLinked base ch' prev') := by
  induction h with
  | pure h => exact fun hlink => ChainWalk.pure ⟨h, hlink⟩
  | query_oSpec _ ih => exact fun hlink => ChainWalk.query_oSpec fun u => ih u hlink
  | query_perm hs _ ih =>
      exact fun hlink => ChainWalk.query_perm hs fun a =>
        ih a (by rw [hs]; exact ChainLinked.cons hlink _ a)

end ChainLinkedWalk

/-- An armed, nonempty squeeze records its pending block followed by exactly the number
of empty blocks prescribed by the duplex query schedule. This is independent of how the
permutation oracle implements its answers. -/
theorem chainWalkPerm_squeeze_armed {U : Type} [SpongeUnit U] [SpongeSize U]
    (sponge : CanonicalDuplexSponge U) (len : ℕ)
    (prev : CanonicalSpongeState U) (pend : List U) (ch : List (ChainLink U))
    (hinv : LayoutInv sponge prev pend)
    (hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U)) :
    ChainWalkPerm (U := U) (DuplexSponge.squeeze sponge (len + 1)) prev ch
      (fun r prev' ch' => LayoutInv r.2 prev' [] ∧
        ∃ new, ch' = new ++ ch ∧
          chainBlockList new
            = pend :: List.replicate (duplexOpQueryCount (SpongeSize.R U) 1 len) []) := by
  rw [duplexSqueeze_succ_of_eq sponge len hpos]
  refine ChainWalkPerm.query_bind hinv.state fun a => ?_
  refine ChainWalkPerm.bind
    (chainWalkPerm_squeeze_nil_counted ⟨a, 0, (0 : Fin ((SpongeSize.R U) + 1)) + 1⟩ len a
      ((sponge.state, a, pend) :: ch) ⟨rfl, by simp, Or.inr rfl⟩)
    fun rs prev' ch' hrs => ?_
  obtain ⟨hlayout, new, hnew, hblocks, hcount⟩ := hrs
  have hone : 1 < (SpongeSize.R U) + 1 := by have := (SpongeSize.R_pos U); omega
  simp only [Fin.val_add, Fin.val_zero, Fin.val_one', Nat.zero_add,
    Nat.mod_eq_of_lt hone] at hcount
  have hrep : chainBlockList new = List.replicate new.length ([] : List U) := by
    have hl : (chainBlockList new).length = new.length := by simp [chainBlockList]
    rw [← hl]
    apply List.eq_replicate_length.mpr
    intro b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    exact hblocks t (List.mem_reverse.mp ht)
  refine ChainWalkPerm.pure
    ⟨hlayout, new ++ [(sponge.state, a, pend)], by rw [hnew]; simp, ?_⟩
  simpa only [chainBlockList, List.reverse_append, List.reverse_singleton,
    List.map_append, List.map_cons, List.map_nil, List.singleton_append] using
    congrArg (List.cons pend) (hrep.trans (by rw [hcount]))

section Execution
variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn U : Type}
  [SpongeUnit U] [SpongeSize U]

/-- Record exactly the duplex occurrence made by a wide query. Ambient queries leave
this trace unchanged; every duplex response, including inverse responses, is retained. -/
def recordSpongeQuery (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (q : (oSpec + duplexSpongeOracle StmtIn U).Domain)
    (answer : (oSpec + duplexSpongeOracle StmtIn U).Range q) :
    QueryLog (duplexSpongeOracle StmtIn U) :=
  match q with
  | .inl _ => trace
  | .inr dq => trace ++ [⟨dq, answer⟩]

/-- A successful source execution with its actual dependent responses and chronological
DS query trace. Private handler state and public wrapper logs remain in the interpreter's
native outcome; this proof-only certificate records the projection needed by layout laws. -/
def SpongeExecution {α : Type}
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) :
    QueryLog (duplexSpongeOracle StmtIn U) → α →
      QueryLog (duplexSpongeOracle StmtIn U) → Prop :=
  OracleComp.recOn P
    (fun a trace answer finalTrace => a = answer ∧ trace = finalTrace)
    (fun q _ ih trace answer finalTrace =>
      ∃ response, ih response (recordSpongeQuery trace q response) answer finalTrace)

omit [SpongeUnit U] in
/-- Deterministic return maps preserve the same source execution and final trace. -/
theorem SpongeExecution.bind_pure_iff {α β : Type}
    (P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α) (f : α → β)
    (trace finalTrace : QueryLog (duplexSpongeOracle StmtIn U)) (answer : β) :
    SpongeExecution (P >>= fun x => pure (f x)) trace answer finalTrace ↔
      ∃ x, SpongeExecution P trace x finalTrace ∧ f x = answer := by
  induction P using OracleComp.inductionOn generalizing trace with
  | pure x =>
    simp only [pure_bind, SpongeExecution]
    constructor
    · rintro ⟨ha, ht⟩; exact ⟨x, ⟨rfl, ht⟩, ha⟩
    · rintro ⟨y, ⟨rfl, ht⟩, ha⟩; exact ⟨ha, ht⟩
  | query_bind q next ih =>
    rw [bind_assoc]
    change (∃ response, SpongeExecution (next response >>= fun x => pure (f x))
      (recordSpongeQuery trace q response) answer finalTrace) ↔
      ∃ x, (∃ response, SpongeExecution (next response)
        (recordSpongeQuery trace q response) x finalTrace) ∧ f x = answer
    constructor
    · rintro ⟨response, run⟩
      obtain ⟨x, hx, he⟩ := (ih response _).mp run
      exact ⟨x, ⟨response, hx⟩, he⟩
    · rintro ⟨x, ⟨response, hx⟩, he⟩
      exact ⟨response, (ih response _).mpr ⟨x, hx, he⟩⟩

omit [SpongeUnit U] in
/-- Source execution only appends chronological sponge occurrences. -/
theorem SpongeExecution.trace_prefix {α : Type}
    {P : OracleComp (oSpec + duplexSpongeOracle StmtIn U) α}
    {trace finalTrace : QueryLog (duplexSpongeOracle StmtIn U)} {answer : α}
    (run : SpongeExecution P trace answer finalTrace) : trace.IsPrefix finalTrace := by
  induction P using OracleComp.inductionOn generalizing trace with
  | pure a => exact ⟨[], by simpa using run.2⟩
  | query_bind q cont ih =>
    obtain ⟨response, rest⟩ := run
    have ht := ih response rest
    cases q with
    | inl q => exact ht
    | inr q => exact (show trace.IsPrefix (trace ++ [⟨q, response⟩]) from ⟨_, rfl⟩).trans ht

/-- Layout certificates are realized by every successful source execution, independently
of its oracle implementation, inherited cache, freshness or goodness. -/
theorem ChainWalk.realize {α : Type}
    {P : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α}
    {prev : CanonicalSpongeState U} {ch : List (ChainLink U)}
    {post : α → CanonicalSpongeState U → List (ChainLink U) → Prop}
    (walk : ChainWalk P prev ch post)
    {trace finalTrace : QueryLog (duplexSpongeOracle StmtIn U)} {answer : α}
    (run : SpongeExecution (narrowWide P) trace answer finalTrace)
    (recorded : ∀ t ∈ ch, (⟨dsPermQuery t.1, t.2.1⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ trace) :
    ∃ prev' ch', post answer prev' ch' ∧
      ∀ t ∈ ch', (⟨dsPermQuery t.1, t.2.1⟩ :
        Sigma (duplexSpongeOracle StmtIn U)) ∈ finalTrace := by
  induction walk generalizing trace answer finalTrace with
  | pure hpost =>
    rw [narrowWide_pure] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨_, _, hpost, recorded⟩
  | @query_oSpec qo next prev ch post hw ih =>
    rw [narrowWide_bind] at run
    change SpongeExecution ((liftM (OracleSpec.query (spec :=
      oSpec + duplexSpongeOracle StmtIn U) (.inl qo)) : OracleComp _ _) >>= _)
      trace answer finalTrace at run
    obtain ⟨response, rest⟩ := run
    exact ih response rest recorded
  | @query_perm state prev block ch next post hs hw ih =>
    rw [narrowWide_bind] at run
    change SpongeExecution ((liftM (OracleSpec.query (spec :=
      oSpec + duplexSpongeOracle StmtIn U) (.inr (dsPermQuery state))) :
      OracleComp _ _) >>= _) trace answer finalTrace at run
    obtain ⟨response, rest⟩ := run
    apply ih response rest
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact List.mem_append_right _ (by simp)
    · exact List.mem_append_left _ (recorded t ht)

/-- The bare permutation layout uses the same source execution, through its pinned
wide embedding. -/
theorem ChainWalkPerm.realize {α : Type}
    {P : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α}
    {prev : CanonicalSpongeState U} {ch : List (ChainLink U)}
    {post : α → CanonicalSpongeState U → List (ChainLink U) → Prop}
    (walk : ChainWalkPerm P prev ch post)
    {trace finalTrace : QueryLog (duplexSpongeOracle StmtIn U)} {answer : α}
    (run : SpongeExecution (permWide (oSpec := oSpec) (StmtIn := StmtIn) P)
      trace answer finalTrace)
    (recorded : ∀ t ∈ ch, (⟨dsPermQuery t.1, t.2.1⟩ :
      Sigma (duplexSpongeOracle StmtIn U)) ∈ trace) :
    ∃ prev' ch', post answer prev' ch' ∧
      ∀ t ∈ ch', (⟨dsPermQuery t.1, t.2.1⟩ :
        Sigma (duplexSpongeOracle StmtIn U)) ∈ finalTrace :=
  (ChainWalk.of_perm (oSpec := oSpec) (StmtIn := StmtIn) walk).realize
    (by simpa only [narrowWide_liftM_perm] using run) recorded

end Execution

end DuplexSpongeFS.KeyLemma

/-! # Initial layout of the rate-only verifier walk

The canonical hash successor has an empty layout independently of the lazy cache.
This bridge is placed beside LayoutInv and the canonical start state it relates.
-/

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- The rate-only hash successor starts in the empty public sponge layout.  No cache premise is
hidden here: the statement concerns only the canonical sponge, its previous state, and the
empty pending rate block. -/
lemma rateOnly_layoutInv_startSponge (cap : Vector U (SpongeSize.C U)) :
    LayoutInv (rateOnlyStartSponge (U := U) cap) (rateOnlyStartSponge (U := U) cap).state [] :=
  ⟨(writeUnits_nil _ _).symm, rfl, Or.inl (Fin.val_last _)⟩

end DuplexSpongeFS.KeyLemma
