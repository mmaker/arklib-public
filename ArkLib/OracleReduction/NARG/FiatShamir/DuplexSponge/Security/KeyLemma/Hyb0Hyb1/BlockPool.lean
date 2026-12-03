/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb1Hyb2.LazySampling
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.Proofs.Support.OracleComp.Constructions.SampleableType
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.FiniteSupport

/-!
# The block pool: block-wise lazy sampling of the verifier-message table

A `BlockPool` records, for each verifier-message key, the prefix of rate blocks drawn so far.
Drawing a prefix first and completing it later has the law of drawing all blocks at once, and
independent keys commute; the read-out of a fresh key's blocks is a uniform verifier message.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma.Hyb0Hyb1

open DuplexSpongeFS.Lookahead DuplexSpongeFS.ProverTransform

noncomputable section

/-! ## 1. Uniform-vector plumbing

Concatenated uniform `Σ^r` blocks form a uniform vector, and an initial segment of a uniform
vector is uniform. -/

section UniformVectors

variable {U : Type} [SampleableType U] [Fintype U] [Inhabited U] {α : Type} [MeasurableSpace α]

/-- `k` independent uniform draws from `β`, collected in order into a list. -/
def freshList (β : Type) [SampleableType β] : ℕ → ProbComp (List β)
  | 0 => pure []
  | k + 1 => do
      let b ← $ᵗ β
      let bs ← freshList β k
      pure (b :: bs)

@[simp] lemma freshList_zero (β : Type) [SampleableType β] :
    freshList β 0 = pure [] := rfl

lemma freshList_succ (β : Type) [SampleableType β] (k : ℕ) :
    freshList β (k + 1) = (do
      let b ← $ᵗ β
      let bs ← freshList β k
      pure (b :: bs)) := rfl

/-- Every outcome of `freshList β n` has length `n`. -/
lemma length_of_mem_support_freshList (β : Type) [SampleableType β] (n : ℕ)
    {l : List β} (hl : l ∈ support (freshList β n)) : l.length = n := by
  induction n generalizing l with
  | zero =>
      rw [freshList_zero, mem_support_pure_iff] at hl
      simp [hl]
  | succ n ih =>
      rw [freshList_succ] at hl
      simp only [mem_support_bind_iff, mem_support_pure_iff] at hl
      obtain ⟨b, -, tl, htl, rfl⟩ := hl
      simp [ih htl]

/-- **Length-aware bind congruence.**  Two continuations of `freshList β k` that agree on lists
of length `k` give equal computations. -/
lemma freshList_bind_congr (β : Type) [SampleableType β] (k : ℕ) {γ : Type}
    (f g : List β → ProbComp γ) (h : ∀ l : List β, l.length = k → f l = g l) :
    freshList β k >>= f = freshList β k >>= g := by
  exact bind_congr_of_forall_mem_support _ fun l hl =>
    h l (length_of_mem_support_freshList β k hl)

/-- **Splitting an independent block of draws.**  `a + b` independent uniform draws are `a`
followed by `b`, as an equality of computations. -/
lemma freshList_add (β : Type) [SampleableType β] (a b : ℕ) :
    freshList β (a + b) = (do
      let x ← freshList β a
      let y ← freshList β b
      pure (x ++ y)) := by
  induction a with
  | zero => simp [freshList]
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 from by omega, freshList_succ, freshList_succ, ih]
      simp [bind_assoc]

omit [SampleableType U] [Fintype U] [Inhabited U] in
/-- Concatenation `Vector U a × Vector U b → Vector U (a + b)` is a bijection. -/
lemma vectorAppend_bijective (a b : ℕ) :
    Function.Bijective (fun p : Vector U a × Vector U b => p.1 ++ p.2) := by
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    exact Prod.ext (Vector.append_inj h).1 (Vector.append_inj h).2
  · intro v
    refine ⟨((v.extract 0 a).cast (by omega),
      (v.extract a (a + b)).cast (by omega)), ?_⟩
    apply Vector.toArray_inj.mp
    simp

omit [Fintype U] [Inhabited U] in
/-- **Two independent uniform vectors concatenate to one uniform vector**, in continuation
form: no `ProbComp` continuation reading the concatenated unit list can tell a single `Σ^{a+b}`
draw from an independent `Σ^a`, `Σ^b` pair. -/
lemma evalDist_uniformSample_vector_append_bind (a b : ℕ) (Φ : List U → ProbComp α) :
    𝒟[do
        let x ← $ᵗ (Vector U a)
        let y ← $ᵗ (Vector U b)
        Φ (x.toList ++ y.toList)]
      = 𝒟[do
        let w ← $ᵗ (Vector U (a + b))
        Φ w.toList] := by
  classical
  let : MeasurableSpace (Vector U a × Vector U b) := ⊤
  have hmap := ((SampleableType.map_uniformSample_evalDistEq_of_bijective
    (vectorAppend_bijective (U := U) a b)).bind_left (fun w => Φ w.toList)).evalDist_eq
  rw [bind_map_left] at hmap
  refine Eq.trans ?_ hmap
  simpa only [bind_assoc, pure_bind, Vector.toList_append] using
    ((evalDistEq_iff_evalDist_eq.mpr
      (evalDist_uniformSample_prod_bind (α := Vector U a) (β := Vector U b))).bind_left
      (fun p => Φ ((p.1 ++ p.2).toList))).evalDist_eq

/-- The flat unit list `s_0 ‖ s_1 ‖ ⋯` of a list of rate blocks. -/
def blockUnits {r : ℕ} (blocks : List (Vector U r)) : List U :=
  List.flatten (blocks.map Vector.toList)

omit [SampleableType U] [Fintype U] [Inhabited U] in
@[simp] lemma blockUnits_nil {r : ℕ} : blockUnits (r := r) ([] : List (Vector U r)) = [] := rfl

omit [SampleableType U] [Fintype U] [Inhabited U] in
@[simp] lemma blockUnits_cons {r : ℕ} (b : Vector U r) (bs : List (Vector U r)) :
    blockUnits (b :: bs) = b.toList ++ blockUnits bs := rfl

omit [SampleableType U] [Fintype U] [Inhabited U] in
lemma blockUnits_append {r : ℕ} (bs cs : List (Vector U r)) :
    blockUnits (bs ++ cs) = blockUnits bs ++ blockUnits cs := by
  simp only [blockUnits, List.map_append, List.flatten_append]

omit [SampleableType U] [Fintype U] [Inhabited U] in
lemma length_blockUnits {r : ℕ} (blocks : List (Vector U r)) :
    (blockUnits blocks).length = blocks.length * r := by
  simp [blockUnits, List.map_map, Function.comp_def]

omit [Fintype U] [Inhabited U] in
/-- **`m` independent uniform rate blocks concatenate to a uniform `Σ^{m·r}`**, in continuation
form; with the padding units `z` as discarded suffix, this is the [CO25, §5.4] reshaping of
`ρ̂ᵢ ‖ z` into `L_V(i)` blocks. -/
lemma evalDist_freshList_blockUnits_bind (r m : ℕ) (Φ : List U → ProbComp α) :
    𝒟[do
        let bs ← freshList (Vector U r) m
        Φ (blockUnits bs)]
      = 𝒟[do
        let w ← $ᵗ (Vector U (m * r))
        Φ w.toList] := by
  induction m generalizing Φ with
  | zero =>
      have h0 : ∀ w : Vector U (0 * r), w.toList = [] := by intro w; simp
      simpa only [freshList_zero, pure_bind, blockUnits_nil, h0] using
        (OracleComp.evalDist_bind_const ($ᵗ (Vector U (0 * r))) (Φ [])).symm
  | succ m ih =>
      rw [show (m + 1) * r = r + m * r from by ring, freshList_succ]
      simp only [bind_assoc, pure_bind]
      refine Eq.trans ?_ (evalDist_uniformSample_vector_append_bind r (m * r) Φ)
      refine evalDist_bind_congr _ _ _ fun b => ?_
      simpa using ih (fun l => Φ (b.toList ++ l))

/-- Total read-out of the first `ℓ` units of a list, padding with `d` past the end; it agrees
with `Lookahead.takeVector` whenever the list is long enough (`padTake_eq_takeVector`). -/
def padTake (d : U) (ℓ : ℕ) (xs : List U) : Vector U ℓ :=
  Vector.ofFn fun j => xs.getD j.1 d

omit [SampleableType U] [Fintype U] [Inhabited U] in
lemma padTake_eq_takeVector (d : U) (ℓ : ℕ) (xs : List U) (h : ℓ ≤ xs.length) :
    padTake d ℓ xs = takeVector (U := U) ℓ xs h := by
  ext i hi
  simp only [padTake, takeVector, Vector.getElem_ofFn]
  simp [List.getD_eq_getElem?_getD, Nat.lt_of_lt_of_le hi h]

omit [SampleableType U] [Fintype U] [Inhabited U] in
@[simp] lemma padTake_toList_append (d : U) {ℓ : ℕ} (x : Vector U ℓ) (ys : List U) :
    padTake d ℓ (x.toList ++ ys) = x := by
  ext i hi
  simp only [padTake, Vector.getElem_ofFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi),
    List.getElem?_eq_getElem (by simpa using hi)]
  simp

omit [Fintype U] [Inhabited U] in
/-- **An initial segment of a uniform vector is uniform** (under the discrete σ-algebra). -/
lemma evalDist_padTake_uniformSample_vector (d : U) {N ℓ : ℕ} (hℓ : ℓ ≤ N) :
    (letI : MeasurableSpace (Vector U ℓ) := ⊤
    𝒟[do
        let w ← $ᵗ (Vector U N)
        pure (padTake d ℓ w.toList)]
      = 𝒟[$ᵗ (Vector U ℓ)]) := by
  classical
  let : MeasurableSpace (Vector U ℓ) := ⊤
  obtain ⟨k, rfl⟩ : ∃ k, N = ℓ + k := ⟨N - ℓ, by omega⟩
  rw [← evalDist_uniformSample_vector_append_bind (U := U) ℓ k
    (fun l => pure (padTake d ℓ l))]
  calc
    _ = 𝒟[($ᵗ (Vector U ℓ)) >>= (fun x => (pure x : ProbComp (Vector U ℓ)))] := by
      refine evalDist_bind_congr _ _ _ fun x => ?_
      simpa only [padTake_toList_append] using
        OracleComp.evalDist_bind_const ($ᵗ (Vector U k)) (pure x)
    _ = 𝒟[$ᵗ (Vector U ℓ)] := by rw [bind_pure]

omit [Fintype U] [Inhabited U] in
/-- **An initial segment of a uniform vector is uniform**, in continuation form. -/
lemma evalDist_padTake_uniformSample_vector_bind (d : U) {N ℓ : ℕ} (hℓ : ℓ ≤ N)
    (F : Vector U ℓ → ProbComp α) :
    𝒟[do
        let w ← $ᵗ (Vector U N)
        F (padTake d ℓ w.toList)]
      = 𝒟[do
        let u ← $ᵗ (Vector U ℓ)
        F u] := by
  simpa only [bind_assoc, pure_bind] using
    ((evalDistEq_iff_evalDist_eq.mpr
      (evalDist_padTake_uniformSample_vector d hℓ)).bind_left F).evalDist_eq

omit [Fintype U] [Inhabited U] in
/-- **The block-pool read-out law**, in continuation form: the first `ℓ` units of `m` fresh
uniform rate blocks may be replaced by one uniform `Σ^ℓ` draw. -/
lemma evalDist_freshList_padTake_bind (d : U) (r m ℓ : ℕ) (hℓ : ℓ ≤ m * r)
    (F : Vector U ℓ → ProbComp α) :
    𝒟[do
        let bs ← freshList (Vector U r) m
        F (padTake d ℓ (blockUnits bs))]
      = 𝒟[do
        let u ← $ᵗ (Vector U ℓ)
        F u] :=
  (evalDist_freshList_blockUnits_bind r m (fun l => F (padTake d ℓ l))).trans
    (evalDist_padTake_uniformSample_vector_bind d hℓ F)

end UniformVectors

/-! ## 2. The block pool -/

section Pool

variable {StmtIn : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [HasProverMessageSize pSpec] [HasVerifierMessageSize pSpec] {δ : ℕ}

/-- The alphabet sampler `(SampleableType.ofFintype _)`, the one used by `KeyLemma.hyb1`. -/
local instance instSampleableU : SampleableType U := (SampleableType.ofFintype _)

variable (StmtIn pSpec U δ) in
/-- The `gᵢ`-query key type of [CO25, Eq. (18)], `(gSpec …).Domain`: a verifier-message round
together with the encoded prover prefix `(𝕩, τ̂, α̂_{<i})`. -/
@[reducible] def GKey : Type :=
  (gSpec (U := U) StmtIn pSpec δ).Domain

/-- `L_V(i)`: the number of rate blocks into which [CO25, §5.4] splits `g(κ)` for a key `κ` of
round `i`. -/
def blockCount (κ : GKey StmtIn pSpec U δ) : ℕ :=
  pSpec.Lᵥᵢ (U := U) κ.1

omit [VCVCompatible U] in
/-- `ℓ_V(i) ≤ L_V(i) · r`: a key's blocks are together at least as long as its verifier message. -/
lemma verifierMessageSize_le_blockCount_mul_R
    (κ : GKey StmtIn pSpec U δ) :
    verifierMessageSize (pSpec := pSpec) κ.1 ≤ blockCount (U := U) (δ := δ) κ * (SpongeSize.R U) :=
  verifierMessageSize_le_Lvi_mul_R (pSpec := pSpec) κ.1

variable (StmtIn pSpec U δ) in
/-- **The block pool.**  For each `gᵢ`-key, the prefix of `Σ^r` rate blocks drawn so far. -/
@[reducible] def BlockPool : Type :=
  GKey StmtIn pSpec U δ → List (Vector U (SpongeSize.R U))

namespace BlockPool

/-- The pool in which nothing has been drawn. -/
def empty : BlockPool StmtIn pSpec U δ := fun _ => []

omit [VCVCompatible U] in
@[simp] lemma empty_apply (κ : GKey StmtIn pSpec U δ) :
    empty (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) κ = [] := rfl

/-- Block `j` of key `κ`, if it has already been drawn. -/
def drawn (pool : BlockPool StmtIn pSpec U δ)
    (κ : GKey StmtIn pSpec U δ) (j : ℕ) :
    Option (Vector U (SpongeSize.R U)) :=
  (pool κ)[j]?

omit [VCVCompatible U] in
@[simp] lemma drawn_empty
    (κ : GKey StmtIn pSpec U δ) (j : ℕ) :
    drawn (empty (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ)) κ j = none := rfl

variable [DecidableEq (GKey StmtIn pSpec U δ)]

/-- **The pool primitive.**  Top key `κ` up to `m` drawn blocks with fresh independent uniform
`Σ^r` blocks, and return the key's whole block list. -/
def extend (κ : GKey StmtIn pSpec U δ) (m : ℕ) :
    StateT (BlockPool StmtIn pSpec U δ) ProbComp
      (List (Vector U (SpongeSize.R U))) := fun pool => do
  let bs ← freshList (Vector U (SpongeSize.R U)) (m - (pool κ).length)
  pure (pool κ ++ bs, Function.update pool κ (pool κ ++ bs))

/-- `extend` in explicit `run` form: one `freshList` draw, one `Function.update`. -/
lemma extend_run (κ : GKey StmtIn pSpec U δ) (m : ℕ)
    (pool : BlockPool StmtIn pSpec U δ) :
    (extend κ m).run pool
      = (do
          let bs ← freshList (Vector U (SpongeSize.R U)) (m - (pool κ).length)
          pure (pool κ ++ bs, Function.update pool κ (pool κ ++ bs))) := rfl

/-- **Structure of an `extend` outcome.**  The returned list is the old prefix extended by
`m - |old|` fresh blocks, and the new pool is the old one updated at `κ` with that list. -/
lemma extend_run_structure
    {κ : GKey StmtIn pSpec U δ} {m : ℕ}
    {pool : BlockPool StmtIn pSpec U δ}
    {p : List (Vector U (SpongeSize.R U)) ×
      BlockPool StmtIn pSpec U δ}
    (hp : p ∈ support ((extend κ m).run pool)) :
    ∃ bs : List (Vector U (SpongeSize.R U)),
      bs.length = m - (pool κ).length ∧ p.1 = pool κ ++ bs ∧
        p.2 = Function.update pool κ p.1 := by
  rw [extend_run] at hp
  obtain ⟨bs, hbs, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  rw [mem_support_pure_iff] at hp
  subst hp
  exact ⟨bs, length_of_mem_support_freshList _ _ hbs, rfl, rfl⟩

/-- The returned list has length `max m |old|`; in particular at least `m` blocks are drawn. -/
lemma extend_run_length
    {κ : GKey StmtIn pSpec U δ} {m : ℕ}
    {pool : BlockPool StmtIn pSpec U δ}
    {p : List (Vector U (SpongeSize.R U)) ×
      BlockPool StmtIn pSpec U δ}
    (hp : p ∈ support ((extend κ m).run pool)) :
    p.1.length = max m (pool κ).length := by
  obtain ⟨bs, hlen, h1, -⟩ := extend_run_structure hp
  rw [h1]
  simp only [List.length_append, hlen]
  omega

/-- The updated pool stores the returned list at `κ`. -/
lemma extend_run_apply_self
    {κ : GKey StmtIn pSpec U δ} {m : ℕ}
    {pool : BlockPool StmtIn pSpec U δ}
    {p : List (Vector U (SpongeSize.R U)) ×
      BlockPool StmtIn pSpec U δ}
    (hp : p ∈ support ((extend κ m).run pool)) : p.2 κ = p.1 := by
  obtain ⟨bs, -, -, h2⟩ := extend_run_structure hp
  rw [h2]; simp

/-- **Keys are independent.**  Extending `κ` leaves every other key untouched. -/
lemma extend_run_apply_of_ne
    {κ κ' : GKey StmtIn pSpec U δ} {m : ℕ}
    {pool : BlockPool StmtIn pSpec U δ}
    {p : List (Vector U (SpongeSize.R U)) ×
      BlockPool StmtIn pSpec U δ}
    (hp : p ∈ support ((extend κ m).run pool)) (hne : κ' ≠ κ) : p.2 κ' = pool κ' := by
  obtain ⟨bs, -, -, h2⟩ := extend_run_structure hp
  rw [h2, Function.update_of_ne hne]

/-- **Monotonicity.**  Drawing never shrinks, reorders or rewrites a key's drawn prefix. -/
lemma extend_run_isPrefix
    {κ : GKey StmtIn pSpec U δ} {m : ℕ}
    {pool : BlockPool StmtIn pSpec U δ}
    {p : List (Vector U (SpongeSize.R U)) ×
      BlockPool StmtIn pSpec U δ}
    (hp : p ∈ support ((extend κ m).run pool))
    (κ' : GKey StmtIn pSpec U δ) :
    pool κ' <+: p.2 κ' := by
  by_cases hκ : κ' = κ
  · subst hκ
    obtain ⟨bs, -, h1, h2⟩ := extend_run_structure hp
    rw [h2, Function.update_self, h1]
    exact List.prefix_append _ _
  · rw [extend_run_apply_of_ne hp hκ]

/-- **Idempotence.**  Re-drawing blocks that are already there is `pure`: no sampling, no state
change. -/
lemma extend_of_le (κ : GKey StmtIn pSpec U δ) (m : ℕ)
    (pool : BlockPool StmtIn pSpec U δ)
    (h : m ≤ (pool κ).length) :
    (extend κ m).run pool = pure (pool κ, pool) := by
  rw [extend_run, show m - (pool κ).length = 0 from by omega]
  simp [freshList, Function.update_eq_self]

/-! ### The composition law -/

/-- **Composition of `extend`s at one key.**  Topping `κ` up to `m` and then to `m'` is topping
it up to `max m m'`: same block sequence, same final pool, same law. -/
theorem extend_bind_extend (κ : GKey StmtIn pSpec U δ)
    (m m' : ℕ) :
    (do
      let _ ← extend κ m
      extend κ m') = extend κ (max m m') := by
  funext pool
  have harith : max m m' - (pool κ).length
      = (m - (pool κ).length) + (m' - max m (pool κ).length) := by omega
  change (extend κ m).run pool >>= (fun p => (extend κ m').run p.2)
    = (extend κ (max m m')).run pool
  rw [extend_run, extend_run κ (max m m') pool, harith, freshList_add]
  simp only [bind_assoc, pure_bind]
  refine freshList_bind_congr _ _ _ _ (fun bs hbs => ?_)
  have hself : (Function.update pool κ (pool κ ++ bs)) κ = pool κ ++ bs := by
    simp
  rw [extend_run, hself,
    show (pool κ ++ bs).length = max m (pool κ).length from by
      simp only [List.length_append, hbs]; omega]
  refine bind_congr fun cs => ?_
  rw [Function.update_idem, List.append_assoc]

/-! ### Reading the pool: `draw`, `materialize`, `completeAll` -/

/-- Block `j` of key `κ`: draw every missing block up to index `j`, in order, and return the
`j`-th one. -/
def draw (κ : GKey StmtIn pSpec U δ) (j : ℕ) :
    StateT (BlockPool StmtIn pSpec U δ) ProbComp
      (Vector U (SpongeSize.R U)) := do
  let blocks ← extend κ (j + 1)
  pure (blocks.getD j (Vector.replicate (SpongeSize.R U) (0 : U)))

lemma draw_eq (κ : GKey StmtIn pSpec U δ) (j : ℕ) :
    draw κ j = (do
      let blocks ← extend κ (j + 1)
      pure (blocks.getD j (Vector.replicate (SpongeSize.R U) (0 : U)))) := rfl

/-- **Idempotence of `draw`.**  Drawing a block that is already in the pool is `pure`: no
sampling and no state change. -/
lemma draw_of_drawn (κ : GKey StmtIn pSpec U δ) (j : ℕ)
    (pool : BlockPool StmtIn pSpec U δ)
    {b : Vector U (SpongeSize.R U)} (hb : drawn pool κ j = some b) :
    (draw κ j).run pool = pure (b, pool) := by
  have hj : j + 1 ≤ (pool κ).length := by
    obtain ⟨bound, -⟩ := List.getElem?_eq_some_iff.mp hb
    omega
  change (pool κ)[j]? = some b at hb
  rw [draw_eq, StateT.run_bind, extend_of_le κ (j + 1) pool hj]
  simp [StateT.run_pure, List.getD_eq_getElem?_getD, hb]

/-- **Read-out of a key's blocks as its `gᵢ`-answer:** the first `ℓ_V(i)` units of the
concatenated rate blocks [CO25, §5.3 Step 2(c) / §5.4 Item 4(e)iiiB]; the discarded suffix plays
the role of the padding units `z`. -/
def blocksToVerifierMessage (i : pSpec.ChallengeIdx) (blocks : List (Vector U (SpongeSize.R U))) :
    Vector U (verifierMessageSize (pSpec := pSpec) i) :=
  padTake (0 : U) (verifierMessageSize (pSpec := pSpec) i) (blockUnits blocks)

omit [VCVCompatible U] [HasProverMessageSize pSpec] in
/-- On blocks with at least `ℓ_V(i)` units, `blocksToVerifierMessage` is `Lookahead.takeVector`
of their units. -/
lemma blocksToVerifierMessage_eq_takeVector (i : pSpec.ChallengeIdx)
    (blocks : List (Vector U (SpongeSize.R U)))
    (h : verifierMessageSize (pSpec := pSpec) i ≤ (blockUnits blocks).length) :
    blocksToVerifierMessage (U := U) i blocks
      = takeVector (U := U) (verifierMessageSize (pSpec := pSpec) i) (blockUnits blocks) h :=
  padTake_eq_takeVector _ _ _ h

/-- **`g(κ)`.**  Draw every one of `κ`'s `L_V(i)` rate blocks that is still missing, and return
the first `ℓ_V(i)` units of their concatenation. -/
def materialize (κ : GKey StmtIn pSpec U δ) :
    StateT (BlockPool StmtIn pSpec U δ) ProbComp
      (Vector U (verifierMessageSize (pSpec := pSpec) κ.1)) := do
  let blocks ← extend κ (blockCount (U := U) (δ := δ) κ)
  pure (blocksToVerifierMessage κ.1 blocks)

lemma materialize_eq (κ : GKey StmtIn pSpec U δ) :
    materialize κ = (do
      let blocks ← extend κ (blockCount (U := U) (δ := δ) κ)
      pure (blocksToVerifierMessage κ.1 blocks)) := rfl

lemma materialize_run (κ : GKey StmtIn pSpec U δ)
    (pool : BlockPool StmtIn pSpec U δ) :
    (materialize κ).run pool
      = (do
          let bs ← freshList (Vector U (SpongeSize.R U))
            (blockCount (U := U) (δ := δ) κ - (pool κ).length)
          pure (blocksToVerifierMessage κ.1 (pool κ ++ bs),
            Function.update pool κ (pool κ ++ bs))) := by
  rw [materialize_eq, StateT.run_bind, extend_run]
  simp

lemma materialize_run' (κ : GKey StmtIn pSpec U δ)
    (pool : BlockPool StmtIn pSpec U δ) :
    (materialize κ).run' pool
      = (do
          let bs ← freshList (Vector U (SpongeSize.R U))
            (blockCount (U := U) (δ := δ) κ - (pool κ).length)
          pure (blocksToVerifierMessage κ.1 (pool κ ++ bs))) := by
  have hrun' : (materialize κ).run' pool = (fun p => p.1) <$> ((materialize κ).run pool) := rfl
  rw [hrun', materialize_run]
  simp [map_eq_bind_pure_comp, bind_assoc]

/-- After `materialize κ` the key holds `max (L_V(i)) |old|` blocks. -/
lemma materialize_run_length
    {κ : GKey StmtIn pSpec U δ}
    {pool : BlockPool StmtIn pSpec U δ}
    {p : Vector U (verifierMessageSize (pSpec := pSpec) κ.1) ×
      BlockPool StmtIn pSpec U δ}
    (hp : p ∈ support ((materialize κ).run pool)) :
    (p.2 κ).length = max (blockCount (U := U) (δ := δ) κ) (pool κ).length := by
  rw [materialize_run] at hp
  obtain ⟨bs, hbs, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  rw [mem_support_pure_iff] at hp
  subst hp
  simp only [Function.update_self, List.length_append,
    length_of_mem_support_freshList _ _ hbs]
  omega

/-- Complete every listed key: materialize each in turn, discarding the values. -/
def completeAll :
    List (GKey StmtIn pSpec U δ) →
      StateT (BlockPool StmtIn pSpec U δ) ProbComp PUnit
  | [] => pure ⟨⟩
  | κ :: ks => do
      let _ ← materialize κ
      completeAll ks

@[simp] lemma completeAll_nil :
    completeAll (StmtIn := StmtIn) (pSpec := pSpec) (U := U) (δ := δ) [] = pure ⟨⟩ := rfl

lemma completeAll_cons (κ : GKey StmtIn pSpec U δ)
    (ks : List (GKey StmtIn pSpec U δ)) :
    completeAll (κ :: ks) = (do let _ ← materialize κ; completeAll ks) := rfl

/-! ### Peeling a read off its draw -/

/-- Peeling `materialize`: the verifier message it returns is discarded, so only its `extend`
survives. -/
lemma materialize_bind_eq_extend_bind {γ : Type}
    (κ : GKey StmtIn pSpec U δ)
    (k : StateT (BlockPool StmtIn pSpec U δ) ProbComp γ) :
    (do let _ ← materialize κ; k)
      = (do let _ ← extend κ (blockCount (U := U) (δ := δ) κ); k) := by
  rw [materialize_eq]
  simp

/-! ### Independent keys commute

Extending two distinct keys touches disjoint coordinates of the pool and draws independent
blocks, so the two orders have the same joint law. -/

/-- **Commutation of `extend`s at distinct keys.** -/
lemma evalDist_extend_run_swap {γ : Type} [MeasurableSpace γ]
    {κ κ' : GKey StmtIn pSpec U δ} (hne : κ ≠ κ')
    (m m' : ℕ) (pool : BlockPool StmtIn pSpec U δ)
    (Φ : List (Vector U (SpongeSize.R U)) → List (Vector U (SpongeSize.R U)) →
      BlockPool StmtIn pSpec U δ → ProbComp γ) :
    𝒟[(extend κ m).run pool >>= fun p =>
        (extend κ' m').run p.2 >>= fun q => Φ p.1 q.1 q.2]
      = 𝒟[(extend κ' m').run pool >>= fun q =>
        (extend κ m).run q.2 >>= fun p => Φ p.1 q.1 p.2] := by
  simp only [extend_run, bind_assoc, pure_bind,
    Function.update_of_ne hne, Function.update_of_ne (Ne.symm hne)]
  simpa only [Function.update_comm (Ne.symm hne)] using
    OracleComp.evalDist_bind_bind_swap
      (freshList (Vector U (SpongeSize.R U)) (m - (pool κ).length))
      (freshList (Vector U (SpongeSize.R U)) (m' - (pool κ').length))
      (fun bs cs => Φ (pool κ ++ bs) (pool κ' ++ cs)
        (Function.update (Function.update pool κ (pool κ ++ bs)) κ' (pool κ' ++ cs)))

end BlockPool

end Pool

end

end DuplexSpongeFS.KeyLemma.Hyb0Hyb1
