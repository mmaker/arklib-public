/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.KeyLemma.Hyb3Hyb4.VerifierStacks

/-!
# One-query equations for the honest verifier walk [CO25, Claim 5.24]

The verifier starts the sponge, absorbs the salt, derives the transcript by absorbing
prover messages and squeezing verifier messages, then runs `V.verify`. Lazy duplex
operations query the permutation only when their rate pointer is `R` and another unit
must be processed.

The equations expose start, empty and nonempty absorb, and zero and successor squeeze
at one query at a time. Block-aligned corollaries identify a full block with one
permutation query. Together with `Bounds.duplexOpQueryCount`, these laws connect the
protocol schedule to the executable stack atoms.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec

namespace DuplexSpongeFS.KeyLemma

/-! ## 1. `DuplexSponge` one-query step lemmas -/

section SpongeSteps

variable {U : Type} [SpongeUnit U] [SpongeSize U] {C : Type} [SpongeState U C]

/-- Absorbing nothing is a complete no-op: no query, and the sponge — squeeze pointer
included — is returned untouched. -/
lemma duplexAbsorb_nil (sponge : DuplexSponge U C) :
    DuplexSponge.absorb sponge ([] : List U) = pure sponge := rfl

/-- **Lazy absorb step**: with rate space left, one unit is written in place — no query. -/
lemma duplexAbsorb_cons_of_ne (sponge : DuplexSponge U C) (x : U) (xs : List U)
    (h : (sponge.absorbPos : ℕ) ≠ (SpongeSize.R U)) :
    DuplexSponge.absorb sponge (x :: xs)
      = DuplexSponge.absorb
          { state := SpongeState.modify sponge.state
              (Vector.set · (sponge.absorbPos : Nat) x),
            absorbPos := sponge.absorbPos + 1,
            squeezePos := Fin.last (SpongeSize.R U) } xs := by
  rw [DuplexSponge.absorb, ite_eq_right h]

/-- **Permuting absorb step**: at a full rate the state is permuted (one permutation
query at the *current* state) before the unit is written at position `0`. -/
lemma duplexAbsorb_cons_of_eq (sponge : DuplexSponge U C) (x : U) (xs : List U)
    (h : (sponge.absorbPos : ℕ) = (SpongeSize.R U)) :
    DuplexSponge.absorb sponge (x :: xs)
      = (query (spec := forwardPermutationOracle C) sponge.state) >>= fun permutedState =>
          DuplexSponge.absorb
            { state := SpongeState.modify permutedState (Vector.set · 0 x),
              absorbPos := 1,
              squeezePos := Fin.last (SpongeSize.R U) } xs := by
  rw [DuplexSponge.absorb, ite_eq_left h]

/-- The unit a squeeze step reads off the rate at pointer `p` (`p ≤ R < N`). -/
def squeezeAt (state : C) (p : Fin ((SpongeSize.R U) + 1)) : U :=
  (SpongeState.get (U := U) state)[(p : ℕ)]'
    (lt_of_le_of_lt (Fin.is_le _) (SpongeSize.R_lt_N (U := U)))

/-- Squeezing nothing makes no query and leaves the sponge alone. -/
lemma duplexSqueeze_zero (sponge : DuplexSponge U C) :
    DuplexSponge.squeeze sponge 0 = pure (#v[], sponge) := rfl

/-- **Lazy squeeze step**: with unread rate left, one unit is read off in place — no query. -/
lemma duplexSqueeze_succ_of_ne (sponge : DuplexSponge U C) (len : ℕ)
    (h : (sponge.squeezePos : ℕ) ≠ (SpongeSize.R U)) :
    DuplexSponge.squeeze sponge (len + 1)
      = (DuplexSponge.squeeze
            { sponge with
              absorbPos := 0,
              squeezePos := sponge.squeezePos + 1 } len) >>= fun r =>
          pure (r.1.insertIdx 0 (squeezeAt (U := U) sponge.state sponge.squeezePos), r.2) := by
  rw [DuplexSponge.squeeze]
  simp only [ite_eq_right h, pure_bind]
  rfl

/-- **Permuting squeeze step**: an exhausted rate is refilled by one permutation query
at the current state before the unit is read at position `0`. -/
lemma duplexSqueeze_succ_of_eq (sponge : DuplexSponge U C) (len : ℕ)
    (h : (sponge.squeezePos : ℕ) = (SpongeSize.R U)) :
    DuplexSponge.squeeze sponge (len + 1)
      = (query (spec := forwardPermutationOracle C) sponge.state) >>= fun permutedState =>
          (DuplexSponge.squeeze
              { state := permutedState, absorbPos := 0,
                squeezePos := (0 : Fin ((SpongeSize.R U) + 1)) + 1 } len) >>= fun r =>
            pure (r.1.insertIdx 0
              (squeezeAt (U := U) permutedState (0 : Fin ((SpongeSize.R U) + 1))), r.2) := by
  rw [DuplexSponge.squeeze]
  simp only [ite_eq_left h]
  rfl

/-! ### Splitting an absorb

`absorb` reads only `state` and `absorbPos` (every non-empty branch overwrites `squeezePos`
with `R`, and the empty branch changes nothing at all), so absorbing a concatenation is
absorbing the parts in sequence.  This is what lets the walk cut the salt-and-message stream at
rate-block boundaries. -/

end SpongeSteps

/-! ## 2. Block-aligned steps on the canonical sponge

The §5.8 walk only ever runs the *canonical* sponge (`C = CanonicalSpongeState U`), whose lens
is the identity — so `SpongeState.modify` is plain function application and the written state
is available as an explicit `Vector.set` fold. -/

section CanonicalSponge

variable {U : Type} [SpongeUnit U] [SpongeSize U]

@[simp] lemma spongeState_modify_canonical
    (v : CanonicalSpongeState U) (f : Vector U (SpongeSize.N U) → Vector U (SpongeSize.N U)) :
    SpongeState.modify (U := U) (C := CanonicalSpongeState U) v f = f v := rfl

/-- Write the units of `l` into the state starting at rate position `p` (out-of-range writes
are no-ops — they never occur on the honest walk, where `p + l.length ≤ R < N`). -/
def writeUnits : CanonicalSpongeState U → ℕ → List U → CanonicalSpongeState U
  | v, _, [] => v
  | v, p, x :: xs =>
      writeUnits (if h : p < (SpongeSize.N U) then v.set p x h else v) (p + 1) xs

omit [SpongeUnit U] in
@[simp] lemma writeUnits_nil (v : CanonicalSpongeState U) (p : ℕ) :
    writeUnits v p ([] : List U) = v := rfl

omit [SpongeUnit U] in
lemma writeUnits_cons_of_lt (v : CanonicalSpongeState U) (p : ℕ) (x : U) (xs : List U)
    (h : p < (SpongeSize.N U)) :
    writeUnits v p (x :: xs) = writeUnits (v.set p x h) (p + 1) xs := by
  rw [writeUnits, dite_eq_left h]

/-! ### The per-block absorb step

The shape the round induction consumes: from rate pointer `p`, absorbing `l₁ ++ x :: l₂` where
`l₁` exactly fills the rate (`p + |l₁| = R`) writes `l₁` in place, then issues **one**
permutation query at the filled state `writeUnits state p l₁` — the chain's next *input state*,
whose rate segment is exactly what `BackTrack`'s message-window reconstruction reads back. -/

/-! ### The per-block squeeze step

Dually: a squeeze whose remaining reads fit in the unread rate makes no query
(`duplexSqueeze_of_fits`), and an exhausted rate costs exactly one permutation query at the
current state (`duplexSqueeze_succ_of_eq`, §1).  `readUnits` names the units read off. -/

/-- The unit at rate position `p` (out-of-range reads return `0` — they never occur on the
honest walk, where `p ≤ R < N`). -/
def readAt (v : CanonicalSpongeState U) (p : ℕ) : U :=
  if h : p < (SpongeSize.N U) then v[p]'h else 0

lemma squeezeAt_eq_readAt (v : CanonicalSpongeState U) (p : Fin ((SpongeSize.R U) + 1)) :
    squeezeAt (U := U) (C := CanonicalSpongeState U) v p = readAt v (p : ℕ) := by
  rw [readAt, dite_eq_left (lt_of_le_of_lt (Fin.is_le _) SpongeSize.R_lt_N)]
  rfl

end CanonicalSponge

/-! ## 3. The pinned narrow→wide embedding

Every sponge sub-computation of `𝒱^{h,p}` reaches the wide spec by the *same* two-step route:
`liftM` into the narrow verifier spec `oSpec + duplexSpongeForwardOracle`, then the **pinned**
`dsfsForwardToFullLift` into `oSpec + duplexSpongeOracle` (a bare `liftComp` would
send the honest permutation queries to the `p⁻¹` slot).  The
wrappers below package that route and push it through `pure` / `bind` / `query`, landing each
query on its paper slot (`dsHashQuery` / `dsPermQuery`). -/

section WideLift

variable {ι : Type} {oSpec : OracleSpec ι} {StmtIn : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U]

/-- A permutation sub-computation, embedded into the wide sponge spec along the pinned
lift. -/
def permWide {α : Type}
    (X : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U) α :=
  liftComp (liftComp X (oSpec + duplexSpongeForwardOracle StmtIn U))
    (oSpec + duplexSpongeOracle StmtIn U) (h := dsfsForwardToFullLift)

/-- A hash sub-computation (`DuplexSponge.start`), embedded into the wide sponge spec along the
pinned lift. -/
def hashWide {α : Type}
    (X : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) α) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U) α :=
  liftComp (liftComp X (oSpec + duplexSpongeForwardOracle StmtIn U))
    (oSpec + duplexSpongeOracle StmtIn U) (h := dsfsForwardToFullLift)

omit [SpongeUnit U] in
@[simp] lemma permWide_pure {α : Type} (a : α) :
    permWide (oSpec := oSpec) (StmtIn := StmtIn) (U := U) (pure a) = pure a := rfl

omit [SpongeUnit U] in
@[simp] lemma hashWide_pure {α : Type} (a : α) :
    hashWide (oSpec := oSpec) (StmtIn := StmtIn) (U := U) (pure a) = pure a := rfl

omit [SpongeUnit U] in
@[simp] lemma permWide_bind {α β : Type}
    (X : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α)
    (f : α → OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) β) :
    permWide (oSpec := oSpec) (StmtIn := StmtIn) (X >>= f)
      = permWide (oSpec := oSpec) (StmtIn := StmtIn) X >>= fun a =>
          permWide (oSpec := oSpec) (StmtIn := StmtIn) (f a) := by
  simp only [permWide, liftComp_bind]

omit [SpongeUnit U] in
@[simp] lemma hashWide_bind {α β : Type}
    (X : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) α)
    (f : α → OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) β) :
    hashWide (oSpec := oSpec) (StmtIn := StmtIn) (X >>= f)
      = hashWide (oSpec := oSpec) (StmtIn := StmtIn) X >>= fun a =>
          hashWide (oSpec := oSpec) (StmtIn := StmtIn) (f a) := by
  simp only [hashWide, liftComp_bind]

omit [SpongeUnit U] in
/-- **The honest verifier's permutation queries land on the `p` slot** (never `p⁻¹`). -/
@[simp] lemma permWide_query (s : CanonicalSpongeState U) :
    permWide (oSpec := oSpec) (StmtIn := StmtIn)
        (query (spec := forwardPermutationOracle (CanonicalSpongeState U)) s :
          OracleComp (forwardPermutationOracle (CanonicalSpongeState U))
            (CanonicalSpongeState U))
      = query (spec := oSpec + duplexSpongeOracle StmtIn U)
          (Sum.inr (dsPermQuery s)) := rfl

omit [SpongeUnit U] in
/-- **`DuplexSponge.start`'s query lands on the `h` slot.** -/
@[simp] lemma hashWide_query (x : StmtIn) :
    hashWide (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (query (spec := StmtIn →ₒ Vector U (SpongeSize.C U)) x :
          OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) (Vector U (SpongeSize.C U)))
      = query (spec := oSpec + duplexSpongeOracle StmtIn U)
          (Sum.inr (dsHashQuery x)) := rfl

/-- A whole narrow-spec computation (`𝒱^{h,p}`'s own typing surface), embedded into the wide
sponge spec along the pinned lift. -/
def narrowWide {α : Type}
    (X : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α) :
    OracleComp (oSpec + duplexSpongeOracle StmtIn U) α :=
  liftComp X (oSpec + duplexSpongeOracle StmtIn U) (h := dsfsForwardToFullLift)

omit [SpongeUnit U] in
@[simp] lemma narrowWide_pure {α : Type} (a : α) :
    narrowWide (oSpec := oSpec) (StmtIn := StmtIn) (U := U) (pure a) = pure a := rfl

omit [SpongeUnit U] in
@[simp] lemma narrowWide_bind {α β : Type}
    (X : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α)
    (f : α → OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) β) :
    narrowWide (X >>= f)
      = narrowWide (oSpec := oSpec) (StmtIn := StmtIn) X >>= fun a => narrowWide (f a) := by
  simp only [narrowWide, liftComp_bind]

omit [SpongeUnit U] in
/-- **Bridge**: the `liftM` the verifier body actually uses agrees with the `liftComp` route
`permWide` is defined by.  (They are *not* definitionally equal — `liftM` on `OracleComp` and
`liftComp` on `OracleQuery` resolve their `SubSpec` chains independently — so this induction is
what lets the round induction rewrite the verifier body into `permWide` form.) -/
lemma narrowWide_liftM_perm {α : Type}
    (X : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    narrowWide (oSpec := oSpec) (StmtIn := StmtIn)
        (liftM X : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α)
      = permWide (oSpec := oSpec) (StmtIn := StmtIn) X := by
  induction X using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
      rw [liftM_bind, narrowWide_bind, permWide_bind]
      refine bind_congr fun a => ?_
      exact ih a

omit [SpongeUnit U] in
/-- **Bridge** for the hash slot (see `narrowWide_liftM_perm`). -/
lemma narrowWide_liftM_hash {α : Type}
    (X : OracleComp (StmtIn →ₒ Vector U (SpongeSize.C U)) α) :
    narrowWide (oSpec := oSpec) (StmtIn := StmtIn)
        (liftM X : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α)
      = hashWide (oSpec := oSpec) (StmtIn := StmtIn) X := by
  induction X using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
      rw [liftM_bind, narrowWide_bind, hashWide_bind]
      refine bind_congr fun a => ?_
      exact ih a

end WideLift

/-! ## 4. The verifier body

`runForwardVerifierWide` is `narrowWide` of `𝒱^{h,p}`'s body, and that body is
`start` → `absorb salt` → `deriveTranscriptDSFSAux` → ambient `V.verify`, with the trailing
`Option.getM` contributing nothing once `OptionT.run` is taken. -/

section VerifierBody

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn StmtOut : Type}
  {U : Type} [SpongeUnit U] [SpongeSize U] [codec : Codec pSpec U] {δ : ℕ}

/-- The ambient tail of `𝒱^{h,p}`: run `V.verify` on the derived transcript and halt on
reject, as an `OptionT.run`. -/
def verifyTail (V : Verifier oSpec StmtIn StmtOut pSpec) (x : StmtIn)
    (tr : pSpec.FullTranscript) :
    OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) (Option StmtOut) :=
  (((liftM ((V.verify x tr).run) :
      OptionT (OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U)) (Option StmtOut)) >>=
    fun v => v.getM :
      OptionT (OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U)) StmtOut)).run

omit [SpongeSize U] codec in
/-- `Option.getM` contributes nothing once the `OptionT` run is taken: it re-packages the
`Option` it was handed. -/
lemma optionT_run_getM {ι' : Type} {spec' : OracleSpec ι'} {α : Type} (v : Option α) :
    ((v.getM : OptionT (OracleComp spec') α)).run = pure v := by
  cases v <;> rfl

omit [SpongeUnit U] [SpongeSize U] codec in
/-- Peel an abort-free `OptionT` head.  This belongs to the verifier-body normalization,
not to the eager-cache walk atoms that used to import this module. -/
lemma optionT_run_bind_of_run_eq {ι' : Type} {spec' : OracleSpec ι'} {α β : Type}
    (Z : OptionT (OracleComp spec') α) (K : α → OptionT (OracleComp spec') β)
    (Y : OracleComp spec' α) (h : Z.run = Y >>= fun a => pure (some a)) :
    (Z >>= K).run = Y >>= fun a => (K a).run := by
  rw [OptionT.run_bind, h]
  simp only [Option.elimM, bind_assoc, pure_bind, Option.elim_some]

omit codec [SpongeUnit U] in
/-- The composite lift `OracleComp oSpec → OptionT (OracleComp (oSpec + 𝒪^{h,p}))` used by
`𝒱^{h,p}`'s ambient tail is abort-free: its `OptionT` run is the plain lift followed by
`some`.  (The two sides are *not* definitionally equal — the `MonadLiftT` chain routes through
`OptionT`'s `simulateQ`-based lift, whereas the right-hand side lifts at the `OracleComp`
level. The existing `monadLift_liftM_OptionT` law identifies these routes.) -/
lemma optionT_run_liftM_narrow {α : Type} (Z : OracleComp oSpec α) :
    (liftM Z : OptionT (OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U)) α).run
      = (liftM Z : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α) >>=
          fun a => pure (some a) := by
  rw [← OracleComp.monadLift_liftM_OptionT]
  simp only [OptionT.run_monadLift, monadLift_eq_self, bind_pure_comp]

omit codec [SpongeUnit U] in
/-- **The last lift bridge, pinned.**  Same as `narrowWide_liftM_ambient`, but landing on
`VerifierStacks.ambientWide`, a *definition* — so the result is one fixed term, not whatever
`MonadLiftT` chain the ambient context happens to synthesize (see the HAZARD note at
`VerifierStacks.hyb3Stack_liftM_ambient_of_query`). -/
lemma narrowWide_liftM_ambientWide {α : Type} (Z : OracleComp oSpec α) :
    narrowWide (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (liftM Z : OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) α)
      = ambientWide (StmtIn := StmtIn) (U := U) Z := by
  induction Z using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
      rw [liftM_bind, narrowWide_bind, ambientWide, simulateQ_bind, simulateQ_spec_query]
      refine bind_congr fun u => ?_
      rw [← ambientWide]
      exact ih u

omit codec [SpongeUnit U] in
/-- The ambient tail is the bare lift of `V.verify`'s run: the trailing `Option.getM` is
absorbed by the `OptionT` run. -/
lemma verifyTail_eq (V : Verifier oSpec StmtIn StmtOut pSpec) (x : StmtIn)
    (tr : pSpec.FullTranscript) :
    verifyTail (U := U) V x tr
      = (liftM ((V.verify x tr).run) :
          OracleComp (oSpec + duplexSpongeForwardOracle StmtIn U) (Option StmtOut)) :=
  Eq.trans (optionT_run_bind_of_run_eq _ _ _ (optionT_run_liftM_narrow ((V.verify x tr).run)))
    (Eq.trans (bind_congr fun v => optionT_run_getM v) (bind_pure _))

/-- **The honest verifier's walk, top level.**  One hash query (`DuplexSponge.start`), the salt
absorb, the per-round transcript derivation, then the ambient `V.verify` — and nothing else.
Each sponge factor is now in the form consumed by the native source-effect theorems. -/
lemma runForwardVerifierWide_eq
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (x : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    runForwardVerifierWide (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) δ V x π
      = hashWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) x) >>= fun sponge0 =>
        permWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.absorb sponge0 π.1.toList) >>= fun sponge =>
        narrowWide (oSpec := oSpec) (StmtIn := StmtIn)
          (ProtocolSpec.Messages.deriveTranscriptDSFSAux (pSpec := pSpec) (oSpec := oSpec)
            (U := U) (StmtIn := StmtIn) sponge π.2 (Fin.last n)) >>= fun p =>
        narrowWide (oSpec := oSpec) (StmtIn := StmtIn) (verifyTail V x p.2) := by
  have hbody : (((V.duplexSpongeFiatShamirForward (U := U) δ).verify x
        (fun i => match i with | ⟨0, _⟩ => π)).run)
      = ((ProtocolSpec.Messages.deriveTranscriptDSFS (pSpec := pSpec) (oSpec := oSpec)
          (U := U) x π.1 π.2) >>= fun p => verifyTail V x p.2) :=
    optionT_run_bind_of_run_eq _ _ _ (OptionT.run_lift _)
  unfold runForwardVerifierWide
  rw [← liftComp_dsfsForwardToFullLift]
  change narrowWide (oSpec := oSpec) (StmtIn := StmtIn)
      (((V.duplexSpongeFiatShamirForward (U := U) δ).verify x
        (fun i => match i with | ⟨0, _⟩ => π)).run) = _
  have hsalt : narrowWide (oSpec := oSpec) (StmtIn := StmtIn) (U := U)
        (ProtocolSpec.Messages.deriveTranscriptDSFS (pSpec := pSpec) (oSpec := oSpec)
          (U := U) x π.1 π.2)
      = hashWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) x) >>= fun sponge0 =>
        permWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.absorb sponge0 π.1.toList) >>= fun sponge =>
        narrowWide (oSpec := oSpec) (StmtIn := StmtIn)
          (ProtocolSpec.Messages.deriveTranscriptDSFSAux (pSpec := pSpec) (oSpec := oSpec)
            (U := U) (StmtIn := StmtIn) sponge π.2 (Fin.last n)) := by
    refine (narrowWide_bind _ _).trans ?_
    rw [narrowWide_liftM_hash]
    refine bind_congr fun sponge0 => (narrowWide_bind _ _).trans ?_
    rw [narrowWide_liftM_perm]
    rfl
  rw [hbody, narrowWide_bind]
  refine (congrArg (fun m => m >>= fun a => narrowWide (oSpec := oSpec) (StmtIn := StmtIn)
    (U := U) (verifyTail V x a.2)) hsalt).trans ?_
  exact (bind_assoc _ _ _).trans (bind_congr fun _ => bind_assoc _ _ _)

omit codec [SpongeUnit U] in
/-- **The ambient tail, pinned** — the form downstream files must use, so that
`VerifierStacks.hyb3Stack_ambientWide` applies to it from any context. -/
lemma narrowWide_verifyTail_ambientWide (V : Verifier oSpec StmtIn StmtOut pSpec) (x : StmtIn)
    (tr : pSpec.FullTranscript) :
    narrowWide (oSpec := oSpec) (StmtIn := StmtIn) (U := U) (verifyTail V x tr)
      = ambientWide (StmtIn := StmtIn) (U := U) ((V.verify x tr).run) := by
  rw [verifyTail_eq, narrowWide_liftM_ambientWide]

/-- **The honest verifier's walk, with the ambient tail pinned.**  Same as
`runForwardVerifierWide_eq_ambientTail`, but landing on `VerifierStacks.ambientWide`, which
`hyb3Stack_ambientWide` collapses to the shared `ambientStack` from *any* context. -/
lemma runForwardVerifierWide_eq_ambientWide
    (V : Verifier oSpec StmtIn StmtOut pSpec)
    (x : StmtIn) (π : DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) :
    runForwardVerifierWide (oSpec := oSpec) (StmtIn := StmtIn) (StmtOut := StmtOut)
        (pSpec := pSpec) (U := U) δ V x π
      = hashWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.start (U := U) (C := CanonicalSpongeState U) x) >>= fun sponge0 =>
        permWide (oSpec := oSpec) (StmtIn := StmtIn)
          (DuplexSponge.absorb sponge0 π.1.toList) >>= fun sponge =>
        narrowWide (oSpec := oSpec) (StmtIn := StmtIn)
          (ProtocolSpec.Messages.deriveTranscriptDSFSAux (pSpec := pSpec) (oSpec := oSpec)
            (U := U) (StmtIn := StmtIn) sponge π.2 (Fin.last n)) >>= fun p =>
        ambientWide (StmtIn := StmtIn) (U := U) ((V.verify x p.2).run) := by
  rw [runForwardVerifierWide_eq]
  exact bind_congr fun _ => bind_congr fun _ => bind_congr fun p =>
    narrowWide_verifyTail_ambientWide V x p.2

end VerifierBody

section SqueezeSplit
variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- Dependent-length form of the first exhausted-rate split.  The final rate-only verifier message
round must keep its output indexed by the original `verifierMessageSize i`, so this avoids rewriting
that length to a successor while still exposing the single first permutation query. -/
lemma rateOnly_duplexSqueeze_split_of_eq
    (sponge : CanonicalDuplexSponge U) (k : ℕ) (hk : k ≠ 0)
    (hpos : (sponge.squeezePos : ℕ) = (SpongeSize.R U)) :
    DuplexSponge.squeeze sponge k
      = (query (spec := forwardPermutationOracle (CanonicalSpongeState U)) sponge.state) >>=
        fun ps =>
          (DuplexSponge.squeeze
            ⟨ps, 0, (0 : Fin ((SpongeSize.R U) + 1)) + 1⟩ (k - 1)) >>= fun r =>
            pure ((r.1.insertIdx 0
              (squeezeAt (U := U) ps (0 : Fin ((SpongeSize.R U) + 1)))).cast
                (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk)), r.2) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [duplexSqueeze_succ_of_eq sponge j hpos]
  refine bind_congr fun ps => bind_congr fun r => ?_
  simp

end SqueezeSplit

section ResultMap

open OracleReduction DuplexSpongeFS.ProverTransform DuplexSpongeFS.DSTraceStorage

variable {n : ℕ} {pSpec : ProtocolSpec n} {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn : Type}
  [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]
  {U : Type} [SpongeUnit U] [SpongeSize U] [VCVCompatible U]
  [∀ i, VCVCompatible (pSpec.Message i)]
  [codec : Codec pSpec U]
  {δ : Nat}
  {Salt : Type} [VCVCompatible Salt] [SaltCodec U δ Salt]
  [DecidableEq StmtIn] [DecidableEq U]
  {T_H : Type} {T_P : Type}
  [LawfulTraceNablaImpl T_H T_P StmtIn U]

local notation "QState" => D2SQueryState StmtIn pSpec U δ T_H T_P

end ResultMap

end DuplexSpongeFS.KeyLemma
