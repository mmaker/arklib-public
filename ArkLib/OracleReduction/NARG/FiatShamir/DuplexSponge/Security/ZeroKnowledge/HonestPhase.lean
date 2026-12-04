/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.HybridBadProbability

/-!
# Honest-phase collision accounting

Restart the passive capacity monitor after the adversarial prefix. Only honest calls are
charged for new collisions; the prefix still contributes its endpoints to the exposure budget.
-/

@[expose] public section
noncomputable section
open OracleComp OracleSpec ProtocolSpec
namespace DuplexSpongeFS.ZeroKnowledge.HonestPhase
open PermutationConditioning ProgrammingEndpoints MixedCapacityBounds
open OracleComp.PermutationProgramming.KilledProgramming
open HybridBadProbability

variable {n : ℕ} {pSpec : ProtocolSpec n} {StmtIn WitIn StmtOut WitOut Output U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

@[reducible] noncomputable local instance sampleableSpongePerm :
    SampleableType (Equiv.Perm (CanonicalSpongeState U)) :=
  (SampleableType.ofFintype _)

/-- Honest salt-absorption and protocol-call budget, independent of the adversary. -/
def honestBudget (δ : ℕ) : ℕ :=
  TaggedCapacity.budget (pSpec := pSpec) (U := U) 0 δ

/-- Only honest calls generate newly charged capacity collisions. Existing prefix endpoints
remain in the table, giving a cross term rather than a square in adversarial queries. -/
theorem prEvent_monitoredHonest_capacity_le
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (δ : ℕ) (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmt : StmtIn) (wit : WitIn) (t : Tables (CanonicalSpongeState U))
    (ht : Nonempty (Extensions t.original)) {prefixBudget : ℕ}
    (hLen : t.combined.length ≤ prefixBudget) :
    Pr{let z ← monitoredHonest hashTable δ P stmt wit t false}[z.2.2 = true] ≤
      min 1 ((honestBudget (pSpec := pSpec) (U := U) δ *
        (2 * prefixBudget + honestBudget (pSpec := pSpec) (U := U) δ) : ℕ) /
          (Fintype.card U : ENNReal) ^ (SpongeSize.C U)) := by
  have hBound : IsQueryBoundP (honestSource (U := U) δ P stmt wit)
      (fun q => isSampleQuery q = true) (honestBudget (pSpec := pSpec) (U := U) δ) := by
    have h := TaggedGame.reindex_bound _ (TaggedBounds.prover_blocks_bound (U := U) δ P stmt wit)
    have h' : IsQueryBoundP (honestSource (U := U) δ P stmt wit)
        (fun q => TaggedGame.permutationQuery q = true)
        (honestBudget (pSpec := pSpec) (U := U) δ) := by
      simpa [honestSource, honestBudget, TaggedCapacity.budget, TaggedBounds.blockCost] using h
    exact (isQueryBoundP_congr_pred (fun q => by cases q <;> exact Iff.rfl)).mp h'
  have hb := probEvent_monitoredWithAux_le
    ⟨fun q => liftM (TaggedGame.auxiliaryImpl hashTable q)⟩
    ProgrammedSqueeze.stateEquiv.symm
    (honestSource (U := U) δ P stmt wit) t ht
    (TaggedCapacity.budget (pSpec := pSpec) (U := U) prefixBudget δ)
    (honestBudget (pSpec := pSpec) (U := U) δ) hBound
    (by simpa [honestBudget, TaggedCapacity.budget, Nat.add_assoc] using
      Nat.add_le_add_right hLen (honestBudget (pSpec := pSpec) (U := U) δ))
  have hcap : (fun state : CanonicalSpongeState U =>
      (ProgrammedSqueeze.stateEquiv.symm state).2) = CanonicalSpongeState.capacitySegment :=
    funext TaggedCapacity.stateEquiv_capacity
  rw [hcap] at hb
  have hcard : Fintype.card (Vector U (SpongeSize.C U)) = Fintype.card U ^ (SpongeSize.C U) := by
    rw [Fintype.card_congr Equiv.rootVectorEquivFin, Fintype.card_fun, Fintype.card_fin]
  have hnum : 2 * TaggedCapacity.budget (pSpec := pSpec) (U := U) prefixBudget δ -
      honestBudget (pSpec := pSpec) (U := U) δ =
      2 * prefixBudget + honestBudget (pSpec := pSpec) (U := U) δ := by
    simp only [honestBudget, TaggedCapacity.budget]
    omega
  exact le_min (prEvent_le_one _) (by
    simpa only [monitoredHonest, hcard, Nat.cast_pow, hnum] using hb)

variable [VCVCompatible StmtIn] [∀ i, VCVCompatible (pSpec.Challenge i)]

/-- Linear adversarial-query bound for bad tables in the actual eager hybrid.
The quadratic term contains only honest-call budgets. -/
theorem prEvent_eager_bad_le {admissible : StmtIn → WitIn → Prop} (δ : ℕ)
    (P : Prover unifSpec StmtIn WitIn StmtOut WitOut pSpec)
    (adversary : Reduction.NARGZKAdversary (duplexSpongeOracle StmtIn U) StmtIn WitIn
      (DSFSTypedNARGString (pSpec := pSpec) (U := U) δ) Output admissible)
    (hashTable : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (hnd : NondegenerateRounds pSpec) {prefixBudget : ℕ}
    (hPrefix : IsQueryBoundP adversary.choose
      (fun q => TaggedGame.publicPermutationQuery q = true) prefixBudget) :
    Pr{let z ← eagerHybridWithAux (TaggedGame.auxiliaryImpl hashTable)
        (TaggedGame.core δ P adversary)}[¬OracleComp.PermutationProgramming.KilledMass.Good z.1.2] ≤
      min 1 ((prefixBudget : ENNReal) / (Fintype.card U : ENNReal) ^ (min δ (SpongeSize.R U)) +
        (honestBudget (pSpec := pSpec) (U := U) δ *
          (2 * prefixBudget + honestBudget (pSpec := pSpec) (U := U) δ) : ℕ) /
            (Fintype.card U : ENNReal) ^ (SpongeSize.C U)) := by
  apply prEvent_eager_bad_le_of_conditional_replay (fun _ => false) δ P adversary hashTable hPrefix
    ((prefixBudget : ENNReal) / (Fintype.card U : ENNReal) ^ (min δ (SpongeSize.R U))) _
  · unfold splitCoreWithFlag
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun snap hsnap => ?_
    simp only [prEvent_norm]
    obtain ⟨hcompat, hempty, hlength⟩ :=
      monitoredPrefix_support hashTable adversary.choose hPrefix snap hsnap
    exact (prEvent_monitoredHonest_capacity_le hashTable δ P snap.1.1.1.1 snap.1.1.1.2
      snap.2.1 hcompat (by simpa [Tables.combined, hempty] using hlength)).trans
        (min_le_right _ _)
  · intro j _ snap hsnap _ p
    have hlength := (monitoredPrefix_support hashTable adversary.choose hPrefix snap hsnap).2.2
    exact (SaltEventProbability.prEvent_tagged_prover_outputSaltHit_firstBlock_le snap.2.1.original
      (hashTable snap.1.1.1.1) j.1.castSucc P (duplexSpongeOracleQueryImpl (hashTable, p.1))
      δ snap.1.1.1.1 snap.1.1.1.2 hnd).trans
        (ENNReal.div_le_div_right (Nat.cast_le.mpr hlength) _)

end DuplexSpongeFS.ZeroKnowledge.HonestPhase
