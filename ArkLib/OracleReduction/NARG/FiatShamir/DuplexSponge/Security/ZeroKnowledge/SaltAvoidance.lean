/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.EvalDist.Defs.Instances
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.Defs
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.SaltAbsorption
public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.ProgrammingFreshness

/-!
# Salt avoidance for a fixed planned verifier view

All prover messages are parameters of the supplied `PlannedVerifierView`. Before its first
positive verifier message, the compiler only absorbs these fixed prover messages: zero-length
verifier messages do not change the sponge or install an edge. The following lemmas expose this
compiler prefix and count salts whose forward absorption stays inside a fixed capacity-forest trace
and ends at one of its inputs. The argument works for zero salts, long salts, and empty prover
messages.

Trace restriction below is a relational interpretation of the actual oracle computation. It
keeps exactly the executions whose forward query-answer pairs belong to the fixed trace, and
does not assume any numerical bound on a whole hybrid game.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec ProtocolSpec
open scoped ENNReal

namespace DuplexSpongeFS.ZeroKnowledge.SaltAvoidance

open SaltForest SaltAbsorption CanonicalSpongeState

section RelationalTrace

variable {S : Type}

/-- A forward query may use precisely the answers present in the fixed trace. -/
def traceForwardImpl (trace : List (S × S)) : QueryImpl (forwardPermutationOracle S) SetM :=
  ⟨fun input => {output | (input, output) ∈ trace}⟩

/-- Relational interpretation retains a genuine executed log, with every answer allowed
by the supplied relation. This is not a substitute execution of the sponge algorithm. -/
theorem exists_log_of_mem_restricted
    {ι : Type} {spec : OracleSpec ι} {A : Type}
    (impl : QueryImpl spec SetM) (oa : OracleComp spec A) {result : A}
    (hRun : result ∈ support (simulateQ impl oa)) :
    ∃ log : QueryLog spec, (result, log) ∈ support oa.withQueryLog ∧
      ∀ entry ∈ log, entry.2 ∈ support (impl entry.1) := by
  induction oa using OracleComp.inductionOn with
  | pure value =>
    simp only [simulateQ_pure, mem_support_pure_iff] at hRun
    subst result
    exact ⟨[], by simp, by simp⟩
  | query_bind input next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hRun
    obtain ⟨answer, hAnswer, hNext⟩ := hRun
    obtain ⟨log, hLog, hAllowed⟩ := ih answer hNext
    refine ⟨⟨input, answer⟩ :: log, ?_, ?_⟩
    · rw [withQueryLog_bind, mem_support_bind_iff]
      refine ⟨(answer, [⟨input, answer⟩]), ?_, ?_⟩
      · rw [withQueryLog_query, mem_support_bind_iff]
        exact ⟨answer, mem_support_query input answer, by simp⟩
      · rw [support_map]
        exact ⟨(result, log), hLog, rfl⟩
    · intro entry hMem
      rcases List.mem_cons.mp hMem with rfl | hMem
      · exact hAnswer
      · exact hAllowed entry hMem

/-- Restricting the forward handler supplies exactly the trace-inclusion premise needed by
the operational `SaltAbsorption` bridge. -/
theorem absorbTrace_of_mem_restricted
    {U : Type} [SpongeUnit U] [SpongeSize U]
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (sponge : CanonicalDuplexSponge U) (units : List U)
    {target : CanonicalDuplexSponge U}
    (hRun : target ∈ support (simulateQ (traceForwardImpl trace) (sponge.absorb units))) :
    AbsorbTrace trace capacitySegment rateList (capacitySegment sponge.state)
      (absorbedPrefix sponge ++ units) target.state := by
  obtain ⟨log, hLog, hAllowed⟩ := exists_log_of_mem_restricted _ _ hRun
  apply absorbTrace_of_mem_support_withQueryLog trace sponge units hLog
  intro edge hEdge
  obtain ⟨entry, hEntry, rfl⟩ := List.mem_map.mp hEdge
  have hh := hAllowed entry hEntry
  change (entry.fst, entry.snd) ∈ trace at hh
  exact hh

end RelationalTrace

section FixedView

variable {n : Nat} {pSpec : ProtocolSpec n} {StmtIn U : Type}
  [SpongeUnit U] [SpongeSize U] [Codec pSpec U] [VCVCompatible U]

/-- `VCVCompatible` no longer bridges to `SampleableType` by instance search: both classes carry
computational data, so the bridge is a definition that call sites install locally (see
`OracleReduction/Prelude.lean`). Installing the same canonical choice in every module of this
development keeps the sampler terms syntactically equal across their statements. -/
noncomputable local instance : SampleableType U := (SampleableType.ofFintype _)

/-- Every verifier round preceding this boundary has encoded verifier message length zero. -/
def BeforeFirstPositive (i : Fin (n + 1)) : Prop :=
  ∀ j : pSpec.ChallengeIdx, j.1.1 < i.1 → verifierMessageSize j = 0

/-- An explicit first positive verifier message. Its index depends only on the protocol and codec,
not on the salt, completion, capacities, or padding samples. -/
structure FirstPositiveVerifierMessage (j : pSpec.ChallengeIdx) : Prop where
  positive : 0 < verifierMessageSize j
  before : BeforeFirstPositive (pSpec := pSpec) (U := U) j.1.castSucc

end FixedView

end DuplexSpongeFS.ZeroKnowledge.SaltAvoidance

/-!
## A fixed first positive verifier message

The boundary used by the salt event is selected from the protocol, before any sampling.
The complementary case includes protocols with no verifier message rounds.
-/

noncomputable section

open ProtocolSpec

namespace DuplexSpongeFS.ZeroKnowledge

variable {n : ℕ} {pSpec : ProtocolSpec n} {U : Type} [Codec pSpec U]

/-- The first positive verifier message is selected from the fixed protocol/codec, independently of
all sampled salts, prover messages and permutation answers. The all-zero case includes no verifier
messages. -/
theorem firstPositiveVerifierMessage_or_zero :
    (∃ i : pSpec.ChallengeIdx,
      SaltAvoidance.FirstPositiveVerifierMessage (pSpec := pSpec) (U := U) i) ∨
      (∀ i : pSpec.ChallengeIdx, verifierMessageSize (pSpec := pSpec) i = 0) := by
  classical
  by_cases hzero : ∀ i : pSpec.ChallengeIdx, verifierMessageSize (pSpec := pSpec) i = 0
  · exact Or.inr hzero
  · obtain ⟨j, hj⟩ := not_forall.mp hzero
    let positive := Finset.univ.filter
      (fun i : pSpec.ChallengeIdx => 0 < verifierMessageSize (pSpec := pSpec) i)
    have hnonempty : positive.Nonempty := ⟨j, by simp [positive]; omega⟩
    let first := positive.min' hnonempty
    have hfirst : first ∈ positive := Finset.min'_mem positive hnonempty
    refine Or.inl ⟨first, ⟨?_, ?_⟩⟩
    · exact (Finset.mem_filter.mp hfirst).2
    · intro k hk
      by_contra hsize
      have hmem : k ∈ positive := by simp [positive]; omega
      have hle : first ≤ k := Finset.min'_le positive k hmem
      have hleVal : first.1.1 ≤ k.1.1 := hle
      exact (Nat.not_lt_of_ge hleVal) (show k.1.1 < first.1.1 from hk)

end DuplexSpongeFS.ZeroKnowledge
