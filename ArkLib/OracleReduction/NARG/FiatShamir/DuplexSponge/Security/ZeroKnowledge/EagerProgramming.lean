/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.EvalDist.EvalDistEq

public import
  ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Security.ZeroKnowledge.ProgrammingEndpoints
public import ArkLib.Security.PermutationProgramming.KilledProgramming
public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind

/-!
# Adaptive eager permutation programming up to the actual hybrid bad event

The eager hybrid samples one uniform base permutation, answers normal queries with it,
draws independent uniform programming targets, and finally installs the chronological program.
The eager real experiment answers every tagged permutation query with one uniform permutation.
Arbitrary common total auxiliary `ProbComp` queries may be interleaved adaptively.

Their joint output/table/full-permutation distance is bounded by the actual eager hybrid's
bad-table probability. Totality is proved internally, not required as an operational premise.
Identifying a DSFS compiler with this tagged source and bounding its bad-table probability
remain separate obligations.

Both eager endpoints are total `ProbComp` computations; their distance is `discreteTVDist`, and
the bad-table probability is a native event. Continuations that may fail are compared through
their total runs. The uniform eager permutation sampler is an instance argument.
-/

@[expose] public section

noncomputable section

open OracleComp OracleSpec MeasureTheory

namespace DuplexSpongeFS.ZeroKnowledge.EagerProgramming

open PermutationConditioning ProgrammingEndpoints
open OracleComp.PermutationProgramming.KilledProgramming
open OracleComp.PermutationProgramming.KilledMass

/-- A total joint completion cannot change an event of its retained original output.
Totality of the completion kernel is needed only on the support of the original draw. -/
theorem probEvent_complete_fst {A B : Type} (d : OptionT ProbComp A)
    (complete : A → OptionT ProbComp B)
    (h : Pr{let _ ← (do let a ← d; let b ← complete a; pure (a, b))}[True] = 1)
    (event : A → Prop) :
    Pr{let z ← (do let a ← d; let b ← complete a; pure (a, b))}[event z.1] =
      Pr{let a ← d}[event a] := by
  have hle (P : A → Prop) :
      Pr{let z ← (do let a ← d; let b ← complete a; pure (a, b))}[P z.1] ≤
        Pr{let a ← d}[P a] := by
    have hb := prEvent_bind_le_prEvent_add d
      (fun a => complete a >>= fun b => (pure (a, b) : OptionT ProbComp (A × B)))
      P (fun z => P z.1) (ε := 0) fun a ha => by
        simp only [prEvent_norm]
        exact (prEvent_eq_zero_of_forall_not _ _ fun _ => ha).le
    simpa only [add_zero] using hb
  have htot := prEvent_add_prEvent_not
    (do let a ← d; let b ← complete a; pure (a, b) : OptionT ProbComp (A × B))
    (fun z => event z.1)
  rw [← prEvent_true_eq_evalDist_apply_univ, prEvent_map, h] at htot
  have hd := prEvent_add_prEvent_not d event
  rw [← prEvent_true_eq_evalDist_apply_univ, prEvent_map] at hd
  have hd1 : Pr{let a ← d}[event a] + Pr{let a ← d}[¬event a] ≤ 1 :=
    hd ▸ prEvent_le_one _
  refine le_antisymm (hle event) ?_
  have hne : Pr{let z ← (do let a ← d; let b ← complete a; pure (a, b))}[¬event z.1] ≠ ⊤ :=
    ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
  refine (ENNReal.add_le_add_iff_right hne).mp ?_
  rw [htot]
  exact (add_le_add le_rfl (hle fun a => ¬event a)).trans hd1

variable {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]

omit [Fintype α] [DecidableEq α] [SampleableType α] in
private theorem empty_original_compatible :
    Nonempty (Extensions (emptyTables (α := α)).original) :=
  ⟨⟨Equiv.refl α, by simp [emptyTables]⟩⟩

/-- Completion preserves every hybrid output/table event, also for an arbitrary compatible
initial original trace and a possibly conflicting deferred program. -/
theorem probEvent_hybrid_finishWithAux {ι β : Type} {aux : OracleSpec ι}
    (auxImpl : QueryImpl aux ProbComp) (oa : OracleComp (aux + source α) β)
    (t : Tables α) (ht : Nonempty (Extensions t.original)) (event : β × Tables α → Prop) :
    Pr{let z ← (finish (withAux ⟨fun q => liftM (auxImpl q)⟩ hybridImpl) hybridCompletion
        oa t)}[event z.1] =
      Pr{let z ← (simulateQ (withAux ⟨fun q => liftM (auxImpl q)⟩ hybridImpl) oa).run t}[
        event z] :=
  probEvent_complete_fst
    ((simulateQ (withAux ⟨fun q => liftM (auxImpl q)⟩ hybridImpl) oa).run t)
    (fun z : β × Tables α => hybridCompletion z.2)
    (hybrid_finishWithAux_neverFail auxImpl oa t ht) event

/-- The eager hybrid and the lazy hybrid prefix have exactly the same table-event law.
The eager side is the actual unrestricted experiment. -/
theorem probEvent_eagerHybridWithAux [SampleableType (Equiv.Perm α)] {ι β : Type}
    {aux : OracleSpec ι} (auxImpl : QueryImpl aux ProbComp)
    (oa : OracleComp (aux + source α) β) (event : β × Tables α → Prop) :
    Pr{let z ← eagerHybridWithAux auxImpl oa}[event z.1] =
      Pr{let z ← ((simulateQ (withAux ⟨fun q => liftM (auxImpl q)⟩ hybridImpl) oa).run
        emptyTables)}[event z] := by
  rw [← probEvent_hybrid_finishWithAux auxImpl oa emptyTables empty_original_compatible event,
    OptionT.prEvent_eq_run,
    (evalDistEq_iff_evalDist_eq.mpr (hybrid_finishWithAux_empty auxImpl oa)).prEvent_eq,
    ← OptionT.prEvent_eq_run]
  exact (OptionT.prEvent_lift _ _).symm

omit [Fintype α] in
/-- Generic full-permutation adaptive programming bound. All total auxiliary queries
are allowed, and the right side is the bad-event probability of the actual eager hybrid.
There is no totality premise and no hidden conditional-permutation assumption. -/
theorem tvDist_eagerWithAux_le_bad [SampleableType (Equiv.Perm α)] {ι β : Type}
    {aux : OracleSpec ι} (auxImpl : QueryImpl aux ProbComp)
    (oa : OracleComp (aux + source α) β) :
    discreteTVDist (eagerHybridWithAux auxImpl oa) (eagerRealWithAux auxImpl oa) ≤
      (Pr{let z ← eagerHybridWithAux auxImpl oa}[¬Good z.1.2]).toReal := by
  let _ : Fintype α := Fintype.ofFinite α
  have h := tvDist_finishWithAux_le_bad ⟨fun q => liftM (auxImpl q)⟩ oa emptyTables
    (hybrid_prefixWithAux_neverFail auxImpl oa emptyTables empty_original_compatible)
  rw [discreteTVDist.congr_evalDistEq
    (evalDistEq_iff_evalDist_eq.mpr (hybrid_finishWithAux_empty auxImpl oa))
    (evalDistEq_iff_evalDist_eq.mpr
      (real_finishWithAux_empty auxImpl oa)), OptionT.discreteTVDist_run_liftM] at h
  rw [probEvent_eagerHybridWithAux auxImpl oa (fun z => ¬Good z.2)]
  exact h

end DuplexSpongeFS.ZeroKnowledge.EagerProgramming
