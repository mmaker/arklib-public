/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.DecoderBiasHop
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.Extractor

/-!
# Public query logs of the concrete D2S prover

The native codec bridge issues one Fiat–Shamir query for each source verifier-message query,
including a memo hit. Public logs retain those queries and ambient replies in chronological
order. The finite fiber sampler uses private coins, which do not enter the public log.

## Main results

* `d2sProgram_logged_evalDistEq` compares the total native prover’s public log and final FS
  and ambient states to running the total wrapper against the cached challenge-word source.
* `d2sAlgo_logged_evalDistEq` gives the same comparison for the wrapper with explicit abort.
* `cachedWordSource_run_log_cache_isSome_iff` describes the final word-cache domain.
-/

@[expose] public section
namespace Interactive.DuplexSponge
open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

private theorem withQueryLog_simulateQ_stateful_project
    {ι κ σ α β : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (inner : QueryImpl spec (StateT σ (OracleComp target)))
    (sourceLog : QueryLog spec → List β) (targetLog : QueryLog target → List β)
    (hsourceNil : sourceLog [] = []) (htargetNil : targetLog [] = [])
    (hsourceAppend : ∀ s t, sourceLog (s ++ t) = sourceLog s ++ sourceLog t)
    (htargetAppend : ∀ s t, targetLog (s ++ t) = targetLog s ++ targetLog t)
    (hstep : ∀ q state, (fun z => ((z.1.1, targetLog z.2), z.1.2)) <$>
      ((inner q).run state).withQueryLog =
        (fun z => ((z.1, sourceLog [⟨q, z.1⟩]), z.2)) <$> (inner q).run state)
    (program : OracleComp spec α) (state : σ) :
    (fun z => ((z.1.1, targetLog z.2), z.1.2)) <$>
      ((simulateQ inner program).run state).withQueryLog =
        (fun z => ((z.1.1, sourceLog z.1.2), z.2)) <$>
          (simulateQ inner program.withQueryLog).run state := by
  induction program using OracleComp.inductionOn generalizing state with
  | pure x => simp [hsourceNil, htargetNil]
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      withQueryLog_bind, withQueryLog_query, _root_.map_bind,
      bind_assoc, LawfulMonad.pure_bind, Functor.map_map, Prod.map, id_eq,
      htargetAppend]
    have h := congrArg (fun z => z >>= fun r =>
      (fun a => ((a.1.1, r.1.2 ++ targetLog a.2), a.1.2)) <$>
        ((simulateQ inner (next r.1.1)).run r.2).withQueryLog) (hstep q state)
    simp only [bind_map_left] at h
    refine h.trans ?_
    refine bind_congr fun r => ?_
    have htail := congrArg (Functor.map (fun z =>
      ((z.1.1, sourceLog [⟨q, r.1⟩] ++ z.1.2), z.2))) (ih r.1 r.2)
    simpa only [simulateQ_map, StateT.run_map, Functor.map_map, Function.comp_def,
      Prod.map, id_eq, hsourceAppend] using htail


variable {ι StmtIn U : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : Protocol}
  [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [Fintype U]

local notation "Key" => StmtIn × Vector U δ × ChallengeNode plainRoles protocol
local notation "FS" =>
  unifSpec + (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
local notation "UnSalted" => unifSpec + (ambient + TraceTransform.targetSpec StmtIn U δ protocol)
local notation "Source" => TraceTransform.targetSpec StmtIn U δ protocol + unifSpec
local notation "WSpec" c => challengeWordSpec StmtIn U δ c
local notation "FullSpec" c => unifSpec + (ambient + WSpec c)
local notation "Memo" c => TraceTransform.Memo StmtIn U δ c
local notation "WC" c => OracleSpec.QueryCache (WSpec c)
local notation "KC" =>
  OracleSpec.QueryCache (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))

local notation "Public" => ambient + TraceTransform.targetSpec StmtIn U δ protocol
local notation "SaltedPublic" => ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)

/-- Drop private coins and retain the decoded verifier message at each word-query occurrence. -/
def decodedWordLog (codec : Codec protocol U) (log : QueryLog (FullSpec codec)) :
    QueryLog Public :=
  log.publicQueries.map fun
  | ⟨.inl q, answer⟩ => ⟨.inl q, answer⟩
  | ⟨.inr key, answer⟩ => ⟨.inr key, answer.1⟩

private def sourcePublicLog (log : QueryLog Source) : QueryLog Public :=
  log.fst.map fun entry => ⟨.inr entry.1, entry.2⟩

omit [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [Fintype U] in
private theorem codecSource_withQueryLog {α : Type} (p : OracleComp Source α) :
    (fun z => (z.1, z.2.publicQueries)) <$>
      (simulateQ (codecSource (ambient := ambient)) p).withQueryLog =
        simulateQ codecSource
          ((fun z => (z.1, sourcePublicLog (ambient := ambient) z.2)) <$> p.withQueryLog) := by
  apply withQueryLog_simulateQ_project codecSource sourcePublicLog QueryLog.publicQueries
    rfl rfl
    (by intros; simp only [sourcePublicLog, QueryLog.fst_append, List.map_append])
    (by intros; exact QueryLog.snd_append _ _)
  rintro (key | n)
  · change _ = (fun r => (r, ([⟨.inr key, r⟩] : QueryLog Public))) <$>
      (query (spec := UnSalted) (.inr (.inr key)) : OracleComp UnSalted _)
    change (fun z => (z.1, z.2.publicQueries)) <$>
      (query (spec := UnSalted) (.inr (.inr key)) : OracleComp UnSalted _).withQueryLog = _
    erw [withQueryLog_query]
    simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
    rfl
  · change (fun z => (z.1, z.2.publicQueries)) <$>
      (query (spec := UnSalted) (.inl n) : OracleComp UnSalted _).withQueryLog =
      (fun r => (r, ([] : QueryLog Public))) <$>
        (query (spec := UnSalted) (.inl n) : OracleComp UnSalted _)
    erw [withQueryLog_query]
    simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
    rfl

private theorem codecBridge_log_step (codec : Codec protocol U) (key : Key) (memo : Memo codec) :
    (fun z => ((z.1.1, sourcePublicLog (ambient := ambient) z.2), z.1.2)) <$>
      ((by classical exact (codecBridge codec key).run memo) :
        OracleComp Source ((WSpec codec).Range key × Memo codec)).withQueryLog =
      (fun z => ((z.1, ([⟨.inr key, z.1.1⟩] : QueryLog Public)), z.2)) <$>
        ((by classical exact (codecBridge codec key).run memo) :
          OracleComp Source ((WSpec codec).Range key × Memo codec)) := by
  classical
  simp only [codecBridge, StateT.run_bind, StateT.run_lift, StateT.run_get,
    LawfulMonad.pure_bind, bind_assoc]
  rw [withQueryLog_bind]
  erw [withQueryLog_query (spec := Source) (.inl key)]
  simp only [bind_assoc, LawfulMonad.pure_bind, _root_.map_bind]
  congr 1
  funext answer
  cases hm : memo.dlookup key with
  | some word =>
    rfl
  | none =>
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_set,
      LawfulMonad.pure_bind, bind_assoc, Functor.map_map]
    let p := UniformPreimage.sampleUniformPreimage (codec.decode key.2.2) answer
      (UniformPreimage.preimage_nonempty _ (codec.decode_surjective _) answer)
    let K : Vector U (codec.challengeSize key.2.2) → (WSpec codec).Range key × Memo codec :=
      fun word => ((answer, word), memo ++ [⟨key, word⟩])
    change (fun z => ((z.1.1, sourcePublicLog
      (⟨.inl key, answer⟩ :: z.2)), z.1.2)) <$>
      ((liftComp p Source >>= fun w => pure (K w))).withQueryLog =
        (fun z => ((z.1, ([⟨.inr key, z.1.1⟩] : QueryLog Public)), z.2)) <$>
          (liftComp p Source >>= fun w => pure (K w))
    rw [withQueryLog_bind]
    simp only [withQueryLog_pure, LawfulApplicative.map_pure,
      _root_.map_bind, Prod.map, id_eq, List.append_nil]
    have h := congrArg (Functor.map (fun z : Vector U (codec.challengeSize key.2.2) ×
        QueryLog (TraceTransform.targetSpec StmtIn U δ protocol) =>
      (((K z.1).1, (⟨.inr key, answer⟩ :: z.2.map
        (fun e => ⟨.inr e.1, e.2⟩) : QueryLog Public)), (K z.1).2)))
      (fst_withQueryLog_liftComp_right
        (publicSpec := TraceTransform.targetSpec StmtIn U δ protocol) p)
    simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind, List.map_nil] at h
    simpa only [sourcePublicLog, QueryLog.fst, List.filterMap_cons, List.map_cons,
      K] using h


private theorem nativeCodecImpl_log_step (codec : Codec protocol U)
    (q : (FullSpec codec).Domain) (memo : Memo codec) :
    (fun z => ((z.1.1, z.2.publicQueries), z.1.2)) <$>
      (((nativeCodecImpl codec) q).run memo).withQueryLog =
      (fun z => ((z.1, decodedWordLog codec [⟨q, z.1⟩]), z.2)) <$>
        (((nativeCodecImpl codec) q).run memo) := by
  classical
  rcases q with n | q | key
  · have h : (((nativeCodecImpl codec) (.inl n)).run memo) =
        (fun x => (x, memo)) <$> (query (spec := UnSalted) (.inl n) : OracleComp UnSalted _) := by
      change ((StateT.lift (query (spec := UnSalted) (.inl n)) :
        StateT (Memo codec) (OracleComp UnSalted) _).run memo) = _
      rw [StateT.run_lift, LawfulMonad.bind_pure_comp]
    rw [h, withQueryLog_map]
    erw [withQueryLog_query (spec := UnSalted) (.inl n)]
    rw [← LawfulMonad.bind_pure_comp]
    simp only [Functor.map_map]
    rfl
  · have h : (((nativeCodecImpl codec) (.inr (.inl q))).run memo) =
        (fun x => (x, memo)) <$>
          (query (spec := UnSalted) (.inr (.inl q)) : OracleComp UnSalted _) := by
      change ((StateT.lift (query (spec := UnSalted) (.inr (.inl q))) :
        StateT (Memo codec) (OracleComp UnSalted) _).run memo) = _
      rw [StateT.run_lift, LawfulMonad.bind_pure_comp]
    rw [h, withQueryLog_map]
    erw [withQueryLog_query (spec := UnSalted) (.inr (.inl q))]
    rw [← LawfulMonad.bind_pure_comp]
    simp only [Functor.map_map]
    rfl
  · let p := (codecBridge codec key).run memo
    change (fun z => ((z.1.1, z.2.publicQueries), z.1.2)) <$>
      (simulateQ codecSource p).withQueryLog =
      (fun z => ((z.1, decodedWordLog codec [⟨.inr (.inr key), z.1⟩]), z.2)) <$>
        simulateQ codecSource p
    let rezip := fun z : (((WSpec codec).Range key × Memo codec) × QueryLog Public) =>
      ((z.1.1, z.2), z.1.2)
    have hr := congrArg (Functor.map rezip) (codecSource_withQueryLog (ambient := ambient) p)
    simp only [simulateQ_map, Functor.map_map] at hr ⊢
    refine hr.trans ?_
    rw [← simulateQ_map]
    have hs := codecBridge_log_step (ambient := ambient) codec key memo
    rw [hs, simulateQ_map]
    rfl


private theorem codecTransform_log (codec : Codec protocol U) {α : Type}
    (p : OracleComp (FullSpec codec) α) :
    (fun z => (z.1, z.2.publicQueries)) <$>
      (show OracleComp UnSalted α from (by
        classical
        exact codecTransform codec p)).withQueryLog =
        (show OracleComp UnSalted _ from (by
          classical
          exact codecTransform codec
            ((fun z => (z.1, decodedWordLog codec z.2)) <$> p.withQueryLog))) := by
  have h := withQueryLog_simulateQ_stateful_project (nativeCodecImpl codec)
    (decodedWordLog codec) QueryLog.publicQueries rfl rfl
    (by intros; simp only [decodedWordLog, QueryLog.publicQueries,
      QueryLog.snd_append, List.map_append])
    (by intros; exact QueryLog.snd_append _ _) (nativeCodecImpl_log_step codec) p []
  have hm := congrArg (Functor.map Prod.fst) h
  rw [codecTransform_eq_nativeCodecImpl, withQueryLog_map, codecTransform_eq_nativeCodecImpl]
  simpa only [Functor.map_map, simulateQ_map, StateT.run_map] using hm

omit [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [Fintype U] in
private theorem saltedSource_log {α : Type} (p : OracleComp UnSalted α) :
    (fun z => (z.1, z.2.publicQueries)) <$>
      (simulateQ saltedSource p : OracleComp FS α).withQueryLog =
        simulateQ saltedSource
          ((fun z => (z.1, saltedLog z.2.publicQueries)) <$> p.withQueryLog) := by
  apply withQueryLog_simulateQ_project saltedSource
    (fun z => saltedLog z.publicQueries) QueryLog.publicQueries rfl rfl
    (by intros; simp only [saltedLog, QueryLog.publicQueries, QueryLog.snd_append, List.map_append])
    (by intros; apply QueryLog.snd_append)
  rintro (n | q | key)
  · change (fun z => (z.1, z.2.publicQueries)) <$>
      (query (spec := FS) (.inl n) : OracleComp FS _).withQueryLog = _
    erw [withQueryLog_query (spec := FS) (.inl n)]
    simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
    rfl
  · change (fun z => (z.1, z.2.publicQueries)) <$>
      (query (spec := FS) (.inr (.inl q)) : OracleComp FS _).withQueryLog = _
    erw [withQueryLog_query (spec := FS) (.inr (.inl q))]
    simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
    rfl
  · change (fun z => (z.1, z.2.publicQueries)) <$>
      (show OracleComp FS _ from
        (query (spec := FS) (.inr (.inr (key.1, saltedNode key.2.1 key.2.2)))) >>= fun a =>
          pure (challengeOfKeyed key a)).withQueryLog = _
    rw [withQueryLog_bind]
    erw [withQueryLog_query]
    simp only [withQueryLog_pure, map_eq_pure_bind,
      bind_assoc, LawfulMonad.pure_bind, List.append_nil, Prod.map, id_eq]
    rfl

private theorem codecTransform_saltedSource_log (codec : Codec protocol U) {α : Type}
    (p : OracleComp (FullSpec codec) α) :
    (fun z => (z.1, z.2.publicQueries)) <$>
      (simulateQ (saltedSource : QueryImpl UnSalted (OracleComp FS))
        (by classical exact codecTransform codec p)).withQueryLog =
      simulateQ saltedSource (by
        classical
        exact (fun z => (z.1, saltedLog z.2)) <$>
          codecTransform codec
            ((fun z => (z.1, decodedWordLog codec z.2)) <$> p.withQueryLog)) := by
  classical
  rw [saltedSource_log]
  congr 1
  have h := congrArg (Functor.map (fun z : α × QueryLog Public => (z.1, saltedLog z.2)))
    (codecTransform_log codec p)
  simpa only [Functor.map_map] using h


omit [Fintype U] in
/-- Every verifier-message word in the recorded source log is retained in the final cache. -/
theorem cachedWordSource_run_log_cache (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (WSpec codec) ProbComp)
    {α : Type} (p : OracleComp (FullSpec codec) α)
    (state : world.State × (WSpec codec).QueryCache) :
    ∀ z ∈ support ((simulateQ (cachedWordSourceImpl codec world sampler) p.withQueryLog).run state),
      state.2 ≤ z.2.2 ∧
        ∀ (key : (WSpec codec).Domain) (word : (WSpec codec).Range key),
          (⟨.inr (.inr key), word⟩ : Sigma (FullSpec codec)) ∈ z.1.2 →
            z.2.2 key = some word := by
  induction p using OracleComp.inductionOn generalizing state with
  | pure a =>
    intro z hz
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    simp
  | query_bind q next ih =>
    intro z hz
    simp only [withQueryLog_bind, withQueryLog_query, bind_assoc, LawfulMonad.pure_bind,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_map, StateT.run_map,
      mem_support_bind_iff, _root_.support_map, Set.mem_image] at hz
    obtain ⟨first, hf, last, hl, rfl⟩ := hz
    have hl' := ih first.1 first.2 last hl
    have hstep : state.2 ≤ first.2.2 ∧
        ∀ (key : (WSpec codec).Domain) (word : (WSpec codec).Range key),
          (⟨q, first.1⟩ : Sigma (FullSpec codec)) = ⟨.inr (.inr key), word⟩ →
            first.2.2 key = some word := by
      rcases q with n | q | q
      · change first ∈ support ((fun u => (u, state)) <$>
          (query (spec := unifSpec) n : ProbComp _)) at hf
        rw [_root_.support_map] at hf
        obtain ⟨_, _, rfl⟩ := hf
        exact ⟨le_rfl, fun _ _ h => by cases h⟩
      · rcases state with ⟨a, c⟩
        change first ∈ support ((fun u => (u.1, (u.2, c))) <$> (world.impl q).run a) at hf
        rw [_root_.support_map] at hf
        obtain ⟨_, _, rfl⟩ := hf
        exact ⟨le_rfl, fun _ _ h => by cases h⟩
      · rcases state with ⟨a, c⟩
        change first ∈ support ((fun u => (u.1, (a, u.2))) <$>
          (sampler.withCaching q).run c) at hf
        rw [_root_.support_map] at hf
        obtain ⟨u, hu, rfl⟩ := hf
        refine ⟨QueryImpl.withCaching_cache_le sampler _ _ u hu, ?_⟩
        intro key word he
        have hk : q = key := Sum.inr.inj (Sum.inr.inj (congrArg Sigma.fst he))
        subst key
        have hw : u.1 = word := eq_of_heq (Sigma.mk.inj_iff.mp he).2
        subst word
        exact QueryImpl.withCaching_run_caches sampler q c u hu
    refine ⟨hstep.1.trans hl'.1, ?_⟩
    intro key word hw
    change (⟨.inr (.inr key), word⟩ : Sigma (FullSpec codec)) ∈
      (⟨q, first.1⟩ :: last.1.2) at hw
    rcases List.mem_cons.mp hw with hw | hw
    · exact hl'.1 (hstep.2 key word hw.symm)
    · exact hl'.2 key word hw


/-- Retain the unsalted key of a verifier-message word query in the source log. -/
def sourceWordKey (codec : Codec protocol U) : Sigma (FullSpec codec) → Option Key
  | ⟨.inr (.inr key), _⟩ => some key
  | _ => none

omit [Fintype U] in
/-- The final word cache contains exactly the initial keys and the logged word-query keys. -/
theorem cachedWordSource_run_log_cache_isSome_iff (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (WSpec codec) ProbComp)
    {α : Type} (p : OracleComp (FullSpec codec) α)
    (state : world.State × (WSpec codec).QueryCache) :
    ∀ z ∈ support ((simulateQ (cachedWordSourceImpl codec world sampler) p.withQueryLog).run state),
      ∀ key : (WSpec codec).Domain, (z.2.2 key).isSome ↔
        (state.2 key).isSome ∨ key ∈ z.1.2.filterMap (sourceWordKey codec) := by
  induction p using OracleComp.inductionOn generalizing state with
  | pure a =>
    intro z hz
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    simp
  | query_bind q next ih =>
    intro z hz key
    simp only [withQueryLog_bind, withQueryLog_query, bind_assoc, LawfulMonad.pure_bind,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_map, StateT.run_map,
      mem_support_bind_iff, _root_.support_map, Set.mem_image] at hz
    obtain ⟨first, hf, last, hl, rfl⟩ := hz
    have hstep : (first.2.2 key).isSome ↔
        (state.2 key).isSome ∨ key ∈
          ([⟨q, first.1⟩] : QueryLog (FullSpec codec)).filterMap (sourceWordKey codec) := by
      rcases q with n | q | q
      · change first ∈ support ((fun u => (u, state)) <$>
          (query (spec := unifSpec) n : ProbComp _)) at hf
        rw [_root_.support_map] at hf
        obtain ⟨_, _, rfl⟩ := hf
        simp [sourceWordKey]
      · rcases state with ⟨a, c⟩
        change first ∈ support ((fun u => (u.1, (u.2, c))) <$> (world.impl q).run a) at hf
        rw [_root_.support_map] at hf
        obtain ⟨_, _, rfl⟩ := hf
        simp [sourceWordKey]
      · rcases state with ⟨a, c⟩
        change first ∈ support ((fun u => (u.1, (a, u.2))) <$>
          (sampler.withCaching q).run c) at hf
        rw [_root_.support_map] at hf
        obtain ⟨u, hu, rfl⟩ := hf
        change (u.2 key).isSome ↔ (c key).isSome ∨ key ∈
          ([⟨.inr (.inr q), u.1⟩] : QueryLog (FullSpec codec)).filterMap (sourceWordKey codec)
        rw [QueryImpl.withCaching_run_eq_cacheQuery sampler hu]
        by_cases hk : key = q
        · subst key
          simp [sourceWordKey]
        · simp [sourceWordKey, hk]
    change (last.2.2 key).isSome ↔ (state.2 key).isSome ∨
      key ∈ (([⟨q, first.1⟩] : QueryLog (FullSpec codec)) ++ last.1.2).filterMap
        (sourceWordKey codec)
    rw [ih first.1 first.2 last hl key, hstep, List.filterMap_append, List.mem_append, or_assoc]

omit [Fintype U] in
/-- With an empty initial cache, every retained key comes from the actual source log. -/
theorem cachedWordSource_run_log_empty_cache_isSome_iff (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (WSpec codec) ProbComp)
    {α : Type} (p : OracleComp (FullSpec codec) α) (a : world.State) :
    ∀ z ∈ support ((simulateQ (cachedWordSourceImpl codec world sampler) p.withQueryLog).run
        (a, ∅)), ∀ key : (WSpec codec).Domain,
        (z.2.2 key).isSome ↔ key ∈ z.1.2.filterMap (sourceWordKey codec) := by
  intro z hz key
  simpa using cachedWordSource_run_log_cache_isSome_iff codec world sampler p (a, ∅) z hz key


variable
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]

/-- Run the native codec bridge in the salted FS game and retain its actual public query log.
The cache side preserves the chronological word log and includes every memo-hit query. -/
theorem codecTransform_saltedSource_logged_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (p : OracleComp (FullSpec codec) α) (a : world.State) :
    (simulateQ (fsGameImpl world) ((fun z => (z.1, z.2.publicQueries)) <$>
      (simulateQ (saltedSource (δ := δ)) (by
        classical
        exact codecTransform codec p)).withQueryLog)).run
        (a, ∅) =ᵈ
      (fun z => ((z.1.1, saltedLog (decodedWordLog codec z.1.2)),
        (z.2.1, keyedCacheOf z.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
          p.withQueryLog).run (a, ∅) := by
  rw [codecTransform_saltedSource_log]
  let decode : α × QueryLog (FullSpec codec) → α × QueryLog Public :=
    fun z => (z.1, decodedWordLog codec z.2)
  let salt : α × QueryLog Public → α × QueryLog SaltedPublic :=
    fun z => (z.1, saltedLog z.2)
  have h := (codecTransform_saltedSource_evalDistEq codec world
    (decode <$> p.withQueryLog) a).map
      (fun z => (salt z.1, z.2))
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map, decode, salt] using h

variable [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)]

/-- Public logging of `d2sProgram` retains precisely the ambient and decoded source replies,
including repeated FS keys, and the final state of both the ambient world and FS oracle. -/
theorem d2sProgram_logged_evalDistEq (codec : Codec protocol U) [Codec.MessageParser codec]
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (p : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) :
    (simulateQ (fsGameImpl world) ((fun z => (z.1, z.2.publicQueries)) <$>
      (d2sProgram (δ := δ) codec p).withQueryLog)).run (a, ∅) =ᵈ
      (fun z => ((z.1.1, saltedLog (decodedWordLog codec z.1.2)),
        (z.2.1, keyedCacheOf z.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
          (D2SQuery.transformTotal codec p).withQueryLog).run (a, ∅) := by
  exact codecTransform_saltedSource_logged_evalDistEq codec world _ a


/-- The FS public log of the partial wrapper records queries up to an abort, if it aborts. -/
theorem d2sAlgo_logged_evalDistEq (codec : Codec protocol U) [Codec.MessageParser codec]
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (p : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) :
    (simulateQ (fsGameImpl world) ((fun z => (z.1, z.2.publicQueries)) <$>
      (simulateQ (saltedSource (δ := δ)) (by
        classical
        exact (d2sAlgo (δ := δ) codec p).run)).withQueryLog)).run (a, ∅) =ᵈ
      (fun z => ((z.1.1, saltedLog (decodedWordLog codec z.1.2)),
        (z.2.1, keyedCacheOf z.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
          (D2SQuery.transform codec p).run.withQueryLog).run (a, ∅) := by
  exact codecTransform_saltedSource_logged_evalDistEq codec world _ a

end Interactive.DuplexSponge
