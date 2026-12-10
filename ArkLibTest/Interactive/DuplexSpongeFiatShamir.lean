/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import ArkLib.Interactive.FiatShamir.DuplexSponge.Compiler
import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge

/-! Execute the duplex-sponge Fiat–Shamir compiler with distinct forward and inverse permutation
answers, and run its zero-knowledge simulator on a prover that masks its witness. -/

namespace Interactive.Tests.DuplexSpongeFiatShamir

open Interactive.DuplexSponge OracleComp OracleSpec

private instance : SpongeSize UInt8 where
  N := 2
  R := 1

private abbrev Word := Vector UInt8 1

private def protocol : Protocol :=
  .message Word fun _ => .challenge Word (.message Word fun _ => .done)

private def codec : DuplexSponge.Codec protocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => v
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => v
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  encode_injective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => Function.injective_id
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, .inl _⟩⟩ => Function.injective_id
    | .inr ⟨_, .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩⟩ => nomatch node
  decode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => v
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode_surjective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => Function.surjective_id
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

private abbrev ambient : OracleSpec Unit := Unit →ₒ Vector UInt8 2

private def source : Interactive.Proof ambient protocol Unit Unit where
  prover _ _ := pure ⟨#v[13], pure fun challenge => pure ⟨challenge, pure ((), ())⟩⟩
  verifier.verify _ tr :=
    let challenge : Word := tr.2.1
    if challenge == tr.2.2.1 then pure () else failure

private def compiled := Reduction.duplexSpongeFiatShamir source codec
  2 (liftM (ambient.query ()))

private abbrev Log := Array String

private def publicImpl : QueryImpl (ambient + duplexSpongeOracle Unit UInt8) (StateM Log) where
  toFun
    | .inl _ => fun log => (#v[7, 11], log.push "ambient")
    | .inr (.inl _) => fun log => (#v[0], log.push "hash")
    | .inr (.inr (.inl s)) => fun log => (s.map (· + 1), log.push "forward")
    | .inr (.inr (.inr s)) => fun log => (s.map (· - 1), log.push "inverse")

private def privateImpl : QueryImpl unifSpec (StateM Log) :=
  ⟨fun _ log => (0, log.push "uniform")⟩

private def runProver :=
  (simulateQ (privateImpl + publicImpl) (compiled.prover () ())).run #[]

private def runVerifier (proof : DuplexSponge.Proof UInt8 2 protocol) :=
  let tr : Transcript (Protocol.narg _) := ⟨proof, ()⟩
  (simulateQ publicImpl (compiled.verifier.verify () tr).run).run #[]

-- The compiler's explicit source lift keeps private and ambient queries out of all public
-- hash and permutation slots.
run_cmd do
  let sourceQueries : OracleComp (unifSpec + ambient) Unit := do
    let _ ← query (spec := unifSpec + ambient) (.inl 0)
    let _ ← query (spec := unifSpec + ambient) (.inr ())
    pure ()
  let (_, trace) := (simulateQ (privateImpl + publicImpl)
    (liftAmbient (StmtIn := Unit) (U := UInt8) sourceQueries)).run #[]
  unless trace == #["uniform", "ambient"] do
    throwError "source queries reached wrong oracle slots: {trace}"

-- Rate one forces three prover calls: the second salt byte, the first message, and the squeeze.
run_cmd do
  let (out, trace) := runProver
  let proof := out.1
  unless trace == #["hash", "ambient", "forward", "forward", "forward"] do
    throwError "unexpected prover queries: {trace}"
  let response : Word := proof.2.2.2.1
  unless proof.1 == #v[7, 11] && response == #v[14] do
    throwError "unexpected salted proof or challenge response"
  let (accepted, verifierTrace) := runVerifier proof
  unless accepted.isSome && verifierTrace == #["hash", "forward", "forward", "forward"] do
    throwError "unexpected verifier result or queries: {verifierTrace}"
  let forged := (proof.1, ⟨#v[13], (), #v[12], ()⟩)
  unless (runVerifier forged).1.isNone do
    throwError "the verifier accepted the inverse-permutation response"

/-! The prover and verifier both process a trailing verifier message. -/

private def trailingProtocol : Protocol := .message Word fun _ => .challenge Word .done

private def trailingCodec : DuplexSponge.Codec trailingProtocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => v
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  encode_injective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => Function.injective_id
    | .inr ⟨_, .inl _⟩ => nomatch h
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => v
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode_surjective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨_, .inl _⟩ => Function.surjective_id
    | .inr ⟨_, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

private def trailingSource :
    Interactive.Proof ambient trailingProtocol Unit Unit where
  prover _ _ := pure ⟨#v[13], pure fun _ => pure ((), ())⟩
  verifier.verify _ tr :=
    let challenge : Word := tr.2.1
    if challenge == #v[14] then pure () else failure

private def trailingCompiled :=
  Reduction.duplexSpongeFiatShamir trailingSource trailingCodec
    2 (liftM (ambient.query ()))

private def runTrailingVerifier (proof : DuplexSponge.Proof UInt8 2 trailingProtocol) :=
  let tr : Transcript (Protocol.narg _) := ⟨proof, ()⟩
  (simulateQ publicImpl
    (trailingCompiled.verifier.verify () tr).run).run #[]

run_cmd do
  let (out, trace) :=
    (simulateQ (privateImpl + publicImpl) (trailingCompiled.prover () ())).run #[]
  let proof := out.1
  unless trace == #["hash", "ambient", "forward", "forward", "forward"] do
    throwError "unexpected trailing verifier-message queries: {trace}"
  let (accepted, verifierTrace) := runTrailingVerifier proof
  unless accepted.isSome && verifierTrace == #["hash", "forward", "forward", "forward"] do
    throwError "unexpected verifier result or queries: {verifierTrace}"
  let forged := (proof.1, ⟨#v[12], ⟨⟩, ()⟩)
  unless (runTrailingVerifier forged).1.isNone do
    throwError "the trailing challenge does not depend on the absorbed message"

/-! When the first move is a verifier message, the prover squeezes it immediately after salting. -/

private def leadingProtocol : Protocol := .challenge Word (.message Word fun _ => .done)

private def leadingCodec : DuplexSponge.Codec leadingProtocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨⟨⟩, .inl _⟩ => v
    | .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩ => nomatch node
  encode_injective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨⟨⟩, .inl _⟩ => Function.injective_id
    | .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩ => nomatch node
  decode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => v
    | .inr ⟨⟨⟩, .inl _⟩ => nomatch h
    | .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩ => nomatch node
  decode_surjective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => Function.surjective_id
    | .inr ⟨⟨⟩, .inl _⟩ => nomatch h
    | .inr ⟨⟨⟩, .inr ⟨_, node⟩⟩ => nomatch node

private def leadingSource :
    Interactive.Proof ambient leadingProtocol Unit Unit where
  prover _ _ := pure fun challenge => pure ⟨challenge, pure ((), ())⟩
  verifier.verify _ tr :=
    let challenge : Word := tr.1
    if challenge == tr.2.1 then pure () else failure

private def leadingCompiled :=
  Reduction.duplexSpongeFiatShamir leadingSource leadingCodec
    2 (liftM (ambient.query ()))

private def runLeadingVerifier (proof : DuplexSponge.Proof UInt8 2 leadingProtocol) :=
  let tr : Transcript (Protocol.narg _) := ⟨proof, ()⟩
  (simulateQ publicImpl
    (leadingCompiled.verifier.verify () tr).run).run #[]

run_cmd do
  let (out, trace) :=
    (simulateQ (privateImpl + publicImpl) (leadingCompiled.prover () ())).run #[]
  let proof := out.1
  unless trace == #["hash", "ambient", "forward", "forward"] do
    throwError "unexpected prover queries: {trace}"
  let (accepted, verifierTrace) := runLeadingVerifier proof
  unless accepted.isSome && verifierTrace == #["hash", "forward", "forward"] do
    throwError "unexpected verifier result or queries: {verifierTrace}"
  let forged := (proof.1, ⟨⟨⟩, #v[0], ()⟩)
  unless (runLeadingVerifier forged).1.isNone do
    throwError "the verifier accepted a message that differs from the leading challenge"

/-! The first prover message selects whether the reduction has a final verifier message. -/

private def branchingTail : Bool → Protocol
  | false => .done
  | true => .challenge Word .done

private def branchingProtocol : Protocol := .message Bool branchingTail

private def branchWord (b : Bool) : Word := #v[if b then 13 else 12]

private theorem branchWord_injective : Function.Injective branchWord := by
  intro x y h
  cases x <;> cases y
  · rfl
  · exact False.elim ((by decide : branchWord false ≠ branchWord true) h)
  · exact False.elim ((by decide : branchWord true ≠ branchWord false) h)
  · rfl

private def branchingCodec : DuplexSponge.Codec branchingProtocol UInt8 where
  messageSize _ := 1
  challengeSize _ := 1
  encode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => branchWord v
    | .inr ⟨false, node⟩ => nomatch node
    | .inr ⟨true, .inl _⟩ => nomatch h
    | .inr ⟨true, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  encode_injective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => branchWord_injective
    | .inr ⟨false, node⟩ => nomatch node
    | .inr ⟨true, .inl _⟩ => nomatch h
    | .inr ⟨true, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode := fun ⟨node, h⟩ v =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨false, node⟩ => nomatch node
    | .inr ⟨true, .inl _⟩ => v
    | .inr ⟨true, .inr ⟨⟨⟩, node⟩⟩ => nomatch node
  decode_surjective := fun ⟨node, h⟩ =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨false, node⟩ => nomatch node
    | .inr ⟨true, .inl _⟩ => Function.surjective_id
    | .inr ⟨true, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

private def branchingSource : Interactive.Reduction ambient branchingProtocol Unit Bool Word
    Word where
  prover _ branch := match branch with
    | false => pure ⟨false, pure (#v[0], #v[0])⟩
    | true => pure ⟨true, pure fun challenge => do
      let challengeWord : Word := challenge
      let _ ← (unifSpec + ambient).query (.inl 0)
      let ambientWord : Vector UInt8 2 ← (unifSpec + ambient).query (.inr ())
      pure (challengeWord, #v[challengeWord[0] + ambientWord[0]])⟩
  verifier.verify _ tr :=
    match tr with
    | ⟨false, _⟩ => pure #v[0]
    | ⟨true, challenge, _⟩ => pure challenge

private def branchingCompiled := Reduction.duplexSpongeFiatShamir branchingSource branchingCodec
  2 (liftM (ambient.query ()))

run_cmd do
  for branch in [false, true] do
    let program := do
      let ⟨proof, finish⟩ ← branchingCompiled.prover () branch
      let result ← finish
      pure (proof, result)
    let ((proof, proverOut), proverTrace) := (simulateQ (privateImpl + publicImpl) program).run #[]
    let tr : Transcript (Protocol.narg _) := ⟨proof, ()⟩
    let (verified, verifierTrace) :=
      (simulateQ publicImpl (branchingCompiled.verifier.verify () tr).run).run #[]
    let word : Word := if branch then #v[14] else #v[0]
    let forwardCalls := Array.replicate (if branch then 3 else 2) "forward"
    let expectedWitness : Word := if branch then #v[21] else #v[0]
    let terminalQueries := if branch then #["uniform", "ambient"] else #[]
    let proofBranch : Bool := proof.2.1
    unless proofBranch == branch && proverOut == (word, expectedWitness) && verified == some word do
      throwError "unexpected prover output or verdict on branch {branch}"
    unless proverTrace == #["hash", "ambient"] ++ forwardCalls ++ terminalQueries &&
        verifierTrace == #["hash"] ++ forwardCalls do
      throwError "unexpected oracle queries on branch {branch}: {proverTrace}, {verifierTrace}"

/-! ## Simulator

`maskedSource` masks a witness byte with a private uniform byte, sends it, and echoes the
challenge. Its honest-verifier view is a uniform first message and a uniform challenge sent
twice, so `maskedViewSimulator` samples it from the statement alone. `zkSimulator` compiles the
simulated view into a proof and a permutation program; the compiled verifier accepts the proof
when the programmed edges answer its forward queries, and rejects it without them. -/

private instance : VCVCompatible UInt8 where
private instance : VCVCompatible Unit where

private instance (c : ChallengeNode plainRoles protocol) :
    DecidableEq (Interaction.TwoParty.Lens.Move plainRoles (c.val.position protocol)) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (DecidableEq Word)

private instance (c : ChallengeNode plainRoles protocol) :
    FinEnum (Vector UInt8 (codec.challengeSize c)) := vectorFinEnum UInt8 _

private def maskedSource :
    Interactive.Proof ambient protocol Unit UInt8 where
  prover _ w := do
    let r ← samplePrivateUniform UInt8
    pure ⟨#v[r + w], pure fun challenge => pure ⟨challenge, pure ((), ())⟩⟩
  verifier := source.verifier

/-- The honest-verifier view with first message `m` and challenge `c`, echoed. -/
private def maskedView (m c : Word) : HonestVerifierView ambient protocol :=
  let tr : Transcript protocol := ⟨m, c, c, ⟨⟩⟩
  ⟨tr.path, ⟨tr, rfl⟩, []⟩

private def maskedViewSimulator : HonestVerifierSimulator ambient Unit protocol :=
  fun _ => do
    let m ← $ᵗ Word
    let c ← $ᵗ Word
    pure (some (maskedView m c))

private def ambientImpl : QueryImpl ambient ProbComp := ⟨fun _ => $ᵗ (Vector UInt8 2)⟩

private def maskedSimulator :=
  zkSimulator (StmtIn := Unit) (U := UInt8) protocol codec
    (ChallengeSampler.uniform codec) (uniformSalt 2) (.ofStateless ambientImpl)
    maskedViewSimulator

private def maskedCompiled := Reduction.duplexSpongeFiatShamir maskedSource codec
  2 (liftM (uniformSalt 2))

/-- `publicImpl` with the forward permutation overridden on the programmed edges. -/
private def programmedImpl (edges : List (Vector UInt8 2 × Vector UInt8 2)) :
    QueryImpl (ambient + duplexSpongeOracle Unit UInt8) (StateM Log) where
  toFun
    | .inr (.inr (.inl s)) => fun log =>
        match edges.lookup s with
        | some t => (t, log.push "programmed")
        | none => (s.map (· + 1), log.push "forward")
    | q => publicImpl q

private def runMaskedVerifier (edges : List (Vector UInt8 2 × Vector UInt8 2))
    (proof : DuplexSponge.Proof UInt8 2 protocol) :=
  let tr : Transcript (Protocol.narg _) := ⟨proof, ()⟩
  (simulateQ (programmedImpl edges)
    (maskedCompiled.verifier.verify () tr).run).run #[]

run_cmd do
  let (result, trace) :=
    (simulateQ (privateImpl + publicImpl) (maskedSimulator ())).run #[]
  let some (proof, program) := result
    | throwError "the simulator returned no proof"
  let edges := match program with
    | (_, some edges) => edges
    | _ => []
  unless trace.contains "hash" && !trace.contains "inverse" && !trace.contains "ambient" do
    throwError "unexpected simulator queries: {trace}"
  let [(input, output)] := edges
    | throwError "the simulator should program exactly the challenge squeeze: {edges.length}"
  let realization : DuplexSpongeOracleFamily Unit UInt8 :=
    (⟨fun _ => #v[0]⟩, Equiv.refl _)
  let installed := programmedRealization realization edges
  unless Id.run (installed.realizationAnswer (.inr (.inl input))) == output &&
      Id.run (installed.realizationAnswer (.inr (.inr output))) == input do
    throwError "the installed program returned inconsistent forward or inverse answers"
  let (accepted, verifierTrace) := runMaskedVerifier edges proof
  unless accepted.isSome && verifierTrace.contains "programmed" do
    throwError "the verifier rejected the simulated proof: {verifierTrace}"
  unless (runMaskedVerifier [] proof).1.isNone do
    throwError "the verifier accepted the simulated proof without the programmed edges"

/-- A zero-round simulated view has an empty path and no programmed edges. -/
private def emptyCodec : DuplexSponge.Codec Protocol.done UInt8 where
  messageSize node := nomatch node.1
  challengeSize node := nomatch node.1
  encode node := nomatch node.1
  encode_injective node := nomatch node.1
  decode node := nomatch node.1
  decode_surjective node := nomatch node.1

private def emptySampler : ChallengeSampler Protocol.done emptyCodec where
  sample node := nomatch node.1

private def emptyViewSimulator : HonestVerifierSimulator ambient Unit Protocol.done :=
  fun _ =>
    let tr : Transcript Protocol.done := ⟨⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)

run_cmd do
  let simulator := zkSimulator (StmtIn := Unit) (U := UInt8)
    Protocol.done emptyCodec emptySampler (uniformSalt 1)
    (.ofStateless ambientImpl) emptyViewSimulator
  let (result, trace) := (simulateQ (privateImpl + publicImpl) (simulator ())).run #[]
  let some (proof, program) := result
    | throwError "the zero-round simulator returned no proof"
  unless proof.1 == #v[0] && trace == #["uniform", "hash"] do
    throwError "unexpected zero-round simulator proof or queries: {trace}"
  match program with
  | (none, some []) => pure ()
  | _ => throwError "the zero-round simulator returned a nonempty program"

/-! The simulator programs the terminal verifier message of the branch selected by the view. -/

private def branchingSampler : ChallengeSampler branchingProtocol branchingCodec where
  sample := fun ⟨node, h⟩ value =>
    match node with
    | .inl _ => nomatch h
    | .inr ⟨false, node⟩ => nomatch node
    | .inr ⟨true, .inl _⟩ => pure ⟨value, rfl⟩
    | .inr ⟨true, .inr ⟨⟨⟩, node⟩⟩ => nomatch node

private def branchingViewSimulator : HonestVerifierSimulator ambient Unit branchingProtocol :=
  fun _ =>
    let tr : Transcript branchingProtocol := ⟨true, #v[42], ()⟩
    pure (some ⟨tr.path, ⟨tr, rfl⟩, []⟩)

run_cmd do
  let simulator := zkSimulator (StmtIn := Unit) (U := UInt8)
    branchingProtocol branchingCodec branchingSampler (uniformSalt 2)
    (.ofStateless ambientImpl) branchingViewSimulator
  let (result, _) := (simulateQ (privateImpl + publicImpl) (simulator ())).run #[]
  let some (proof, (none, some edges)) := result
    | throwError "the terminal verifier message had no permutation program"
  unless edges.length == 1 do
    throwError "expected one programmed edge for the terminal verifier message: {edges.length}"
  let proofBranch : Bool := proof.2.1
  let tr : Transcript (Protocol.narg _) := ⟨proof, ()⟩
  let (verified, trace) :=
    (simulateQ (programmedImpl edges) (branchingCompiled.verifier.verify () tr).run).run #[]
  unless proofBranch && verified == some (#v[42] : Word) && trace.contains "programmed" do
    throwError "the verifier did not reconstruct the simulated terminal message: {trace}"

/-! ## First hybrid

The masked prover's compilation makes at most five permutation calls with salt length `2`,
rate `1`, and one-unit encodings. Against a chooser with three public permutation queries,
the real and programmed honest games are within `3/256 + 5 (2·3 + 5)/256 = 29/128`. -/

private abbrev input : Set (Unit × UInt8) := Set.univ

private theorem hasBudget : Codec.HasHonestBudget protocol codec 3 := by
  refine ⟨?_, fun _ => ⟨?_, ?_, fun _ => trivial⟩⟩
  · change 1 ≤ 3
    decide
  · simp only [Codec.child, codec]
    change 1 ≤ 2
    decide
  · simp only [Codec.child, codec]
    change 1 ≤ 1
    decide

private theorem card_UInt8 : Fintype.card UInt8 = 256 := by
  rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
  rfl

private theorem firstHybrid_bound {Output : Type}
    (adv : NARG.ZKDistinguisher (ambient + duplexSpongeOracle Unit UInt8) input
      (DuplexSponge.Proof UInt8 2 protocol) Output)
    (hQ : adv.choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      3) :
    discreteTVDist
      (NARG.zkRealExp maskedCompiled (idealWorldWith (.ofStateless ambientImpl)).toStatefulOracle
        adv)
      (FirstHybrid.programmedHonestGame protocol codec (liftM (uniformSalt 2)) maskedSource
        adv (.ofStateless ambientImpl)) ≤ 29 / 128 := by
  have h := FirstHybridBound.zkRealExp_tv_programmedHonestGame_le_bound (δ := 2) protocol codec
    maskedSource adv (.ofStateless ambientImpl) 3
    (rateBlocks UInt8 2 + 3) hQ
    fun stmt wit => HonestBudget.runProverFromStartTagged_bound codec 3 hasBudget _
      stmt (maskedSource.prover stmt wit)
  have hH : rateBlocks UInt8 2 + 3 = 5 := rfl
  have hR : SpongeSize.R UInt8 = 1 := rfl
  have hC : SpongeSize.C UInt8 = 1 := rfl
  rw [hH, hR, hC, card_UInt8] at h
  refine h.trans (le_of_eq ?_)
  norm_num

/-- A two-byte salt at rate one is counted as a two-byte guess in the full-salt bound. -/
private theorem firstHybrid_fullSalt_bound {Output : Type}
    (adv : NARG.ZKDistinguisher (ambient + duplexSpongeOracle Unit UInt8) input
      (DuplexSponge.Proof UInt8 2 protocol) Output)
    (hQ : adv.choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      3) :
    discreteTVDist
      (NARG.zkRealExp maskedCompiled (idealWorldWith (.ofStateless ambientImpl)).toStatefulOracle
        adv)
      (FirstHybrid.programmedHonestGame protocol codec (liftM (uniformSalt 2)) maskedSource
        adv (.ofStateless ambientImpl)) ≤ 16387 / 65536 := by
  have h := FullSaltBound.zkRealExp_tv_programmedHonestGame_le_fullSalt (δ := 2) codec
    maskedSource adv (.ofStateless ambientImpl) 3
    (rateBlocks UInt8 2 + 3) hQ
    fun stmt wit => HonestBudget.runProverFromStartTagged_bound codec 3 hasBudget _
      stmt (maskedSource.prover stmt wit)
  have hH : rateBlocks UInt8 2 + 3 = 5 := rfl
  have hC : SpongeSize.C UInt8 = 1 := rfl
  rw [hH, hC, card_UInt8] at h
  refine h.trans (le_of_eq ?_)
  norm_num

/-! ## Adaptive zero knowledge

`maskedSource` is honest-verifier zero knowledge with error zero: its first message is the
witness plus a uniform byte. The codec decodes by the identity, so the decoder bias is zero.
With `δ = 2`, rate `1` and capacity `1`, the honest budget is `⌈2/1⌉ + 1 + 1 + 1 = 5`, and the
compiled prover is zero knowledge. -/

private instance (c : ChallengeNode plainRoles protocol) :
    SampleableType (challengeSpec plainRoles protocol c) :=
  match c with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (SampleableType Word)

private theorem samplePrivateUniform_run :
    simulateQ (QueryImpl.id' unifSpec + ambientImpl) (samplePrivateUniform UInt8) =
      $ᵗ UInt8 := by
  unfold samplePrivateUniform
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := QueryImpl.id' unifSpec), simulateQ_id']
  intro q
  change simulateQ _ (liftM ((unifSpec + ambient).query (.inl q))) = _
  rw [simulateQ_spec_query]
  rfl

private theorem mask_bijective (w : UInt8) :
    Function.Bijective (fun r : UInt8 => (#v[r + w] : Word)) := by
  refine ⟨fun a b h => ?_, fun m => ⟨m[0] - w, ?_⟩⟩
  · have hsum : a + w = b + w := by simpa using congrArg (fun v : Word => v[0]) h
    simpa using congrArg (· - w) hsum
  · exact Vector.ext fun i hi => by
      obtain rfl : i = 0 := by omega
      simp

private theorem maskedVerifier_run (stmt : Unit) (tr : Transcript protocol) :
    (maskedSource.verifier.verify stmt tr).run =
      pure (if (show Word from tr.2.1) == tr.2.2.1 then some () else none) := by
  change (if (show Word from tr.2.1) == tr.2.2.1 then pure () else failure :
    OptionT (OracleComp ambient) Unit).run = _
  split <;> rfl

private def viewWithEmptyLog (tr : Transcript protocol) : HonestVerifierView ambient protocol :=
  ⟨tr.path, ⟨tr, rfl⟩, []⟩

/-- The masked source verifier makes no oracle queries when deciding. -/
private theorem maskedSource_viewLaw (stmt : Unit) (w : UInt8) :
    maskedSource.honestVerifierView (.ofStateless ambientImpl) stmt w =ᵈ
      viewWithEmptyLog <$> HonestInteraction.interact (QueryImpl.id' unifSpec + ambientImpl)
        protocol (maskedSource.prover stmt w)
        (fun c => $ᵗ (challengeSpec plainRoles protocol c)) := by
  have h := HonestInteraction.honestTranscript_ofStateless ambientImpl maskedSource stmt w
  refine EvalDistEq.trans ?_ (h.map_congr viewWithEmptyLog)
  let : MeasurableSpace (HonestVerifierView ambient protocol) := ⊤
  apply EvalDistEq.of_evalDist_eq
  apply congrArg evalDist
  unfold Reduction.honestVerifierView
  have hrun :
      ((StatefulOracle.ofStateless ambientImpl).prod
        (.fresh (challengeSpec plainRoles protocol))).experiment (maskedSource.viewProgram stmt w) =
        simulateQ (QueryImpl.id' unifSpec + (ambientImpl + uniformSampleImpl))
          (maskedSource.viewProgram stmt w) :=
    (StatefulOracle.experiment_stateless_withImports (pure PUnit.unit) ambientImpl
      uniformSampleImpl _).trans (LawfulMonad.pure_bind _ _)
  rw [hrun, Reduction.viewProgram_eq_bind, simulateQ_bind]
  simp only [Functor.map_map, _root_.map_bind]
  refine bind_congr fun result => ?_
  rw [maskedVerifier_run]
  simp [viewWithEmptyLog]

/-- The masked prover's view is simulated exactly. -/
private theorem maskedSource_hvzk :
    maskedSource.hvzkWith (.ofStateless ambientImpl) input
      maskedViewSimulator (fun _ => 0) := by
  intro stmt w _
  apply le_of_eq
  rw [discreteTVDist.eq_zero_of_evalDistEq ?_, ENNReal.ofReal_zero]
  refine (EvalDistEq.map_congr some (maskedSource_viewLaw stmt w)).trans ?_
  simp only [protocol, HonestInteraction.interact, maskedSource,
    simulateQ_bind, samplePrivateUniform_run, bind_assoc, LawfulMonad.pure_bind]
  let clean : ProbComp (Option (HonestVerifierView ambient protocol)) := do
    let r ← $ᵗ UInt8
    let challenge ← $ᵗ Word
    pure (some (maskedView #v[r + w] challenge))
  let mask : UInt8 → Word := fun r => #v[r + w]
  have hshape : clean = (mask <$> ($ᵗ UInt8)) >>= (fun m => do
      let challenge ← $ᵗ Word
      pure (some (maskedView m challenge))) := by
    rw [bind_map_left]
  refine EvalDistEq.trans (my := clean) (EvalDistEq.refl _) ?_
  rw [hshape]
  exact EvalDistEq.bind_left
    (SampleableType.map_uniformSample_evalDistEq_of_bijective (f := mask) (mask_bijective w)) _

private theorem decode_bijective (node : ChallengeNode plainRoles protocol) :
    Function.Bijective (codec.decode node) :=
  match node with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => Function.bijective_id
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, node⟩⟩, _⟩ => nomatch node

/-- The identity decoder has no bias. -/
private noncomputable def bias : Codec.PathBias protocol codec where
  bound _ := 0
  allowances := [0]
  covers := fun _ => ⟨le_rfl, fun _ => trivial⟩
  decode_isBiased node := by
    rw [discreteTVDist.eq_zero_of_evalDistEq
      (SampleableType.map_uniformSample_evalDistEq_of_bijective
        (β := challengeSpec plainRoles protocol node) (decode_bijective node)).symm]
    simp

private theorem nondegenerate : NondegenerateRounds protocol codec := by
  refine ⟨?_, fun _ => Nat.one_pos⟩
  change ∀ _ : Word, ¬ False ∧ ¬ False ∧ ∀ _ : Word, ¬ False ∧ True
  simp

/-- The compiled masked prover is zero knowledge against a chooser with `Q` public permutation
queries, with error `min 1 (Q/256 + 5 (2Q + 5)/256)`. -/
private theorem zeroKnowledge_bound (Q : Nat) :
    NARG.zeroKnowledgeWith maskedCompiled (idealWorldWith (.ofStateless ambientImpl)) input
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      Q maskedSimulator
      (ENNReal.ofReal (min 1 ((Q : ℝ) / 256 + ((5 * (2 * Q + 5) : ℕ) : ℝ) / 256))) := by
  have h := Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith (δ := 2) protocol codec
    (ChallengeSampler.uniform codec) maskedSource input ambientImpl
    maskedViewSimulator 0 (by simpa using maskedSource_hvzk) bias
    (ProgrammedHonestSponge.samplesUniformPreimages_uniform codec)
    nondegenerate 3 hasBudget Q
  have hH : rateBlocks UInt8 2 + 3 = 5 := rfl
  have hb : bias.total = 0 := by simp [Codec.PathBias.total, bias]
  have hR : SpongeSize.R UInt8 = 1 := rfl
  have hC : SpongeSize.C UInt8 = 1 := rfl
  have herr : zeroKnowledgeError UInt8 2 Q (rateBlocks UInt8 2 + 3)
      0 bias.total = min 1 ((Q : ℝ) / 256 + ((5 * (2 * Q + 5) : ℕ) : ℝ) / 256) := by
    rw [zeroKnowledgeError, hH, hb, hR, hC, card_UInt8]
    norm_num
  rw [herr] at h
  exact h

-- Three chooser queries cost at most `3/256 + 55/256 = 29/128`.
example :
    NARG.zeroKnowledgeWith maskedCompiled (idealWorldWith (.ofStateless ambientImpl)) input
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := Unit) (U := UInt8) q = true)
      3 maskedSimulator (ENNReal.ofReal (29 / 128)) := by
  have h := zeroKnowledge_bound 3
  have herr : min 1 (((3 : ℕ) : ℝ) / 256 + ((5 * (2 * 3 + 5) : ℕ) : ℝ) / 256) = 29 / 128 := by
    norm_num
  rwa [herr] at h

end Interactive.Tests.DuplexSpongeFiatShamir
