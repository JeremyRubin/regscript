import RegScript.CSource.Public.Active
import RegScript.BaseModeProof
import RegScript.Nano.Program.Receipt
import RegScript.Nano.Raw.Packed
import RegScript.Verifier.Parsing
import RegScript.Zstd.Parser
import RegScript.ReleaseHost
import RegScript.Admission
import RegScript.ReleaseCalls
import RegScript.ReleaseRemaining
import RegScript.CSourceReleaseBody
import RegScript.CSourceReleaseAccounting

/-!
# What does the release verifier guarantee?

See ReleaseSpend.lean for public execution and ActiveBase.lean for
`base_active`, the proof for every public receipt field. The linked
return proofs use the active verifier image.

* Start with `scheduled_source_eq` for the scheduled verifier.
* See `rv64_model` in ../HeadlineRV64.lean for the linked Sail execution.
* Compare `nano_base_eq`, `source_nano_eq` and `active_circuit_eq` for NanoBase.
* Read `verifier_round_trip` and `zstd_round_trip` for the generated C.
* See `translated_eq` for the interpreter and `pooled_receipt` for accounting.

Each proof names the theorem that establishes the result. The claims
below have separate hypotheses. In particular, the structured interpreter
and the physical verifier are different models. See ../PROOF_TRUST.md for
the host contracts and the separate checks on generated C and RV64 code.

Read `∀` as “for every”, `∃` as “there exists” and `∧` as “and”.
Between propositions, `P → Q` means “if P, then Q”. In a type like
`Bytes → Bool`, the arrow describes a function from bytes to a Boolean.
-/

namespace RegScript.Headline

/-! ## Which implementations agree?

The scheduled verifier uses the authenticated presentation to choose how
to read the program. With workspace available, the source model and the
specification agree as functions of transaction, index, witness, paths and ticks.

For the linked RV64 execution see ../HeadlineRV64.lean. Its Sail proof
compares the return register, balance and optional receipt with the model
under the public ABI, host service and backing storage assumptions. -/

theorem scheduled_source_eq :
    ∀ (env : CSource.ReleaseVerifier.Environment) (initial : FourHNative.Memory),
    env.workspace.available →
    CSource.Public.activeScheduled env initial = Scheduled.active := by
  intro env initial
  intro available
  exact CSource.Public.active_scheduled env available initial

/-! ## Does NanoBase agree with Base?

For any shared resident decoder the two verifiers agree on every input.
The next comparison adds the source verifier's workspace assumption. -/

theorem nano_base_eq :
    ∀ (decode : ReleaseHost.Decoder),
    NanoBase.active decode = BaseMode.active decode := by
  exact NanoBase.active_eq

open CSource in
theorem source_nano_eq :
    ∀ (decode : ReleaseHost.Decoder) (env : ReleaseVerifier.Environment) (tx : Host.Tx)
      (idx : UInt32) (witness : List Bytes) (paths : ReleaseHost.Paths tx) (ticks : UInt32),
    env.workspace.available →
    (ReleaseHost.withInput tx idx witness paths fun ctx =>
      ReleaseHost.presented decode
        (fun h w n => Public.published (Public.activeBody env ctx none h) true w n ticks)
        tx idx witness) = NanoBase.active decode tx idx witness paths ticks := by
  intro decode env tx idx witness paths ticks available
  simp only [NanoBase.active_eq, Public.active_published env available]
  rfl

/-! For any shared decoder, the scalar circuit specializes the public
inputs and takes the witness stream on its variable pins. Packed execution
produces the same receipt. Both comparisons include rejected inputs. -/

open NanoBase.RawSpend in
theorem active_circuit_eq (decode : ReleaseHost.Decoder) :
    Active.verify decode = BaseMode.active decode ∧
    Active.Packed.verify decode = BaseMode.active decode := by
  exact ⟨Active.verify_eq decode, (Active.Packed.verify_eq decode).trans (Active.verify_eq decode)⟩

/-! The closed bit program has a separate result for the historical 4HALF
entry. Observe its output on the transaction and witness bits and compare
the entire receipt with Base, with or without an annex. -/

open NanoBase NanoBase.RawSpend NanoBase.PresentedScan in
theorem nano_program_eq :
    ∀ (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes)
      (ticks : UInt32),
    let t := TransactionFields.shape tx
    let s := PresentedFrame.forWidth 34 stream item control annex
    FinalReceipt.observe (run (program t s) ((FinalReceipt.input _).put (fun _ => false)
      (input tx idx stream item control annex ticks (WalkTransaction.width + WalkCurve.width)))) =
      BaseMode.verify tx idx ([stream, item, control] ++ annex.toList) ticks := by
  exact RawSpend.program_eq

/-! ## Does Clang see the verifier we generated?

Compare the verifier functions in order, using the same C type layout
for both checks. First compare the programs reconstructed from Clang
with the generator's normalized programs. Then compare the typed syntax
trees directly, before normalization. -/

open CSource.Clang CSource.Clang.Release RestrictedC.Verifier in
theorem verifier_recovered :
    let abi := layout.val
    let importedPrograms := imports.map Imported.program
    let generatedPrograms := generators.map (Canonical.program abi)
    let clangTrees := imports.map Imported.source
    let generatedTrees := generators.map (fun program => program.tree false abi)
    importedPrograms = generatedPrograms ∧
    clangTrees = generatedTrees := by
  exact Release.recovered

/-! ## Can the parser recover the shared programs and helpers?

`mapM read` parses each tree in order. One failed parse would give
`none`. The equality to `some` says every parse succeeds and the entire
list matches, including the helpers at the end. Verifier/Reduction.lean
checks the nine REDUCE bodies separately. These checks concern syntax.
See `scheduled_source_eq` above for execution behavior. -/

open CSource.Clang CSource.Clang.Release RestrictedC.Verifier in
theorem verifier_round_trip :
    let abi := layout.val
    let generatedTrees := generators.map (fun program => program.tree false abi)
    let generatedPrograms := generators.map (Canonical.program abi)
    let helperPrograms := Helpers.imports.map Imported.program
    let treesToParse := generatedTrees ++ Helpers.checked
    let expectedPrograms := generatedPrograms ++ helperPrograms
    treesToParse.mapM read = some expectedPrograms := by
  exact Release.round_trip

/-! For compact Zstd, the imported declaration trees match the expected
trees and parsing those trees gives back the imported records. -/

open Zstd.Recovery CSource.Clang RestrictedC in
theorem zstd_round_trip :
    imports.map Imported.tree = expected layout.val ∧
    (expected layout.val).mapM readDeclaration = some (imports.map record) := by
  exact ⟨Zstd.Recovery.recovered, Zstd.Recovery.round_trip⟩

/-! ## Which program can the host return? (ReleaseHost.lean)

Whether the bytes were supplied directly or decoded, the returned program
passes the caller's commitment check. The caller supplies that check. -/

open ReleaseHost in
theorem resolve_committed :
    ∀ (decode : Decoder) (commitment : Bytes → Bool) (item program : Bytes) (physical : Nat),
    resolveWith decode commitment item physical = some program →
    commitment program = true := by
  intro decode commitment item program physical
  intro ok
  exact ReleaseHost.resolve_committed ok

/-! ## What does the reservation loop return? (Admission.lean)

The loop sums contributions from a list of resolved inputs. The verifier
runs it on one selected input at a time. For transaction admission,
`Scheduled.transaction_iff` in ScheduledPool.lean accounts for effective
weight and `Scheduled.conservation` checks each input's own allowance. -/

open Compute in
theorem reserve_eq :
    ∀ (remaining : Nat) (inputs : List Input),
    Admission.reserve remaining inputs =
      if remaining ≤ blockLimit ∧ reservation inputs ≤ remaining then
        some (remaining - reservation inputs, 4 * reservation inputs)
      else none := by
  exact Admission.reserve_eq

/-! ## Can routines call back into themselves? (ReleaseCalls.lean)

Inside a routine, each parsed direct call and every record in a parsed
batch points strictly earlier in the program when its target is resolved.
Following those calls cannot form a cycle. -/

open ReleaseControl in
theorem call_descends :
    ∀ (d : Directory) (start loops : Nat) (tail rest : Bytes) (h : UInt8) (dir : Direct)
      (target : Nat),
    frame d (some start) loops h tail = some (.special (.call dir) rest) →
    d.starts.2[dir.target.id]? = some target →
    target < start := by
  intro d start loops tail rest h dir target
  intro ok found
  exact ReleaseCalls.call_descends ok target found

open ReleaseControl in
theorem batch_descends :
    ∀ (d : Directory) (start : Nat) (tail rest : Bytes) (batch : ReleaseBatch.Batch)
      (call : ReleaseBatch.Call) (target : Nat),
    ReleaseBatch.read (arities d) d.cursorBanks (callMarker d (some start)) tail =
      some (.parsed batch rest) →
    call ∈ batch.records →
    d.starts.2[call.id]? = some target →
    target < start := by
  intro d start tail rest batch call target
  intro ok member found
  exact ReleaseCalls.batch_descends ok call member target found

/-! ## Does streaming change the result? (ReleaseBatch.lean)

After a successful parse, replaying the wire bytes with the same effects
agrees with executing the decoded batch, including failure. On success,
replay also returns exactly the suffix left by the parser. -/

open ReleaseBatch in
theorem replay_eq :
    ∀ (σ : Type) (effects : Effects σ) (state : σ) (arities banks wire rest : Bytes)
      (marker : Nat → Bool) (batch : Batch),
    read arities banks marker wire = some (.parsed batch rest) →
    replay effects arities banks wire state = (execute effects batch state).map (·, rest) := by
  intro σ effects state arities banks wire rest marker batch
  intro ok
  exact ReleaseBatch.replay_eq effects state ok

/-! ## Does the translated body agree with the interpreter? (CSourceReleaseBody.lean)

For every host, program, stream and budget, both return the same optional
state. This includes malformed programs. The translation uses source-derived
preflight and ordinary instructions with a structured execution walk. -/

open ReleaseInterpreter in
theorem translated_eq :
    ∀ (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat),
    translated host program stream remaining = run host program stream remaining := by
  exact ReleaseInterpreter.translated_eq

/-! ## Where do the ticks go?

ReleaseRemaining.lean bounds the final interpreter balance by the starting
budget less directory cost, even with nested calls. -/

theorem remaining_after_directory :
    ∀ (host : ReleaseMachine.Host) (program stream : Bytes) (available cost : Nat)
      (d : ReleaseControl.Directory) (s : ReleaseMachine.State),
    ReleaseDirectory.parse program = some (d, cost) →
    ReleaseInterpreter.run host program stream available = some s →
    s.remaining ≤ available - cost := by
  intro host program stream available cost d s
  intro parsed ran
  exact ReleaseMachine.remaining_after_directory host program stream available cost d parsed s ran

/-! CSourceReleaseAccounting.lean gives an exact accounting identity for
a successful physical pooled verification with a supplied balance.
Remaining ticks plus spent ticks equal the original balance in natural
numbers, so the equality cannot hide 32-bit wraparound. -/

open CSource.ReleaseVerifier in
theorem pooled_receipt :
    ∀ (env : Environment) (host : ReleaseMachine.Host) (auth : CSource.ReleasePublic.Auth)
      (finish : Bool) (items : List Bytes) (transmitted : Nat) (ticks : UInt32)
      (r : PooledEntry.Receipt),
    pooled env host auth finish items transmitted (some ticks) =
      ⟨true, r.remaining, r⟩ →
    r.remaining.toNat + r.spent.toNat = ticks.toNat := by
  intro env host auth finish items transmitted ticks r
  intro accepted
  exact CSource.ReleaseVerifier.pooled_receipt env host auth finish items transmitted ticks r accepted

end RegScript.Headline
