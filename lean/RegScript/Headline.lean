import RegScript.Scheduled
import RegScript.BaseModeProof
import RegScript.Nano.Program.Receipt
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

* Start with `scheduled_source_eq` for the full scheduled verifier.
* See `rv64_model` in ../HeadlineRV64.lean for the linked Sail execution.
* Compare `nano_base_eq`, `source_nano_eq` and `nano_program_eq` for NanoBase.
* Read `verifier_round_trip` and `zstd_round_trip` for the generated C.
* See `translated_eq` for the interpreter and `pooled_receipt` for accounting.

Each proof names the theorem that establishes the result. The claims
below have separate hypotheses. In particular, the structured interpreter
and the physical verifier are different models. See ../PROOF_TRUST.md for
the host contracts and the separate checks on generated C and RV64 code.
-/

namespace RegScript.Headline

/-! ## Which implementations agree?

The scheduled verifier uses the authenticated presentation to choose how
to read the program. With workspace available, the source model and the
specification agree as functions of transaction, index, witness and ticks.

For the linked RV64 execution see ../HeadlineRV64.lean. Its Sail proof
compares the return register, balance and optional receipt with the model
under the public ABI, host service and backing storage assumptions. -/

theorem scheduled_source_eq (env : CSource.ReleaseVerifier.Environment)
    (available : env.workspace.available) (initial : FourHNative.Memory) :
    Scheduled.source env initial = Scheduled.verify := by
  exact Scheduled.source_eq env available initial

/-! ## Does NanoBase agree with Base?

For any shared resident decoder the two verifiers agree on every input.
The next comparison adds the source verifier's workspace assumption. -/

theorem nano_base_eq (decode : ReleaseHost.Decoder) :
    NanoBase.verifyWith decode = BaseMode.verifyUsing decode Hash.sha256 := by
  exact NanoBase.verifyWith_eq decode

open CSource in
theorem source_nano_eq (decode : ReleaseHost.Decoder) (env : ReleaseVerifier.Environment)
    (available : env.workspace.available) (tx : Host.Tx) (idx : UInt32)
    (witness : List Bytes) (ticks : UInt32) :
    ReleaseHost.presented decode
      (fun h w n => Public.published (ReleaseVerifier.body env h) true w n ticks)
      tx idx witness = NanoBase.verifyWith decode tx idx witness ticks := by
  exact BaseMode.verifyNano_eq decode env available tx idx witness ticks

/-! The closed bit program has a separate result for the historical 4HALF
entry. Observe its output on the transaction and witness bits and compare
the entire receipt with Base, with or without an annex. -/

open NanoBase NanoBase.RawSpend NanoBase.PresentedScan in
theorem nano_program_eq (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes)
    (annex : Option Bytes) (ticks : UInt32) :
    let t := TransactionFields.shape tx
    let s := PresentedFrame.forWidth 34 stream item control annex
    FinalReceipt.observe (run (program t s) ((FinalReceipt.input _).put (fun _ => false)
      (input tx idx stream item control annex ticks (WalkTransaction.width + WalkCurve.width)))) =
      BaseMode.verify tx idx ([stream, item, control] ++ annex.toList) ticks := by
  exact RawSpend.program_eq tx idx stream item control annex ticks

/-! ## What survives the C round trip?

The imported verifier bodies agree with the generated trees under one
ABI. Reading those trees and the checked helpers recovers the ordered
program list. These statements concern syntax. Execution agreement is
a separate theorem above. -/

open CSource.Clang CSource.Clang.Release RestrictedC.Verifier in
theorem verifier_recovered :
    imports.map Imported.program = generators.map (Canonical.program layout.val) ∧
    imports.map Imported.source = generators.map (fun p => p.tree false layout.val) := by
  exact Release.recovered

open CSource.Clang CSource.Clang.Release RestrictedC.Verifier in
theorem verifier_round_trip :
    (generators.map (fun p => p.tree false layout.val) ++ Helpers.checked).mapM read =
      some (generators.map (Canonical.program layout.val) ++ Helpers.imports.map Imported.program) := by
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
theorem resolve_committed {decode : Decoder} {commitment : Bytes → Bool}
    {item program : Bytes} {physical : Nat}
    (ok : resolveWith decode commitment item physical = some program) :
    commitment program = true := by
  exact ReleaseHost.resolve_committed ok

/-! ## When does a transaction fit? (Admission.lean)

Given resolved inputs, reservation succeeds exactly when the starting
balance is within the block limit and covers their total reservation.
It deducts that total and grants four execution ticks per reserved unit. -/

open Compute in
theorem reserve_eq (remaining : Nat) (inputs : List Input) :
    Admission.reserve remaining inputs =
      if remaining ≤ blockLimit ∧ reservation inputs ≤ remaining then
        some (remaining - reservation inputs, 4 * reservation inputs)
      else none := by
  exact Admission.reserve_eq remaining inputs

/-! ## Can routines call back into themselves? (ReleaseCalls.lean)

Inside a routine, each parsed direct call and every record in a parsed
batch points strictly earlier in the program when its target is resolved.
Following those calls cannot form a cycle. -/

open ReleaseControl in
theorem call_descends {d : Directory} {start loops : Nat} {tail rest : Bytes}
    {h : UInt8} {dir : Direct}
    (ok : frame d (some start) loops h tail = some (.special (.call dir) rest))
    (target : Nat) (found : d.starts.2[dir.target.id]? = some target) :
    target < start := by
  exact ReleaseCalls.call_descends ok target found

open ReleaseControl in
theorem batch_descends {d : Directory} {start : Nat} {tail rest : Bytes}
    {batch : ReleaseBatch.Batch}
    (ok : ReleaseBatch.read (arities d) d.cursorBanks (callMarker d (some start)) tail =
      some (.parsed batch rest))
    (call : ReleaseBatch.Call) (member : call ∈ batch.records)
    (target : Nat) (found : d.starts.2[call.id]? = some target) :
    target < start := by
  exact ReleaseCalls.batch_descends ok call member target found

/-! ## Does streaming change the result? (ReleaseBatch.lean)

After a successful parse, replaying the wire bytes with the same effects
agrees with executing the decoded batch, including failure. On success,
replay also returns exactly the suffix left by the parser. -/

open ReleaseBatch in
theorem replay_eq {σ : Type} (effects : Effects σ) (state : σ)
    {arities banks wire rest : Bytes} {marker : Nat → Bool} {batch : Batch}
    (ok : read arities banks marker wire = some (.parsed batch rest)) :
    replay effects arities banks wire state = (execute effects batch state).map (·, rest) := by
  exact ReleaseBatch.replay_eq effects state ok

/-! ## Does the translated body agree with the interpreter? (CSourceReleaseBody.lean)

For every host, program, stream and budget, both return the same optional
state. This includes malformed programs. The translation uses source-derived
preflight and ordinary instructions with a structured execution walk. -/

open ReleaseInterpreter in
theorem translated_eq (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) :
    translated host program stream remaining = run host program stream remaining := by
  exact ReleaseInterpreter.translated_eq host program stream remaining

/-! ## Where do the ticks go?

ReleaseRemaining.lean bounds the final interpreter balance by the starting
budget less directory cost, even with nested calls. -/

theorem remaining_after_directory (host : ReleaseMachine.Host) (program stream : Bytes)
    (available cost : Nat) (d : ReleaseControl.Directory)
    (parsed : ReleaseDirectory.parse program = some (d, cost)) (s : ReleaseMachine.State)
    (ran : ReleaseInterpreter.run host program stream available = some s) :
    s.remaining ≤ available - cost := by
  exact ReleaseMachine.remaining_after_directory host program stream available cost d parsed s ran

/-! CSourceReleaseAccounting.lean gives an exact accounting identity for
a successful physical pooled verification with a supplied balance.
Remaining ticks plus spent ticks equal the original balance in natural
numbers, so the equality cannot hide 32-bit wraparound. -/

open CSource.ReleaseVerifier in
theorem pooled_receipt (env : Environment) (host : ReleaseMachine.Host)
    (auth : CSource.ReleasePublic.Auth) (finish : Bool) (items : List Bytes)
    (transmitted : Nat) (ticks : UInt32) (r : PooledEntry.Receipt)
    (accepted : pooled env host auth finish items transmitted (some ticks) =
      ⟨true, r.remaining, r⟩) :
    r.remaining.toNat + r.spent.toNat = ticks.toNat := by
  exact CSource.ReleaseVerifier.pooled_receipt env host auth finish items transmitted ticks r accepted

end RegScript.Headline
