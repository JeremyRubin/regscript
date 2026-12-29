import RegScript.ReleaseHost
import RegScript.Admission
import RegScript.ReleaseCalls
import RegScript.ReleaseRemaining
import RegScript.CSourceReleaseBody
import RegScript.CSourceReleaseAccounting

/-!
# What does the release verifier guarantee?

Each proof names the theorem that establishes the result. The claims
below have separate hypotheses. In particular, the structured interpreter
and the physical verifier are different models. See ../PROOF_TRUST.md for
the host contracts and the separate checks on generated C and RV64 code.
-/

namespace RegScript.Headline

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
