import RegScript.ReleaseHost
import RegScript.Admission
import RegScript.ReleaseCalls
import RegScript.ReleaseRemaining
import RegScript.CSourceReleaseBody
import RegScript.CSourceReleaseAccounting

/-!
# What does the release verifier guarantee?

Follow each exported name to its exact statement and proof. The results
below have separate hypotheses. In particular, the structured interpreter
and the physical verifier are different models. See ../PROOF_TRUST.md for
the host contracts and the separate checks on generated C and RV64 code.
-/

namespace RegScript.Headline

/-! ## Which program can the host return? (ReleaseHost.lean)

Whether the bytes were supplied directly or decoded, the returned program
passes the caller's commitment check. The caller supplies that check. -/
export ReleaseHost (resolve_committed)

/-! ## When does a transaction fit? (Admission.lean)

Given resolved inputs, reservation succeeds exactly when the starting
balance is within the block limit and covers their total reservation.
It deducts that total and grants four execution ticks per reserved unit. -/
export Admission (reserve_eq)

/-! ## Can routines call back into themselves? (ReleaseCalls.lean)

Inside a routine, each parsed direct call and every record in a parsed
batch points strictly earlier in the program when its target is resolved.
Following those calls cannot form a cycle. -/
export ReleaseCalls (call_descends batch_descends)

/-! ## Does streaming change the result? (ReleaseBatch.lean)

After a successful parse, replaying the wire bytes with the same effects
agrees with executing the decoded batch, including failure. On success,
replay also returns exactly the suffix left by the parser. -/
export ReleaseBatch (replay_eq)

/-! ## Does the translated body agree with the interpreter? (CSourceReleaseBody.lean)

For every host, program, stream and budget, both return the same optional
state. This includes malformed programs. The translation uses source-derived
preflight and ordinary instructions with a structured execution walk. -/
export ReleaseInterpreter (translated_eq)

/-! ## Where do the ticks go?

ReleaseRemaining.lean bounds the final interpreter balance by the starting
budget less directory cost, even with nested calls. -/
export ReleaseMachine (remaining_after_directory)

/-! CSourceReleaseAccounting.lean gives an exact accounting identity for
a successful physical pooled verification with a supplied balance.
Remaining ticks plus spent ticks equal the original balance in natural
numbers, so the equality cannot hide 32-bit wraparound. -/
export CSource.ReleaseVerifier (pooled_receipt)

end RegScript.Headline
