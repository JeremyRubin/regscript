import RegScript.ScheduledProof
import RegScript.CSource.Reserve.Transaction

/-! Transaction verification with the same physical witnesses, decoder
and authenticated headers in both admission and execution. -/
namespace RegScript.Scheduled

open ReleasePool CSource

theorem accounts : Accounts verify := by
  intro tx index witness ticks next receipt accepted
  have result := accounted tx index witness ticks
  rw [accepted] at result
  rcases result with failed | ⟨_, balance, spent⟩
  · cases failed
  · exact ⟨balance, spent⟩

def transaction := verifyTransaction ZstdTransport.decode verify

noncomputable def sourceTransaction (env : ReleaseVerifier.Environment)
    (initial : FourHNative.Memory) :=
  Reserve.transaction (ZstdTransport.native initial) (source env initial)

/-- Equality of failure and of all receipts, including block and
transaction balances. The host supplies the ordered spent outputs,
witnesses and leaf classifications to both sides. -/
theorem sourceTransaction_eq (env : ReleaseVerifier.Environment)
    (available : env.workspace.available) (initial : FourHNative.Memory) :
    sourceTransaction env initial = transaction := by
  unfold sourceTransaction transaction
  rw [Reserve.transaction_eq, source_eq env available, ZstdTransport.native_eq, ZstdTransport.decode_eq]

theorem transaction_iff {tx inputs block result} :
    transaction tx inputs block = some result ↔
    ∃ charges, resolve ZstdTransport.spec tx inputs = some charges ∧ block ≤ Compute.blockLimit ∧
      result.blockRemaining + Compute.reservation charges = block ∧
      Ordered verify tx 0 inputs (4 * Compute.reservation charges).toUInt32
        result.receipts result.ticks := by
  rw [transaction, ZstdTransport.decode_eq]
  exact verifyTransaction_iff accounts

theorem conservation {tx inputs block result}
    (ok : transaction tx inputs block = some result) :
    ∃ charges, resolve ZstdTransport.spec tx inputs = some charges ∧ block ≤ Compute.blockLimit ∧
      result.blockRemaining + Compute.reservation charges = block ∧
      result.ticks.toNat + (debits result.receipts).sum = 4 * Compute.reservation charges ∧
      Compute.debitAll (4 * Compute.reservation charges) (debits result.receipts) =
        some result.ticks.toNat := by
  rw [transaction, ZstdTransport.decode_eq] at ok
  exact ReleasePool.conservation accounts ok

end RegScript.Scheduled
