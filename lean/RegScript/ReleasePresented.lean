import RegScript.FourHNativeHost
import RegScript.ReleaseSpend
import RegScript.CSourceVerifierEntry

namespace RegScript.ReleaseHost
open CSource.ReleasePublic

abbrev VerifyPresented := ReleaseMachine.Host → List Bytes → Nat → PooledEntry.Observation

/-- Authenticate the original witness, then hand the decoded program and
the transmitted item length to the pooled verifier. Its SIGHASH service
commits to the authenticated leaf, transaction, input index and annex. -/
def presentedUsing (sha : Bytes → Bytes) (decoder : Decoder) (verify : VerifyPresented) (tx : Host.Tx) (idx : UInt32)
    (witness : List Bytes) (sameScript : Bytes → Bytes → Bool := (· == ·)) : PooledEntry.Observation :=
  (do
    let input ← tx.inputs[idx.toNat]?
    let e ← authenticateUsing sha decoder input.spent witness sameScript
    let stream :: item :: tail := witness | none
    let ctx := contextUsing sha tx idx input e
    let host : ReleaseMachine.Host := {
      context := ctx, schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg)
      mainSize := 0, siteAt := fun _ _ => none }
    return verify host (stream :: e.program :: tail) item.length).getD zero

abbrev presented := presentedUsing Hash.sha256

/-- Source-equivalent verifiers may be substituted under either raw or
4h authentication without changing any published counter. -/
theorem presented_eq (memory : FourHNative.Memory) (native spec : VerifyPresented)
    (agree : ∀ h w n,native h w n = spec h w n) (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) :
    presented (nativeDecoder memory) native tx idx witness =
      presented FourHWire.decode spec tx idx witness := by
  rw [nativeDecoder_eq,show native = spec from funext fun h => funext fun w => funext (agree h w)]

end RegScript.ReleaseHost
