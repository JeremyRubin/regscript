import RegScript.ExecutionVerifier
import RegScript.ReleaseTransport
import RegScript.CSource.Public.Observation

/-! Authenticate the transmitted item before selecting the execution
reader. A raw item of any size has no schedule. A compact item can
use only the choices carried by that authenticated presentation. -/
namespace RegScript.Scheduled

open CSource PooledEntry

abbrev Entry := Option ByteArray → ReleaseMachine.Host → List Bytes → Nat → UInt32 → Observation

/-- Use decoded bytes for the leaf and entry charge, original item
length for physical admission, and the same annex for SIGHASH. -/
def present (decoder : ZstdTransport.Decoder) (entry : Entry)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) : Observation :=
  (do
    let input ← tx.inputs[idx.toNat]?
    let resolved ← ReleaseTransport.authenticate decoder input.spent witness
    let stream :: item :: tail := witness | none
    let e := resolved.envelope
    let ctx := ReleaseHost.context tx idx input e
    let host : ReleaseMachine.Host := {
      context := ctx, schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg)
      mainSize := 0, siteAt := fun _ _ => none }
    return entry resolved.schedule host (stream :: e.program :: tail) item.length ticks
  ).getD ReleasePublic.zero

def verify := present ZstdTransport.decode ExecutionReads.pooled

/-- Physical receipts with a separate, byte-at-a-time schedule check.
The C decoder entries use arbitrary initial contents of the slot buffer. -/
noncomputable def source (env : ReleaseVerifier.Environment) (initial : FourHNative.Memory) :=
  present (ZstdTransport.native initial) fun schedule host items transmitted ticks =>
    Public.published (ExecutionReads.guarded (ReleaseVerifier.body env host) host schedule)
      true items transmitted ticks

theorem source_eq (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (initial : FourHNative.Memory) :
    source env initial = verify := by
  unfold source verify
  rw [ZstdTransport.native_eq, ZstdTransport.decode_eq]
  exact congrArg (present ZstdTransport.spec) (funext fun schedule => funext fun host =>
    funext fun items => funext fun transmitted =>
      funext fun ticks => (Public.published_eq _ true items transmitted ticks).trans
        (ExecutionReads.pooled_eq env available schedule host items transmitted ticks))

end RegScript.Scheduled
