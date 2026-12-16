import RegScript.NanoVerifier
import RegScript.BaseMode
import RegScript.CSourceReleaseVerifier

namespace RegScript.BaseMode
open CSource

/-- Public result of the CLI's verification function under the resident
C entry assumptions and successful host finalization. -/
theorem verify_eq (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (memory : FourHNative.Memory) (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
    (ticks : UInt32) :
    ReleaseHost.presented (ReleaseHost.nativeDecoder memory)
      (fun h w n => ReleaseVerifier.pooled env h (fun _ _ _ => true) true w n (some ticks))
      tx idx witness = verify tx idx witness ticks :=
  ReleaseVerifier.presented_eq env available memory tx idx witness (some ticks) true

/-- The executable Nano entry returns the same observation as the
source-linked public C entry under the same workspace assumptions. -/
theorem verifyNano_eq (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (memory : FourHNative.Memory) (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
    (ticks : UInt32) :
    ReleaseHost.presented (ReleaseHost.nativeDecoder memory)
      (fun h w n => ReleaseVerifier.pooled env h (fun _ _ _ => true) true w n (some ticks))
      tx idx witness = NanoBase.verify tx idx witness ticks := by
  rw [NanoBase.verify_eq]
  exact verify_eq env available memory tx idx witness ticks

end RegScript.BaseMode
