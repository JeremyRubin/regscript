import RegScript.NanoVerifier
import RegScript.BaseMode
import RegScript.CSourceReleaseVerifier
import RegScript.ZstdHost

namespace RegScript.BaseMode
open CSource

/-- Both resident entries use the same decoder and physical length.
This comparison makes no claim about the decoder implementation. -/
theorem verifyWith_eq (decode : ReleaseHost.Decoder) (env : ReleaseVerifier.Environment)
    (available : env.workspace.available) (tx : Host.Tx) (idx : UInt32)
    (witness : List Bytes) (ticks : UInt32) :
    ReleaseHost.presented decode
      (fun h w n => ReleaseVerifier.pooled env h (fun _ _ _ => true) true w n (some ticks))
      tx idx witness =
    verifyUsing decode Hash.sha256 tx idx witness ticks := by
  unfold verifyUsing verifyComparing ReleaseHost.presented
  simp only [ReleaseVerifier.pooled_eq env available]

/-- The resident C verifier model with the bulk-copy decoder and the
executable Lean entry agree even when decoding or authentication fails.
Both decoder models refine the wire reader. -/
theorem verifyZstd_eq (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) :
    ReleaseHost.presented (fun item physical => do
        let result ← Zstd.decodeWith Zstd.nativeModel item physical
        guard (result.output.size ≤ 131072)
        return result.output.toList)
      (fun h w n => ReleaseVerifier.pooled env h (fun _ _ _ => true) true w n (some ticks))
      tx idx witness =
    verifyUsing ZstdHost.decode Hash.sha256 tx idx witness ticks := by
  rw [verifyWith_eq _ env available, Zstd.nativeModel_eq,
    funext (fun item => funext (ZstdHost.decode_eq item))]

/-- Historical specialization with independent 4HALF decoders. -/
theorem verify_eq (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (memory : FourHNative.Memory) (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
    (ticks : UInt32) :
    ReleaseHost.presented (ReleaseHost.nativeDecoder memory)
      (fun h w n => ReleaseVerifier.pooled env h (fun _ _ _ => true) true w n (some ticks))
      tx idx witness = verify tx idx witness ticks :=
  ReleaseVerifier.presented_eq env available memory tx idx witness (some ticks) true

/-- The executable Nano entry returns the same observation as the
source-linked public C entry under the same workspace assumptions. -/
theorem verifyNano_eq (decode : ReleaseHost.Decoder) (env : ReleaseVerifier.Environment)
    (available : env.workspace.available) (tx : Host.Tx) (idx : UInt32)
    (witness : List Bytes) (ticks : UInt32) :
    ReleaseHost.presented decode
      (fun h w n => ReleaseVerifier.pooled env h (fun _ _ _ => true) true w n (some ticks))
      tx idx witness = NanoBase.verifyWith decode tx idx witness ticks := by
  rw [NanoBase.verifyWith_eq]
  exact verifyWith_eq decode env available tx idx witness ticks

end RegScript.BaseMode
