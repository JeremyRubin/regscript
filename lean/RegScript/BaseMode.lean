import RegScript.Nano.Encoding.Bytes
import RegScript.Nano.Control.Frame
import RegScript.Nano.Hashing.Hash
import RegScript.ReleasePresented

/-! Executable Base verification of one declared-bank input in its transaction.
The caller supplies the admitted pool balance. Authentication precedes
execution. The closed Nano proofs specialize this entry to 4HALF. -/
namespace RegScript.BaseMode

def verifyComparing (decode : ReleaseHost.Decoder) (sameScript : Bytes → Bytes → Bool) (reader : ReleaseControl.FrameReader)
    (sha : Bytes → Bytes) (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) :
    PooledEntry.Observation :=
  ReleaseHost.presentedUsing sha decode
    (fun host items size => CSource.ReleasePublic.pooled (ReleaseInterpreter.runUsing reader)
      host (fun _ _ _ => true) true items size (some ticks)) tx idx witness sameScript

abbrev verifyUsing (decode : ReleaseHost.Decoder) :=
  verifyComparing decode (· == ·) ReleaseControl.frame

def verifyNanoFrame (decode : ReleaseHost.Decoder) :=
  verifyComparing decode NanoBase.bytesEq NanoBase.Scanner.frame NanoBase.sha256

def verifyNanoHash (decode : ReleaseHost.Decoder) := verifyUsing decode NanoBase.sha256

theorem verifyNanoFrame_eq (decode : ReleaseHost.Decoder) :
    verifyNanoFrame decode = verifyUsing decode Hash.sha256 := by
  rw [verifyNanoFrame, NanoBase.bytesEq_eq, NanoBase.Scanner.frame_eq, NanoBase.sha256_eq]

theorem verifyNanoHash_eq (decode : ReleaseHost.Decoder) :
    verifyNanoHash decode = verifyUsing decode Hash.sha256 := by
  rw [verifyNanoHash, NanoBase.sha256_eq]

/-- Specialization for the historical closed bit circuit. -/
abbrev verify := verifyUsing FourHWire.decode Hash.sha256

end RegScript.BaseMode
