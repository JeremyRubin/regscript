import RegScript.NanoHash
import RegScript.ReleasePresented

/-! Executable Base verification of one declared-bank input in its transaction.
The caller supplies the admitted pool balance. Authentication precedes
execution for both raw and 4HALF programs. -/
namespace RegScript.BaseMode

def verifyUsing (sha : Bytes → Bytes) (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) :
    PooledEntry.Observation :=
  ReleaseHost.presentedUsing sha FourHWire.decode
    (fun host items size => CSource.ReleasePublic.pooled ReleaseInterpreter.run
      host (fun _ _ _ => true) true items size (some ticks)) tx idx witness

abbrev verify := verifyUsing Hash.sha256

def verifyNanoHash := verifyUsing NanoBase.sha256

theorem verifyNanoHash_eq : verifyNanoHash = verify := by
  rw [verifyNanoHash, NanoBase.sha256_eq]

end RegScript.BaseMode
