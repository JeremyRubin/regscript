import RegScript.ReleasePresented

/-! Executable Base verification of one declared-bank input in its transaction.
The caller supplies the admitted pool balance. Authentication precedes
execution for both raw and 4HALF programs. -/
namespace RegScript.BaseMode

def verify (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) :
    PooledEntry.Observation :=
  ReleaseHost.presented FourHWire.decode
    (fun host items size => CSource.ReleasePublic.pooled ReleaseInterpreter.run
      host (fun _ _ _ => true) true items size (some ticks)) tx idx witness

end RegScript.BaseMode
