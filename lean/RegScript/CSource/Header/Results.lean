import RegScript.CSource.Header.Ordinary
import RegScript.CSourceScanBase
import RegScript.CSourcePolicyRead

namespace RegScript.CSource.HeaderOrdinary
open Wire

/-- Project the early return from the header. The reader supplies
operand bytes only on completion. A marker terminates the scan. -/
private def observe (handler : Handler) (status : Driver.Status) (frame : Option Frame) : Option Frame :=
  match handler.scanResult status with
  | .complete => frame
  | .marker => some .success
  | .invalid | .more => none

def scanBase (h : UInt8) (mem : Bytes) (r : Reader) : Option Frame :=
  let f := BaseScan.scanBaseFrame h mem r
  observe base (BaseScan.program.result f.isSome) f

theorem scanBase_eq (h : UInt8) (mem : Bytes) (r : Reader) :
    scanBase h mem r = BaseScan.scanBaseFrame h mem r := by
  unfold scanBase
  cases BaseScan.scanBaseFrame h mem r <;> simp [observe,BaseScan.result_eq,base_result]

def scanPolicy (k : UInt8) (mem : Bytes) (r : Reader) : Option Frame :=
  match PolicyRead.scan k mem r with
  | none => observe policy .invalid none
  | some (.marker _) => observe policy .marker none
  | some (.complete next) =>
    observe policy .complete (some (PolicyRead.observed k mem r (.complete next)))

theorem scanPolicy_eq (k : UInt8) (mem : Bytes) (r : Reader) :
    scanPolicy k mem r = (PolicyRead.scan k mem r).map (PolicyRead.observed k mem r) := by
  unfold scanPolicy
  cases PolicyRead.scan k mem r with
  | none => simp [observe,policy_result]
  | some result => cases result <;> simp [observe,policy_result,PolicyRead.observed]

end RegScript.CSource.HeaderOrdinary
