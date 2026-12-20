import RegScript.CSource.Header.Ordinary
import RegScript.CSourceScanBase
import RegScript.CSource.Header.PolicyAgreement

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

def scanPolicy (k : UInt8) (mem : Bytes) (r : Reader) : Option Frame := do
  let result ← PolicyScan.execute (2^64-1) k mem r
  match result with
  | none => observe policy .invalid none
  | some (.marker _) => observe policy .marker none
  | some (.complete next) =>
    observe policy .complete (some (PolicyRead.observed k mem r (.complete next)))

theorem scanPolicy_eq {mem : Bytes} {r : Reader} {sizeMax : Nat}
    (live : r.Live mem sizeMax) (narrow : sizeMax < 2^32) (k : UInt8) :
    scanPolicy k mem r = (PolicyRead.scan k mem r).map (PolicyRead.observed k mem r) := by
  rw [scanPolicy,PolicyScan.execute_eq live _ (by omega)]
  cases PolicyRead.scan k mem r with
  | none => simp [observe,policy_result]
  | some result => cases result <;> simp [observe,policy_result,PolicyRead.observed]

end RegScript.CSource.HeaderOrdinary
