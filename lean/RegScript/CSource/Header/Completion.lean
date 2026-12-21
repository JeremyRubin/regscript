import RegScript.ReleaseControl
import RegScript.WalkControl

namespace RegScript.CSource.HeaderCompletion
open ReleaseControl (Frame)
open Driver (Status)

/-- Project the header's return after a scan. A marker ends the scan
without exposing the helper's frame. INVALID discards the cursor. -/
def scan (result : Bool → Status) (frame : Option Frame) : Option Frame :=
  match result frame.isSome with
  | .complete => frame
  | .marker => some (.ordinary .success)
  | .invalid | .more => none

theorem scan_eq {result : Bool → Status}
    (tags : ∀ ok, result ok = if ok then .complete else .invalid) (frame : Option Frame) :
    scan result frame = frame := by
  cases frame <;> simp [scan,tags]

/-- An admitted execution resumes only after COMPLETE. The effect
service exposes its updated state only on success. -/
def execute (result : Bool → Status) (reply : Option σ) : Option σ :=
  match result reply.isSome with
  | .complete => reply
  | .invalid | .marker | .more => none

theorem execute_eq {result : Bool → Status}
    (tags : ∀ ok, result ok = if ok then .complete else .invalid) (reply : Option σ) :
    execute result reply = reply := by
  cases reply <;> simp [execute,tags]

end RegScript.CSource.HeaderCompletion
