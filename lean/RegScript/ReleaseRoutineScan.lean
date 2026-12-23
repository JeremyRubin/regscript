import RegScript.ReleaseScan

namespace RegScript.ReleaseControl

/-- Routine preflight reads the call signatures and stored offsets, plus
the cursor bindings. It never needs the target bodies, main or bank contents. -/
structure SameScan (d d' : Directory) : Prop where
  count : d.routines.length = d'.routines.length
  cursors : d.cursorBanks = d'.cursorBanks
  arguments : d.arities = d'.arities
  results : d.returns = d'.returns
  starts : d.starts.2 = d'.starts.2

theorem frame_definition (d d' : Directory) (same : SameScan d d') (start depth : Nat)
    (h : UInt8) (bs : Bytes) :
    frame d (some start) depth h bs = frame d' (some start) depth h bs := by
  have markers : callMarker d (some start) = callMarker d' (some start) := by
    funext id; simp only [callMarker,same.starts]
  simp only [frame, directFrame, batchFrame, arities, markers, same.count, same.cursors,
    same.arguments, same.results]

theorem scanRange_definition (d d' : Directory) (same : SameScan d d') (start fuel : Nat)
    (depth : Depth) (off : Nat) (wire : Bytes) (rev : List Instr) :
    scanRange d (some start) fuel off depth wire rev =
      scanRange d' (some start) fuel off depth wire rev := by
  induction fuel generalizing depth off wire rev with
  | zero => cases wire <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons h bs => simp only [scanRange, frame_definition d d' same, ih]

theorem routine_independent (d d' : Directory) (same : SameScan d d') :
    routine d = routine d' := by
  funext body
  simp only [routine, routineUsing, scan, scanRange_definition d d' same]

end RegScript.ReleaseControl
