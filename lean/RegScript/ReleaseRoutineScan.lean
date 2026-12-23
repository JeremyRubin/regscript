import RegScript.ReleaseScan

namespace RegScript.ReleaseControl

/-- Callee bodies cannot dispatch either CALL or BATCH. The remaining frame
grammar has no dependency on the outer directory, so definitions can be
scanned while their spans are still being read. -/
theorem frame_definition (d d' : Directory) (depth : Nat) (h : UInt8) (bs : Bytes) :
    frame d true depth h bs = frame d' true depth h bs := by
  by_cases call : h = 0x5c <;> by_cases batch : h = 0x5d <;>
    simp [frame, call, batch, guard, failure]

theorem scanRange_definition (d d' : Directory) (fuel : Nat) (depth : Depth) (off : Nat)
    (wire : Bytes) (rev : List Instr) :
    scanRange d true fuel off depth wire rev = scanRange d' true fuel off depth wire rev := by
  induction fuel generalizing depth off wire rev with
  | zero => cases wire <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons h bs =>
      simp only [scanRange, frame_definition d d', ih]

def emptyDirectory : Directory := ⟨⟨0, 0, none⟩, [], 0, [], [], (0,[])⟩

def scanDefinition : Bytes → Option Routine := routine emptyDirectory

theorem routine_independent (d : Directory) : routine d = scanDefinition := by
  funext body
  simp only [routine, routineUsing, scanDefinition, scan, scanRange_definition d emptyDirectory]

end RegScript.ReleaseControl
