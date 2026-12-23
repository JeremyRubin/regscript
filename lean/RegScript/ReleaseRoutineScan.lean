import RegScript.ReleaseScan

namespace RegScript.ReleaseControl

/-- Callee bodies cannot dispatch either CALL or BATCH. The remaining frame
grammar has no dependency on the outer directory, so definitions can be
scanned while their spans are still being read. -/
theorem frame_definition (d d' : Directory) (depth : Nat) (h : UInt8) (bs : Bytes) :
    frame d true depth h bs = frame d' true depth h bs := by
  unfold frame
  by_cases family : h.toNat / 16 != 11
  · simp [family]
  · cases bs with
    | nil => simp [family]
    | cons k tail =>
      by_cases batch : k.toNat = 0x3e <;> by_cases call : k.toNat = 0x3f <;>
        simp [family, batch, call, guard, failure]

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
