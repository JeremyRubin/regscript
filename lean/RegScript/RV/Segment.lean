import RegScript.RVLinked

/-! Execute through a bounded number of instructions, exposing the
next PC instead of faulting at the boundary. An earlier transfer out
of the linked image still ends the run. -/
namespace RegScript.RV64

def runSegment (code : List Insn) (a : Alu) : Nat → Nat → Registers → Trace
  | 0, pc, r => .tail (address pc) r
  | n+1, pc, r =>
    match code[pc]? with
    | none => .fault
    | some i => linkedStep a code.length i pc r (runSegment code a n)

/-- At the boundary the next instruction has not executed. This works
both for an internal jump and for a transfer out of the linked text. -/
theorem dispatch_zero (code : List Insn) (op : Alu) (pc : Nat) (r : Registers) :
    dispatch code.length (address pc) r (runSegment code op 0) = .tail (address pc) r := by
  have align : address pc % 4 = 0 := by unfold address origin; omega
  rw [dispatch, if_neg (by omega)]
  split
  · rw [show (address pc - origin) / 4 = pc by unfold address; omega, runSegment]
  rfl

end RegScript.RV64
