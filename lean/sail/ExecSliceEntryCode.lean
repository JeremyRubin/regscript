import ExecSliceFrame
import WalkOperandFields

/-! The two calls to rs_take share a descriptor at the stack pointer.
  The short form reads three bytes. All other forms read four. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def select (op : Alu) (w : Registers) :=
  let t := put (put w 8 (op.plus (w 13) 0)) 19 (op.plus (w 12) 0)
  let t := put (put t 13 (op.plus (w 11) 0)) 11 (op.mask (w 12) (2^64-2))
  put (put t 12 (op.plus 0 22)) 9 (op.plus (w 10) 0)

def progArgs (op : Alu) (w : Registers) :=
  put (put (put w 11 (op.plus 0 4)) 12 (op.plus (w 2) 0)) 10 (op.plus (w 13) 0)

def scalarArgs (op : Alu) (w : Registers) :=
  let delta := op.plus (w 19) (2^64-48)
  let long := op.ltU 0 delta
  let t := put (put w 10 delta) 11 long
  put (put (put t 11 (op.plus long 3)) 12 (op.plus (w 2) 0)) 10 (op.plus (w 13) 0)

structure EntryCode (code : List Insn) (slice take : Nat) : Prop extends Layout code slice where
  init : ∀ op w, runSegment code op 7 (slice+11) w =
    let t := select op w
    if t 11 ≠ t 12 then .tail (address (slice+49)) t else .tail (address (slice+18)) t
  program : ∀ op w, runSegment code op 5 (slice+18) w =
    runSegment code op 2 (slice+21) (progArgs op w)
  scalar : ∀ op w, runSegment code op 7 (slice+49) w =
    runSegment code op 2 (slice+54) (scalarArgs op w)
  programCall : Replay.callTarget code (slice+21) = some (address take)
  scalarCall : Replay.callTarget code (slice+54) = some (address take)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
