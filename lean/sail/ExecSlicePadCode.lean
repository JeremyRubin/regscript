import ExecSliceFrame
import Link.Memory

/-! Clear the padding, then branch to the bit loop or copy the
  requested byte span. An empty byte span skips the pointer load. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

namespace PadCode

def fillArgs (op : Alu) (w : Registers) :=
  put (put (put w 10 (op.plus (w 2) 8)) 11 (op.plus 0 0)) 12 (op.plus (w 19) 0)

def copyArgs (op : Alu) (w : Registers) (p : Nat) :=
  let buf := op.plus (w 2) 8
  let start := op.left (w 22) 32
  let len := op.left (w 20) 32
  let t := put (put (put w 10 buf) 10 (op.plus buf (w 19))) 11 p
  let t := put (put (put t 22 start) 12 len) 13 (op.right start 32)
  put (put t 11 (op.plus p (t 13))) 12 (op.right len 32)

end PadCode

open PadCode in
structure PadCode (code : List Insn) (slice : Nat) : Prop where
  fill : ∀ op w, runSegment code op 3 (slice+257) w =
    .tail (address (slice+260)) (fillArgs op w)
  memset : Replay.callTarget code (slice+260) = some (address 49153)
  mode : ∀ w, runSegment code rv 1 (slice+262) w =
    if w 23 = 0 then .tail (address (slice+289)) w else .tail (address (slice+263)) w
  empty : ∀ w, runSegment code rv 1 (slice+263) w =
    if w 20 = 0 then .tail (address (slice+323)) w else .tail (address (slice+264)) w
  copy : ∀ op w, runSegment code op 8 (slice+264) w =
    .read 8 (op.plus (w 2) 264) fun p => .tail (address (slice+272)) (copyArgs op w p)
  memcpy : Replay.callTarget code (slice+272) = some (address 49152)
  resume : ∀ w, runSegment code rv 1 (slice+274) w = .tail (address (slice+323)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
