import ExecBaseByte
import SourceBorrow

/-! The packed reduction writes between one and eight bytes in the
  top local buffer of rs_base_op. The overflow test uses the value
  before the last right shift. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace ReductionWrite

def setup (op : Alu) (w : Registers) :=
  let high := op.left (w 14) 32
  let off := op.mask (w 10) 7
  let buf := op.plus (w 2) 1568
  let t := put (put (put w 12 high) 10 off) 11 buf
  let t := put (put t 12 (op.right high 32)) 13 (op.plus off 1)
  put (put t 10 (op.plus buf off)) 11 (op.plus (w 2) 1567)

def next (op : Alu) (w : Registers) :=
  let t := put w 14 (op.plus (w 12) 0)
  put (put t 10 (op.plus (w 10) (2^64-1))) 12 (op.right (w 12) 8)

structure Cursor (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (width : Nat) : Prop extends ByteCaller domain v w pc m where
  size : w 13 = width
  stop : w 11 = base v+1567

end ReductionWrite

open ReductionWrite in
structure ReductionWrite (code : List Insn) (start : Nat) : Prop where
  init : ∀ op w, runSegment code op 7 (start+589) w =
    .tail (address (start+596)) (setup op w)
  digit : ∀ op w, runSegment code op 5 (start+596) w =
    let t := next op w
    .write 1 (op.plus (w 10) 0) (op.byte (w 12))
      (if t 10 ≠ w 11 then .tail (address (start+596)) t else .tail (address (start+601)) t)
  overflow : ∀ op w, runSegment code op 2 (start+601) w =
    let t := put w 10 (op.plus 0 256)
    if w 14 ≥ t 10 then .tail (address (start+334)) t else .tail (address (start+603)) t
  args : ∀ op w, runSegment code op 2 (start+603) w =
    .tail (address (start+419)) (put w 12 (op.plus (w 2) 1568))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
