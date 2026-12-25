import Link.Image

/-! The packed-product handler computes the low word directly.
  Its four 32-bit products and two carries give the high word
  before the branch that selects extra addends. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def limbs (op : Alu) (w : Registers) :=
  let x := w 21
  let y := w 10
  let t := put (put (put w 20 (op.mul y x)) 11 (op.left x 32)) 12 (op.right x 32)
  let t := put (put t 13 (op.left y 32)) 10 (op.right y 32)
  let t := put (put t 14 (op.right (t 11) 32)) 15 (op.right (t 13) 32)
  let t := put t 11 (op.mulHigh (t 13) (t 11))
  let t := put t 13 (op.mul (t 10) (t 12))
  let t := put t 12 (op.mul (t 15) (t 12))
  let t := put t 11 (op.right (t 11) 32)
  put t 10 (op.mul (t 10) (t 14))

def carries (op : Alu) (w : Registers) :=
  let t := put w 11 (op.plus (w 11) (w 12))
  let t := put t 12 (op.right (t 11) 32)
  let t := put t 11 (op.left (t 11) 32)
  let t := put t 12 (op.plus (t 12) (t 13))
  let t := put t 11 (op.right (t 11) 32)
  let t := put t 10 (op.plus (t 11) (t 10))
  let t := put (put t 10 (op.right (t 10) 32)) 11 (op.plus 0 12)
  put t 21 (op.plus (t 12) (t 10))

structure ProductCode (code : List Insn) (product : Nat) : Prop where
  multiply : ∀ op w, runSegment code op 22 (product+114) w =
    let t := carries op (limbs op w)
    if w 19 ≠ t 11 then .tail (address (product+228)) t else .tail (address (product+136)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
