import ExecBaseByte
import SourceBorrow

/-! The two JOIN_BITS readers have the same control flow. The second
  uses a different accumulator and preserves the first result in a1. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

namespace JoinWords

def entry (low : Bool) := if low then 183 else 174
def done (low : Bool) := if low then 192 else 183
def slot (low : Bool) := if low then 8 else 528
def acc (low : Bool) := if low then 12 else 11
def limit (low : Bool) := if low then 13 else 12
def retained (low : Bool) := if low then 11 else 13

def init (low : Bool) (op : Alu) (w : Registers) (p : Nat) :=
  put (put w 10 p) (limit low) (op.plus p (w (limit low)))

def advance (low : Bool) (op : Alu) (w : Registers) (b : Nat) :=
  let hi := op.left (w (acc low)) 8
  let t := put (put w 14 b) (acc low) hi
  put (put t 10 (op.plus (w 10) 1)) (acc low) (op.join hi b)

structure Reader (code : List Insn) (start : Nat) (low : Bool) : Prop where
  size : ∀ op w, runSegment code op 2 (start+entry low) w =
    let t := put w (acc low) (op.plus 0 0)
    if w (limit low) = 0 then .tail (address (start+done low)) t
    else .tail (address (start+entry low+2)) t
  pointer : ∀ op w, runSegment code op 2 (start+entry low+2) w =
    .read 8 (op.plus (w 2) (slot low)) fun p =>
      .tail (address (start+entry low+4)) (init low op w p)
  byte : ∀ op w, runSegment code op 5 (start+entry low+4) w =
    .read 1 (op.plus (w 10) 0) fun b =>
      let t := advance low op w b
      if t 10 ≠ w (limit low) then .tail (address (start+entry low+4)) t
      else .tail (address (start+done low)) t

end JoinWords

structure JoinWords (code : List Insn) (start : Nat) : Prop where
  high : JoinWords.Reader code start false
  low : JoinWords.Reader code start true

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
