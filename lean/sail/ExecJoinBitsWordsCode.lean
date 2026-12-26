import ExecBaseByte
import SourceBorrow

/-! The two JOIN_BITS readers have the same control flow. The second
  uses a different accumulator and preserves the first result in a3. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

namespace JoinWords

def entry (low : Bool) := if low then 459 else 203
def done (low : Bool) := if low then 471 else 459
def slot (low : Bool) := if low then 16 else 536
def acc (low : Bool) := if low then 12 else 13
def limit (low : Bool) := if low then 14 else 12
def temp (low : Bool) := if low then 15 else 14

def init (low : Bool) (op : Alu) (w : Registers) (p : Nat) :=
  put (put (put w (acc low) (op.plus 0 0)) 10 p) (limit low) (op.plus p (w (limit low)))

def advance (low : Bool) (op : Alu) (w : Registers) (b : Nat) :=
  let hi := op.left (w (acc low)) 8
  let t := put (put w (temp low) b) (acc low) hi
  put (put t 10 (op.plus (w 10) 1)) (acc low) (op.join hi b)

structure Reader (code : List Insn) (start : Nat) (low : Bool) : Prop where
  size : ∀ op w, runSegment code op 2 (start+entry low) w =
    .read 8 (op.plus (w 2) (slot low+8)) fun len =>
      let t := put w (limit low) len
      if len = 0 then .tail (address (start+(done low-1))) t
      else .tail (address (start+entry low+2)) t
  pointer : ∀ op w, runSegment code op 3 (start+entry low+2) w =
    .read 8 (op.plus (w 2) (slot low)) fun p =>
      .tail (address (start+entry low+5)) (init low op w p)
  byte : ∀ op w, runSegment code op 5 (start+entry low+5) w =
    .read 1 (op.plus (w 10) 0) fun b =>
      let t := advance low op w b
      if t 10 ≠ w (limit low) then .tail (address (start+entry low+5)) t
      else .tail (address (start+entry low+10)) t
  jump : ∀ w, runSegment code rv 1 (start+entry low+10) w =
    .tail (address (start+done low)) w
  empty : ∀ op w, runSegment code op 1 (start+(done low-1)) w =
    .tail (address (start+done low)) (put w (acc low) (op.plus 0 0))

end JoinWords

structure JoinWords (code : List Insn) (start : Nat) : Prop where
  high : JoinWords.Reader code start false
  low : JoinWords.Reader code start true

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
