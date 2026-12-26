import Link.Image
import Link.Effects

/-! Linked weight counting. The direct path first clears twelve
    32-bit bins. FSE reaches the same setup with the bins cleared. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Histogram

noncomputable section

def setup (op : Alu) (t : Registers) :=
  let r := put (put t 16 (op.plus 0 0)) 7 (op.plus 0 5)
  let r := put (put r 12 (op.plus (t 22) (t 21))) 23 (op.minus (t 23) (t 21))
  let r := put (put (put r 17 (op.plus (t 2) 212)) 5 (op.plus 0 11)) 6 (op.plus 0 1)
  let offset := op.left (op.plus 0 5) 10
  let r := put (put r 7 offset) 20 (op.plus (t 20) offset)
  put (put r 7 (op.plus (t 2) 472)) 28 (op.plus (t 15) 0)

def locate (op : Alu) (r : Registers) :=
  let isZero := op.ltU (r 29) 1
  let bit := op.plus (r 29) (2^64-1)
  let idx := op.left (r 29) 2
  let v := put (put (put r 30 isZero) 31 bit) 29 idx
  let v := put (put v 31 (op.leftWord (r 6) bit)) 30 (op.plus isZero (2^64-1))
  put v 29 (op.plus (r 7) idx)

def addWeight (op : Alu) (v : Registers) (bin : Nat) :=
  let amount := op.mask (v 30) (v 31)
  let r := put (put v 21 (op.signed 32 bin)) 30 amount
  let r := put (put r 28 (op.plus (v 28) (2^64-1))) 16 (op.addWord amount (v 16))
  put r 21 (op.plus (op.signed 32 bin) 1)

structure Prefix (code : List Insn) (start : Nat) : Prop where
  clear : ∀ op t, runSegment code op 6 (start+303) t =
    (.write 8 (op.plus (t 2) 504) 0 <|
    .write 8 (op.plus (t 2) 512) 0 <|
    .write 8 (op.plus (t 2) 472) 0 <|
    .write 8 (op.plus (t 2) 480) 0 <|
    .write 8 (op.plus (t 2) 488) 0 <|
    .write 8 (op.plus (t 2) 496) 0 (.tail (address (start+309)) t))
  enter : ∀ op t, runSegment code op 11 (start+309) t =
    .tail (address (start+320)) (setup op t)

structure Code (code : List Insn) (start : Nat) : Prop extends Prefix code start where
  check : ∀ op r, runSegment code op 2 (start+320) r =
    .read 1 (op.plus (r 17) 0) fun x =>
      if r 5 < x then .tail (address (start+502)) (put r 29 x)
      else .tail (address (start+322)) (put r 29 x)
  slot : ∀ op r, runSegment code op 6 (start+322) r =
    .tail (address (start+328)) (locate op r)
  update : ∀ op v, runSegment code op 8 (start+328) v =
    .read 4 (op.plus (v 29) 0) fun bin =>
      let u := addWeight op v bin
      let r := put u 17 (op.plus (v 17) 1)
      .write 4 (op.plus (v 29) 0) (op.low (u 21))
        (if u 28 ≠ 0 then .tail (address (start+320)) r else .tail (address (start+336)) r)
  test : ∀ op r, runSegment code op 3 (start+336) r =
    let v := put (put r 17 (op.addWord (r 16) (2^64-2048))) 5 (op.plus 0 (2^64-2047))
    if v 17 < v 5 then .tail (address (start+502)) v else .tail (address (start+339)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Histogram
