import ExecReductionLoopCode
import RegScript.RV.Transfer

/-! L1 uses a fixed sixteen-byte inner loop. A vector steps by
    sixteen after each group. A broadcast reuses the same stack
    buffer, including for the final short tail. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

def fillArgs (op : Alu) (w : Registers) :=
  let dst := op.plus (w 2) 528
  put (put (put w 10 dst) 12 (op.plus 0 16)) 21 dst

def groups (op : Alu) (w : Registers) :=
  let step := op.ltU 0 (w 19)
  let t := put (put (put w 11 (op.plus 0 0)) 12 (op.plus 0 0)) 13 step
  put (put (put t 13 (op.left step 4)) 14 (op.plus 0 15)) 10 (op.plus (w 21) 0)

def group (op : Alu) (w : Registers) :=
  let n := op.mul (w 13) (w 11)
  let p := op.plus n (w 21)
  let t := put (put (put w 15 n) 15 p) 15 (op.plus p 16)
  put (put t 16 (op.plus (w 18) 0)) 17 (op.plus (w 10) 0)

def nextGroup (op : Alu) (w : Registers) :=
  let t := put (put w 18 (op.plus (w 18) 16)) 10 (op.plus (w 10) (w 13))
  put (put t 20 (op.plus (w 20) (2^64-16))) 11 (op.plus (w 11) 1)

def lhs (full : Bool) := if full then 16 else 18
def rhs (full : Bool) := if full then 17 else 10
def stopReg (full : Bool) := if full then 15 else 20
def pairSite (full : Bool) := if full then 90 else 587

def summed (full : Bool) (op : Alu) (w : Registers) (x y : Nat) :=
  let a := if full then 5 else 11
  let b := if full then 6 else 13
  let d := op.minus x y
  let t := advance op (put (put w a x) b y) (rhs full)
  let t := put (put (put t a d) b (sign d)) a (magnitude op d)
  let t := if full then
      let z := op.subWord (sign d) (w 12)
      put (put t 12 z) 12 (op.subWord (magnitude op d) z)
    else
      let z := op.subWord (w 12) (sign d)
      put (put t 12 z) 12 (op.plus z (magnitude op d))
  advance op t (lhs full)

structure L1Code (code : List Insn) (start : Nat) : Prop where
  choose : ∀ op w, runSegment code op 2 (start+70) w =
    let t := put w 21 (op.plus (w 19) 0)
    if w 19 ≠ 0 then .tail (address (start+77)) t else .tail (address (start+72)) t
  fill : ∀ op w, runSegment code op 3 (start+72) w =
    .tail (address (start+75)) (fillArgs op w)
  call : Replay.callTarget code (start+75) = some (address 49153)
  test : ∀ op w, runSegment code op 2 (start+77) w =
    let t := put w 10 (op.plus 0 16)
    if w 20 < t 10 then .tail (address (start+583)) t else .tail (address (start+79)) t
  short : ∀ op w, runSegment code op 2 (start+583) w =
    .tail (address (start+585)) (put (put w 12 (op.plus 0 0)) 10 (op.plus (w 21) 0))
  init : ∀ op w, runSegment code op 6 (start+79) w =
    .tail (address (start+85)) (groups op w)
  beginGroup : ∀ op w, runSegment code op 5 (start+85) w =
    .tail (address (start+90)) (group op w)
  pair : ∀ full op w, runSegment code op 10 (start+pairSite full) w =
    .read 1 (op.plus (w (lhs full)) 0) fun x =>
    .read 1 (op.plus (w (rhs full)) 0) fun y =>
      let t := summed full op w x y
      if t (rhs full) ≠ w (stopReg full) then .tail (address (start+pairSite full)) t
      else .tail (address (start + (if full then 100 else 597))) t
  more : ∀ op w, runSegment code op 5 (start+100) w =
    let t := nextGroup op w
    if w 14 < t 20 then .tail (address (start+85)) t else .tail (address (start+105)) t
  done : ∀ w, runSegment code rv 1 (start+105) w = .tail (address (start+585)) w
  tailTest : ∀ w, runSegment code rv 1 (start+585) w =
    if w 20 = 0 then .tail (address (start+597)) w else .tail (address (start+586)) w
  tailEnd : ∀ op w, runSegment code op 1 (start+586) w =
    .tail (address (start+587)) (put w 20 (op.plus (w 10) (w 20)))
  flags : ∀ op w, runSegment code op 2 (start+597) w =
    .read 1 (op.plus (w 2) 1559) fun b => .tail (address (start+669)) (put w 10 b)

structure Code (code : List Insn) (start : Nat) : Prop where
  loops : Loops code start
  l1 : L1Code code start

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
