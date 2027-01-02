import ExecReductionLoopCode
import RegScript.RV.Transfer

/-! L1 uses a fixed sixteen-byte inner loop. A vector steps by
    sixteen after each group. A broadcast reuses the same stack
    buffer, including for the final short tail. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

def fillArgs (op : Alu) (w : Registers) :=
  let dst := op.plus (w 2) 528
  let t := put (put (put w 10 dst) 12 (op.plus 0 16)) 19 dst
  put (put t 20 (op.plus (w 13) 0)) 21 (op.plus (w 14) 0)

def restored (op : Alu) (w : Registers) :=
  put (put w 14 (op.plus (w 21) 0)) 13 (op.plus (w 20) 0)

def groups (op : Alu) (w : Registers) :=
  let step := op.ltU 0 (w 13)
  let t := put (put (put w 11 (op.plus 0 0)) 12 (op.plus 0 0)) 13 step
  put (put (put t 13 (op.left step 4)) 15 (op.plus 0 15)) 10 (op.plus (w 19) 0)

def group (op : Alu) (w : Registers) :=
  let n := op.mul (w 13) (w 11)
  let p := op.plus n (w 19)
  let t := put (put (put w 16 n) 16 p) 16 (op.plus p 16)
  put (put t 17 (op.plus (w 18) 0)) 5 (op.plus (w 10) 0)

def nextGroup (op : Alu) (w : Registers) :=
  let t := put (put w 18 (op.plus (w 18) 16)) 10 (op.plus (w 10) (w 13))
  put (put t 14 (op.plus (w 14) (2^64-16))) 11 (op.plus (w 11) 1)

def lhs (full : Bool) := if full then 17 else 18
def rhs (full : Bool) := if full then 5 else 10
def stopReg (full : Bool) := if full then 16 else 14
def pairSite (full : Bool) := if full then 445 else 637

def summed (full : Bool) (op : Alu) (w : Registers) (x y : Nat) :=
  let a := if full then 6 else 11
  let b := if full then 7 else 13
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
  choose : ∀ op w, runSegment code op 2 (start+421) w =
    let t := put w 19 (op.plus (w 13) 0)
    if w 13 ≠ 0 then .tail (address (start+432)) t else .tail (address (start+423)) t
  fill : ∀ op w, runSegment code op 5 (start+423) w =
    .tail (address (start+428)) (fillArgs op w)
  call : Replay.callTarget code (start+428) = some (address 49153)
  recover : ∀ op w, runSegment code op 2 (start+430) w =
    .tail (address (start+432)) (restored op w)
  test : ∀ op w, runSegment code op 2 (start+432) w =
    let t := put w 10 (op.plus 0 16)
    if w 14 < t 10 then .tail (address (start+633)) t else .tail (address (start+434)) t
  short : ∀ op w, runSegment code op 2 (start+633) w =
    .tail (address (start+635)) (put (put w 12 (op.plus 0 0)) 10 (op.plus (w 19) 0))
  init : ∀ op w, runSegment code op 6 (start+434) w =
    .tail (address (start+440)) (groups op w)
  beginGroup : ∀ op w, runSegment code op 5 (start+440) w =
    .tail (address (start+445)) (group op w)
  pair : ∀ full op w, runSegment code op 10 (start+pairSite full) w =
    .read 1 (op.plus (w (lhs full)) 0) fun x =>
    .read 1 (op.plus (w (rhs full)) 0) fun y =>
      let t := summed full op w x y
      if t (rhs full) ≠ w (stopReg full) then .tail (address (start+pairSite full)) t
      else .tail (address (start + (if full then 455 else 647))) t
  more : ∀ op w, runSegment code op 5 (start+455) w =
    let t := nextGroup op w
    if w 15 < t 14 then .tail (address (start+440)) t else .tail (address (start+460)) t
  done : ∀ w, runSegment code rv 1 (start+460) w = .tail (address (start+635)) w
  tailTest : ∀ w, runSegment code rv 1 (start+635) w =
    if w 14 = 0 then .tail (address (start+647)) w else .tail (address (start+636)) w
  tailEnd : ∀ op w, runSegment code op 1 (start+636) w =
    .tail (address (start+637)) (put w 14 (op.plus (w 10) (w 14)))
  flags : ∀ op w, runSegment code op 2 (start+647) w =
    .read 1 (op.plus (w 2) 1558) fun b => .tail (address (start+719)) (put w 10 b)

structure Code (code : List Insn) (start : Nat) : Prop where
  loops : Loops code start
  l1 : L1Code code start

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
