import ExecReductionLoopSites
import ExecReductionDistance
import ExecReductionPopcount
import ExecBaseByte
import SourceBorrow

/-! Control flow for the five byte-at-a-time loops. Wide sums clear
    a2 before selecting the operand. The narrow vector loops reuse
    a1, which holds the pivot on the scalar path. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

def selected (k : Kind) (op : Alu) (w : Registers) :=
  if wide k then put w 12 (op.plus 0 0) else w

def checkSite (k : Kind) (vector : Bool) :=
  if vector then entry k.mode + (if wide k then 2 else 1) else scalar k

def checked (k : Kind) (vector : Bool) (op : Alu) (w : Registers) :=
  if vector ∨ wide k then w else put w 12 (op.plus 0 0)

def clearSite (k : Kind) (vector : Bool) :=
  checkSite k vector + (if vector ∨ wide k then 1 else 2)

def initial (k : Kind) (vector : Bool) (op : Alu) (w : Registers) :=
  let t := if vector ∧ ¬ wide k then put w 11 (op.plus 0 0) else w
  put t 20 (op.plus (w (cursor vector)) (w 20))

def initSteps (k : Kind) (vector : Bool) :=
  (if vector ∧ ¬ wide k then 2 else 1) + (if k = .linf then 1 else 0)

def exitSteps (k : Kind) (vector : Bool) :=
  match k with
  | .dot | .l2sq => 1
  | .linf => if vector then 2 else 1
  | .l0 => 4
  | .hamming => 3

def finished (k : Kind) (vector : Bool) (op : Alu) (w : Registers) :=
  let r := accReg k vector
  if wide k then w
  else if k = .linf then put w 12 (op.mask (w r) 255)
  else
    let a := op.left (w r) 48
    put (put w r a) 12 (op.right a 48)

structure Control (code : List Insn) (start : Nat) : Prop where
  select : ∀ k op w, runSegment code op (if wide k then 2 else 1) (start+entry k.mode) w =
    let t := selected k op w
    if w 19 = 0 then .tail (address (start+scalar k)) t
    else .tail (address (start+checkSite k true)) t
  check : ∀ k (vector : Bool) op w, runSegment code op (if vector ∨ wide k then 1 else 2)
      (start+checkSite k vector) w =
    let t := checked k vector op w
    if w 20 = 0 then .tail (address (start + (if vector ∧ ¬ wide k then 581 else 669))) t
    else .tail (address (start+clearSite k vector)) t
  empty : ∀ op w, runSegment code op 2 (start+581) w =
    .tail (address (start+669)) (put w 12 (op.plus 0 0))
  init : ∀ k vector op w, runSegment code op (initSteps k vector) (start+clearSite k vector) w =
    .tail (address (start+head k vector)) (initial k vector op w)
  more : ∀ k vector w, runSegment code rv 1 (start+branch k vector) w =
    if k = .linf then
      if w (cursor vector) = w 20 then .tail (address (start+exitSite k vector)) w
      else .tail (address (start+head k vector)) w
    else
      if w (cursor vector) ≠ w 20 then .tail (address (start+head k vector)) w
      else .tail (address (start+exitSite k vector)) w
  finish : ∀ k vector op w, runSegment code op (exitSteps k vector) (start+exitSite k vector) w =
    .tail (address (start+669)) (finished k vector op w)

def pairLoads (vector : Bool) (op : Alu) (w : Registers) (next : Nat → Nat → Trace) :=
  Trace.read 1 (op.plus (w 18) 0) fun x =>
    if vector then .read 1 (op.plus (w 19) 0) (next x) else next x (w 11)

def advance (op : Alu) (w : Registers) (r : Nat) := put w r (op.plus (w r) 1)

def loaded (k : Kind) (vector : Bool) (op : Alu) (w : Registers) (x y : Nat) :=
  if vector then advance op (put (put w (if wide k then 11 else 12) x) 13 y) 19
  else advance op (put w 13 x) 18

def squared (op : Alu) (w : Registers) (r tmp x y : Nat) :=
  let d := op.minus x y
  let t := put (put w r d) tmp (sign d)
  let a := magnitude op d
  let b := op.subWord a (sign d)
  put (put (put t r a) r b) r (op.mul b b)

def counted (op : Alu) (w : Registers) (r tmp x y : Nat) :=
  let a := op.xor y x
  let b := op.subWord a (op.mask (op.right a 1) 85)
  let c := op.plus (op.mask (op.right b 2) 51) (op.mask b 51)
  let t := put (put (put w r a) tmp (op.right a 1)) tmp (op.mask (op.right a 1) 85)
  let t := put (put (put t r b) tmp (op.mask b 51)) r (op.right b 2)
  let t := put (put (put t r (op.mask (op.right b 2) 51)) r c) tmp (op.right c 4)
  put (put t r (op.plus (op.right c 4) c)) r (pop op x y)

def updated (k : Kind) (vector : Bool) (op : Alu) (w : Registers) (x y : Nat) :=
  let t := loaded k vector op w x y
  let r := if vector then (if wide k then 11 else 12) else 13
  let tmp := if vector then 13 else 14
  let acc := accReg k vector
  let t := match k with
    | .dot => put t r (if vector then op.mul y x else op.mul x y)
    | .l2sq => squared op t r tmp x y
    | .l0 => put (put t r (op.xor x y)) r (op.ltU 0 (op.xor x y))
    | .hamming => if vector then counted op t r tmp x y else counted op t r tmp y x
    | .linf => t
  let n := if k = .l0 ∨ k = .hamming then op.plus (w acc) (t r) else op.plus (t r) (w acc)
  let t := put t acc n
  if vector then advance op t 18 else t

structure Arithmetic (code : List Insn) (start : Nat) : Prop where
  body : ∀ k, k ≠ .linf → ∀ vector op w,
    runSegment code op (branch k vector - head k vector) (start+head k vector) w =
      pairLoads vector op w fun x y =>
        .tail (address (start+branch k vector)) (updated k vector op w x y)

def compared (vector : Bool) (op : Alu) (w : Registers) (x y : Nat) :=
  let r := if vector then 12 else 13
  let tmp := if vector then 13 else 14
  let acc := accReg .linf vector
  let t := if vector then put (put w r x) tmp y else put w r x
  let d := op.minus x y
  let t := put (put (put t r d) tmp (sign d)) r (magnitude op d)
  let n := op.minus (magnitude op d) (sign d)
  let t := put (put t tmp n) r (op.mask (w acc) 255)
  put t acc (op.plus n 0)

def retained (vector : Bool) (op : Alu) (w : Registers) :=
  put w (accReg .linf vector) (op.plus (w (if vector then 12 else 13)) 0)

def moved (vector : Bool) (op : Alu) (w : Registers) :=
  advance op (if vector then advance op w 19 else w) 18

structure Maximum (code : List Insn) (start : Nat) : Prop where
  compare : ∀ (vector : Bool) op w,
    runSegment code op (if vector then 9 else 8) (start+head .linf vector) w =
      pairLoads vector op w fun x y =>
        let t := compared vector op w x y
        if t (if vector then 12 else 13) < t (if vector then 13 else 14)
        then .tail (address (start + (if vector then 530 else 625))) t
        else .tail (address (start + (if vector then 542 else 635))) t
  retain : ∀ (vector : Bool) op w,
    runSegment code op 2 (start + (if vector then 542 else 635)) w =
      .tail (address (start + (if vector then 530 else 625))) (retained vector op w)
  move : ∀ (vector : Bool) op w,
    runSegment code op (if vector then 2 else 1) (start + (if vector then 530 else 625)) w =
      .tail (address (start+branch .linf vector)) (moved vector op w)

structure Loops (code : List Insn) (start : Nat) : Prop where
  control : Control code start
  arithmetic : Arithmetic code start
  maximum : Maximum code start

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
