import ExecReductionLoopSites
import ExecReductionPopcount
import ExecBaseByte
import SourceBorrow

/-! The six loops share a pointer comparison and right-byte selection.
  Their bodies end immediately before the common comparison shape.
  Separate the running maximum, the two absolute distances and the
  three arithmetic bodies that consume a pair without branching. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

open ReleaseReduction

def fetch (m : Mode) := if m = .dot ∨ m = .l0 ∨ m = .hamming then 2 else 1

def initial (op : Alu) (w : Registers) :=
  put (put w 15 (op.plus (w 13) (w 15))) 16 (op.plus (w 11) 0)

structure Control (code : List Insn) (start : Nat) : Prop where
  zero : ∀ m, m ≠ .linf → ∀ w, runSegment code rv 2 (start+entry m) w =
    let t := put w 14 0
    if w 15 = 0 then .tail (address (start+809)) t else .tail (address (start+entry m+2)) t
  maximum : ∀ w, runSegment code rv 1 (start+746) w =
    if w 15 = 0 then .tail (address (start+808)) w else .tail (address (start+747)) w
  empty : ∀ w, runSegment code rv 1 (start+808) w = .tail (address (start+809)) (put w 14 0)
  clear : ∀ w, runSegment code rv 1 (start+747) w = .tail (address (start+748)) (put w 17 0)
  setup : ∀ m op w, runSegment code op 3 (start+entry m+2) w =
    .tail (address (start+head m)) (initial op w)
  pivot : ∀ m op w, runSegment code op 2 (start+head m) w =
    let t := put w (operand m) (op.plus (w 12) 0)
    if w 11 = 0 then .tail (address (start+body m)) t else .tail (address (start+head m+2)) t
  vector : ∀ m op w, runSegment code op (fetch m) (start+head m+2) w =
    .read 1 (op.plus (w 16) 0) fun y => .tail (address (start+body m)) (put w (operand m) y)
  more : ∀ m w, runSegment code rv 1 (start+head m-1) w =
    if w 13 = w 15 then .tail (address (start+809)) w else .tail (address (start+head m)) w

def dotRegs (op : Alu) (w : Registers) (x : Nat) :=
  let d := op.mul (w 17) x
  let t := put (put (put w 5 x) 13 (op.plus (w 13) 1)) 17 d
  put (put t 14 (op.plus d (w 14))) 16 (op.plus (w 16) 1)

def l0Regs (op : Alu) (w : Registers) (x : Nat) :=
  let d := op.xor x (w 17)
  let nz := op.ltU 0 d
  let t := put (put (put w 5 x) 13 (op.plus (w 13) 1)) 17 d
  put (put (put t 17 nz) 14 (op.plus (w 14) nz)) 16 (op.plus (w 16) 1)

def hammingRegs (op : Alu) (w : Registers) (x : Nat) :=
  let a := op.xor (w 17) x
  let b := op.subWord a (op.mask (op.right a 1) 85)
  let c := op.plus (op.mask (op.right b 2) 51) (op.mask b 51)
  let d := pop op x (w 17)
  let t := put (put (put w 5 x) 13 (op.plus (w 13) 1)) 17 a
  let t := put (put (put t 5 (op.right a 1)) 5 (op.mask (op.right a 1) 85)) 17 b
  let t := put (put (put t 5 (op.mask b 51)) 17 (op.right b 2)) 17 (op.mask (op.right b 2) 51)
  let t := put (put (put t 17 c) 5 (op.right c 4)) 17 (op.plus (op.right c 4) c)
  put (put (put t 17 d) 14 (op.plus d (w 14))) 16 (op.plus (w 16) 1)

structure Arithmetic (code : List Insn) (start : Nat) : Prop where
  dot : ∀ op w, runSegment code op 5 (start+718) w =
    .read 1 (op.plus (w 13) 0) fun x => .tail (address (start+723)) (dotRegs op w x)
  l0 : ∀ op w, runSegment code op 6 (start+772) w =
    .read 1 (op.plus (w 13) 0) fun x => .tail (address (start+778)) (l0Regs op w x)
  hamming : ∀ op w, runSegment code op 15 (start+788) w =
    .read 1 (op.plus (w 13) 0) fun x => .tail (address (start+803)) (hammingRegs op w x)

def distanceRegs (square : Bool) (op : Alu) (w : Registers) :=
  let t := if square then
    let d := op.mul (w 17) (w 17)
    let t := put (put w 17 d) 13 (op.plus (w 13) 1)
    put t 14 (op.plus d (w 14))
  else
    put (put w 14 (op.plus (w 17) (w 14))) 13 (op.plus (w 13) 1)
  put t 16 (op.plus (w 16) 1)

structure Distance (code : List Insn) (start : Nat) (square : Bool) : Prop where
  load : ∀ op w, runSegment code op 2 (start + if square then 742 else 560) w =
    .read 1 (op.plus (w 13) 0) fun x =>
      if x ≥ w 17 then .tail (address (start + if square then 733 else 552)) (put w 5 x)
      else .tail (address (start + if square then 744 else 562)) (put w 5 x)
  forward : ∀ op w, runSegment code op 1 (start + if square then 733 else 552) w =
    .tail (address (start + if square then 734 else 553)) (put w 17 (op.minus (w 5) (w 17)))
  reverse : ∀ op w, runSegment code op 2 (start + if square then 744 else 562) w =
    .tail (address (start + if square then 734 else 553)) (put w 17 (op.minus (w 17) (w 5)))
  add : ∀ op w, runSegment code op (if square then 4 else 3) (start + if square then 734 else 553) w =
    .tail (address (start + if square then 738 else 556)) (distanceRegs square op w)

structure Maximum (code : List Insn) (start : Nat) : Prop where
  load : ∀ op w, runSegment code op 2 (start+758) w =
    .read 1 (op.plus (w 13) 0) fun x =>
      if x < w 14 then .tail (address (start+762)) (put w 5 x)
      else .tail (address (start+760)) (put w 5 x)
  forward : ∀ op w, runSegment code op 2 (start+760) w =
    .tail (address (start+763)) (put w 14 (op.minus (w 5) (w 14)))
  reverse : ∀ op w, runSegment code op 1 (start+762) w =
    .tail (address (start+763)) (put w 14 (op.minus (w 14) (w 5)))
  choose : ∀ op w, runSegment code op 2 (start+763) w =
    let a := op.addWord (w 17) 0
    if a < w 14 then .tail (address (start+751)) (put w 17 a)
    else .tail (address (start+765)) (put w 17 a)
  retain : ∀ op w, runSegment code op 2 (start+765) w =
    .tail (address (start+751)) (put w 14 (op.plus (w 17) 0))
  update : ∀ op w, runSegment code op 3 (start+751) w =
    .tail (address (start+754))
      (put (put (put w 13 (op.plus (w 13) 1)) 16 (op.plus (w 16) 1)) 17 (op.plus (w 14) 0))

structure Code (code : List Insn) (start : Nat) : Prop where
  control : Control code start
  arithmetic : Arithmetic code start
  distance : ∀ square, Distance code start square
  maximum : Maximum code start

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
