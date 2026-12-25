import ExecProductReadCode

/-! Each pair of operands swaps a0 and a1 for the selector
  and length. The last addend jumps over the product epilogue
  before joining its byte loop. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Operand.tagReg (arg : Operand) := if arg.reg = 10 then 10 else 11
def Operand.lenReg (arg : Operand) := if arg.reg = 10 then 11 else 10
def Operand.ptrReg (arg : Operand) := if arg.reg = 10 then 12 else 11
def Operand.tmpReg (arg : Operand) := if arg.reg = 10 then 13 else 12

namespace NumberCode

def tagged (arg : Operand) (w : Registers) (sel : Nat) :=
  put (put w arg.tagReg sel) arg.lenReg 15

def sized (arg : Operand) (w : Registers) (len : Nat) :=
  put (put w arg.tagReg len) arg.lenReg 8

def loaded (arg : Operand) (op : Alu) (w : Registers) (len : Nat) :=
  let hi := op.left (w arg.tagReg) 56
  let t := put (put w 12 hi) arg.lenReg len
  put (put t 12 (srai hi 56)) 13 (op.plus 0 64)

def masked (arg : Operand) (w : Registers) :=
  put (put (put w arg.ptrReg (rv.mask (w arg.tagReg) 240)) arg.tmpReg 32) arg.reg 0

def start (arg : Operand) (op : Alu) (w : Registers) (p : Nat) :=
  put (put (put w arg.reg (op.plus 0 0)) arg.ptrReg p) arg.lenReg (op.plus p (w arg.lenReg))

def advance (arg : Operand) (op : Alu) (w : Registers) (b : Nat) :=
  let hi := op.left (w arg.reg) 8
  let t := put (put w arg.tmpReg b) arg.reg hi
  put (put t arg.ptrReg (op.plus (w arg.ptrReg) 1)) arg.reg (op.join hi b)

end NumberCode

open NumberCode in
structure NumberCode (code : List Insn) (product : Nat) (arg : Operand) : Prop where
  tag : ∀ w, runSegment code rv 3 (product+arg.start+11) w =
    .read 1 (rv.plus (w 2) 39) fun sel =>
      let t := tagged arg w sel
      if sel ≥ 15 then .tail (address (product+arg.start+18)) t
      else .tail (address (product+arg.start+14)) t
  width : ∀ w, runSegment code rv 3 (product+arg.start+14) w =
    .read 8 (rv.plus (w 2) 24) fun len =>
      let t := sized arg w len
      if arg = .add2 then
        if len ≠ 8 then .tail (address (product+199)) t
        else .tail (address (product+arg.start+17)) t
      else if len = 8 then .tail (address (product+(arg.done-8))) t
      else .tail (address (product+arg.start+17)) t
  direct : ∀ w, runSegment code rv 1 (product+arg.start+17) w =
    .tail (address (if arg = .add2 then product+(arg.done-8) else product+199)) w
  bank : ∀ op w, runSegment code op 5 (product+arg.start+18) w =
    .read 8 (op.plus (w 2) 24) fun len =>
      let t := loaded arg op w len
      if op.signedKey (t 12) < op.signedKey (t 13) then .tail (address (product+(arg.done-13))) t
      else .tail (address (product+arg.start+23)) t
  check : ∀ w, runSegment code rv 2 (product+arg.start+23) w =
    let t := put w 12 8
    if arg = .add2 then
      if w arg.lenReg = 8 then .tail (address (product+(arg.done-13))) t
      else .tail (address (product+199)) t
    else if w arg.lenReg ≠ 8 then .tail (address (product+199)) t
    else .tail (address (product+(arg.done-13))) t
  zero : ∀ w, runSegment code rv 4 (product+(arg.done-13)) w =
    let t := masked arg w
    if rv.mask (w arg.tagReg) 240 = 32 then .tail (address (product+arg.done)) t
    else .tail (address (product+(arg.done-9))) t
  empty : ∀ w, runSegment code rv 1 (product+(arg.done-9)) w =
    if w arg.lenReg = 0 then .tail (address (product+arg.done)) w
    else .tail (address (product+(arg.done-8))) w
  init : ∀ op w, runSegment code op 3 (product+(arg.done-8)) w =
    .read 8 (op.plus (w 2) 16) fun p =>
      .tail (address (product+(arg.done-5))) (start arg op w p)
  byte : ∀ op w, runSegment code op 5 (product+(arg.done-5)) w =
    .read 1 (op.plus (w arg.ptrReg) 0) fun b =>
      let t := advance arg op w b
      if t arg.ptrReg ≠ w arg.lenReg then .tail (address (product+(arg.done-5))) t
      else .tail (address (product+arg.done)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
