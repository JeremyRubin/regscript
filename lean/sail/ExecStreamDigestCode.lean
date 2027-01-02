import WalkExtendedStreamCode

/-! The implicit IV uses the installed digest function. Framing builds one length and one data span for each element. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

noncomputable section

open Verifier

def tableRegs (w : Registers) (x0 x1 : Nat) :=
  put (put w 10 x0) 14 x1

def framingRegs (op : Alu) (w : Registers) :=
  let y0 := op.mask (w 15) 1
  put w 15 y0

def setupRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 2) 1248
  let y1 := op.plus (w 2) 200
  let y2 := op.plus (w 2) 2047
  let y3 := op.plus y2 1241
  let y4 := op.plus y3 (w 11)
  let y5 := op.plus 0 8
  let w := put (put (put w 12 y0) 13 y1) 15 y2
  put (put (put w 15 y3) 11 y4) 16 y5

def pairRegs (op : Alu) (w : Registers) (x0 x1 : Nat) :=
  let y2 := op.right x0 8
  let y3 := op.right x0 16
  let y4 := op.right x0 24
  let y5 := op.right x0 32
  let y6 := op.right x0 40
  let y11 := op.right x0 48
  let y16 := op.right x0 56
  let y21 := op.plus (w 15) 8
  let y22 := op.plus (w 12) 32
  let y23 := op.plus (w 13) 16
  let w := put (put (put w 17 x0) 5 x1) 6 y2
  let w := put (put (put w 7 y3) 28 y4) 29 y5
  let w := put (put (put w 30 y6) 6 y11) 17 y16
  put (put (put w 15 y21) 12 y22) 13 y23

def framedRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.left (w 18) 1
  let y2 := op.plus (w 2) 1240
  let y3 := op.plus (w 2) 17
  let w := put (put (put w 10 x0) 12 y1) 11 y2
  put w 13 y3

def plainRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.plus (w 2) 192
  let y2 := op.plus (w 2) 17
  let y3 := op.plus (w 18) 0
  let w := put (put (put w 10 x0) 11 y1) 13 y2
  put w 12 y3

def sizeRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus 0 32
  put w 13 y0

structure DigestCode (code : List Insn) (start : Nat) : Prop where
  table : ∀ op w, runSegment code op 3 (start+439) w =
    .read 8 (op.plus (w 8) 8) fun x0 =>
    .read 8 (op.plus x0 40) fun x1 =>
    let t := tableRegs w x0 x1
    if x1 = 0 then .tail (address (start+517)) t else .tail (address (start+442)) t
  framing : ∀ op w, runSegment code op 2 (start+442) w =
    let t := framingRegs op w
    if (op.mask (w 15) 1) = 0 then .tail (address (start+534)) t else .tail (address (start+444)) t
  empty : ∀ w, runSegment code rv 1 (start+444) w =
    if (w 18) = 0 then .tail (address (start+476)) w else .tail (address (start+445)) w
  setup : ∀ op w, runSegment code op 6 (start+445) w =
    .tail (address (start+451)) (setupRegs op w)
  pair : ∀ op w, runSegment code op 25 (start+451) w =
    .read 8 (op.plus (w 13) 0) fun x0 =>
    .read 8 (op.plus (w 13) (2^64-8)) fun x1 =>
    .write 1 (op.plus (w 15) 0) (op.byte x0) <|
    .write 1 (op.plus (w 15) 1) (op.byte (op.right x0 8)) <|
    .write 1 (op.plus (w 15) 2) (op.byte (op.right x0 16)) <|
    .write 1 (op.plus (w 15) 3) (op.byte (op.right x0 24)) <|
    .write 8 (op.plus (w 12) (2^64-8)) (w 15) <|
    .write 8 (op.plus (w 12) 0) (w 16) <|
    .write 8 (op.plus (w 12) 8) x1 <|
    .write 8 (op.plus (w 12) 16) x0 <|
    .write 1 (op.plus (w 15) 4) (op.byte (op.right x0 32)) <|
    .write 1 (op.plus (w 15) 5) (op.byte (op.right x0 40)) <|
    .write 1 (op.plus (w 15) 6) (op.byte (op.right x0 48)) <|
    .write 1 (op.plus (w 15) 7) (op.byte (op.right x0 56)) <|
    let t := pairRegs op w x0 x1
    if (op.plus (w 15) 8) ≠ (w 11) then .tail (address (start+451)) t else .tail (address (start+476)) t
  framed : ∀ op w, runSegment code op 5 (start+476) w =
    .read 8 (op.plus (w 10) 0) fun x0 =>
    .tail (address (start+538)) (framedRegs op w x0)
  plain : ∀ op w, runSegment code op 4 (start+534) w =
    .read 8 (op.plus (w 10) 0) fun x0 =>
    .tail (address (start+538)) (plainRegs op w x0)
  invoke : ∀ op w, runSegment code op 1 (start+538) w =
    dispatch code.length (jalrTarget (w 14) 0)
      (put w 1 (address (start+539))) (runSegment code op 0)
  result : ∀ w, runSegment code rv 1 (start+539) w =
    if (w 10) = 0 then .tail (address (start+518)) w else .tail (address (start+540)) w
  size : ∀ op w, runSegment code op 2 (start+540) w =
    .tail (address (start+503)) (sizeRegs op w)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
