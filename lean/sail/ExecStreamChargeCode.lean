import WalkExtendedStreamCode

/-! Accumulate the vector lengths and charge all parts and compression blocks. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

noncomputable section

open Verifier

def beginSumRegs (op : Alu) (w : Registers) (x0 x1 x2 : Nat) :=
  let y3 := op.left x0 3
  let y4 := op.minus 0 x1
  let y5 := op.mask y4 y3
  let y6 := op.plus x2 y5
  let y7 := op.plus y6 (2^64-40)
  let w := put (put (put w 18 x0) 10 x1) 19 x2
  let w := put (put (put w 11 y3) 10 y4) 10 y5
  put (put w 10 y6) 10 y7

def boundRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 2) 200
  let y1 := op.left (w 18) 4
  let y2 := op.plus y0 y1
  put (put (put w 12 y0) 13 y1) 13 y2

def nextLengthRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.plus (w 12) 16
  let y2 := op.plus x0 (w 10)
  put (put (put w 14 x0) 12 y1) 10 y2

def feeRegs (op : Alu) (w : Registers) (x0 x1 : Nat) :=
  let y0 := op.signed 8 x0
  let y1 := op.plus (w 18) 7
  let y2 := srai y0 63
  let y3 := op.mask y2 72
  let y4 := op.plus (w 10) y3
  let y6 := op.right y4 6
  let y7 := op.right y1 3
  let y8 := op.plus y6 y7
  let w := put (put (put w 22 y0) 12 y1) 13 y2
  let w := put (put (put w 13 y3) 13 y4) 10 x1
  put (put (put w 23 y6) 12 y7) 12 y8

def debitRegs (op : Alu) (w : Registers) (x0 x1 x2 x3 x4 : Nat) :=
  let y0 := op.signed 32 x0
  let y2 := op.subWord (w 10) (w 12)
  let y3 := op.plus y0 (w 12)
  let y9 := op.right x2 24
  let y10 := op.mask x2 128
  let w := put (put (put w 13 y0) 14 x1) 10 y2
  let w := put (put (put w 12 y3) 12 x2) 13 x3
  put (put (put w 10 x4) 15 y9) 14 y10

def modeRegs (op : Alu) (w : Registers) :=
  let y0 := op.mask (w 12) 255
  let y1 := op.plus 0 160
  put (put w 12 y0) 13 y1

structure ChargeCode (code : List Insn) (start : Nat) : Prop where
  beginSum : ∀ op w, runSegment code op 9 (start+286) w =
    .read 8 (op.plus (w 2) 120) fun x0 =>
    .read 1 (op.plus (w 2) 1239) fun x1 =>
    .read 8 (op.plus (w 2) 1224) fun x2 =>
    let t := beginSumRegs op w x0 x1 x2
    if x0 = 0 then .tail (address (start+302)) t else .tail (address (start+295)) t
  bound : ∀ op w, runSegment code op 3 (start+295) w =
    .tail (address (start+298)) (boundRegs op w)
  nextLength : ∀ op w, runSegment code op 4 (start+298) w =
    .read 8 (op.plus (w 12) 0) fun x0 =>
    let t := nextLengthRegs op w x0
    if (op.plus (w 12) 16) ≠ (w 13) then .tail (address (start+298)) t else .tail (address (start+302)) t
  fee : ∀ op w, runSegment code op 10 (start+302) w =
    .read 1 (op.plus (w 2) 1236) fun x0 =>
    .read 4 (op.plus (w 8) 20) fun x1 =>
    let t := feeRegs op w x0 x1
    if x1 < (op.plus (op.right (op.plus (w 10) (op.mask (srai (op.signed 8 x0) 63) 72)) 6) (op.right (op.plus (w 18) 7) 3)) then .tail (address (start+529)) t else .tail (address (start+312)) t
  debit : ∀ op w, runSegment code op 12 (start+312) w =
    .read 4 (op.plus (w 8) 16) fun x0 =>
    .read 8 (op.plus (w 8) 0) fun x1 =>
    .write 4 (op.plus (w 8) 16) (op.low (op.plus (op.signed 32 x0) (w 12))) <|
    .write 4 (op.plus (w 8) 20) (op.low (op.subWord (w 10) (w 12))) <|
    .read 4 (op.plus (w 2) 1236) fun x2 =>
    .read 8 (op.plus x1 0) fun x3 =>
    .read 8 (op.plus (w 2) 1216) fun x4 =>
    let t := debitRegs op w x0 x1 x2 x3 x4
    if x3 = 0 then .tail (address (start+452)) t else .tail (address (start+324)) t
  mode : ∀ op w, runSegment code op 3 (start+452) w =
    let t := modeRegs op w
    if (op.mask (w 12) 255) ≠ (op.plus 0 160) then .tail (address (start+499)) t else .tail (address (start+455)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
