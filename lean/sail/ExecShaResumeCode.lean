import ExecHashFrame

/-! The continuation helper decodes the saved state, feeds the optional
  length fields and parts, then writes a digest or a resumable state. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

open Verifier

def slots : List (Nat × Nat) :=
  [(1, 280), (8, 272), (9, 264), (18, 256), (19, 248), (20, 240),
    (21, 232), (22, 224), (23, 216), (24, 208), (25, 200), (26, 192), (27, 184)]

def lengthRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 13) 0
  let y1 := op.plus 0 40
  put (put w 9 y0) 13 y1

def prepareRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 10) 0
  let y6 := op.plus (w 2) 88
  let y7 := op.plus 0 80
  let y8 := op.plus 0 0
  let w := put (put (put w 18 y0) 10 y6) 12 y7
  put w 11 y8

def stateLowRegs (w : Registers) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Nat) :=
  let w := put (put (put w 31 x0) 23 x1) 10 x2
  let w := put (put (put w 10 x3) 20 x4) 21 x5
  let w := put (put (put w 13 x6) 10 x7) 10 x8
  let w := put (put (put w 11 x9) 15 x10) 14 x11
  let w := put (put (put w 29 x12) 30 x13) 17 x14
  put w 16 x15

def stateHighRegs (op : Alu) (w : Registers) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Nat) :=
  let y11 := op.left (w 31) 16
  let y12 := op.left (w 23) 8
  let y13 := op.left (w 20) 16
  let y14 := op.left (w 21) 8
  let y15 := op.left (w 10) 16
  let y16 := op.left (w 11) 8
  let y17 := op.join y11 y12
  let y18 := op.join y13 y14
  let y19 := op.join y15 y16
  let w := put (put (put w 24 x0) 25 x1) 26 x2
  let w := put (put (put w 27 x3) 1 x4) 7 x5
  let w := put (put (put w 5 x6) 22 x7) 19 x8
  let w := put (put (put w 28 x9) 6 x10) 31 y11
  let w := put (put (put w 23 y12) 20 y13) 21 y14
  let w := put (put (put w 10 y15) 11 y16) 23 y17
  put (put w 31 y18) 20 y19

def countLowRegs (op : Alu) (w : Registers) (x0 x1 x2 x3 : Nat) :=
  let y4 := op.left (w 24) 8
  let y5 := op.left (w 25) 16
  let y6 := op.left (w 29) 16
  let y7 := op.left (w 30) 8
  let y8 := op.left (w 26) 24
  let y9 := op.left (w 27) 16
  let y10 := op.left (w 1) 8
  let y11 := op.left x0 32
  let y12 := op.join y4 y5
  let y13 := op.join y6 y7
  let y14 := op.join y9 y10
  let y15 := op.join y8 y11
  let w := put (put (put w 10 x0) 11 x1) 21 x2
  let w := put (put (put w 8 x3) 24 y4) 25 y5
  let w := put (put (put w 29 y6) 30 y7) 26 y8
  let w := put (put (put w 27 y9) 1 y10) 10 y11
  let w := put (put (put w 24 y12) 29 y13) 30 y14
  put w 25 y15

def countHighRegs (op : Alu) (w : Registers) (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :=
  let y4 := op.left (w 22) 16
  let y5 := op.left (w 19) 8
  let y6 := op.left (w 11) 40
  let y7 := op.left x0 16
  let y8 := op.left x1 8
  let y9 := op.left (w 21) 48
  let y10 := op.join y4 y5
  let y11 := op.join y7 y8
  let y12 := op.join y6 y9
  let y17 := op.left x4 16
  let y18 := op.left x5 8
  let y19 := op.join y17 y18
  let w := put (put (put w 10 x0) 26 x1) 27 x2
  let w := put (put (put w 1 x3) 22 y4) 19 y5
  let w := put (put (put w 11 y6) 10 y7) 26 y8
  let w := put (put (put w 21 y9) 19 y10) 22 y11
  let w := put (put (put w 11 y12) 10 x4) 21 x5
  let w := put (put (put w 26 x6) 12 x7) 10 y17
  put (put w 21 y18) 21 y19

def assembleRegs (op : Alu) (w : Registers) (x0 x1 : Nat) :=
  let y1 := op.join (w 23) x0
  let y3 := op.join (w 31) (w 13)
  let y4 := op.join (w 20) (w 15)
  let y5 := op.join (w 29) (w 17)
  let y6 := op.join (w 30) (w 7)
  let y7 := op.join (w 24) (w 25)
  let y8 := op.join (w 19) (w 28)
  let y9 := op.join (w 22) (w 27)
  let y10 := op.join (w 21) (w 26)
  let y11 := op.left (w 8) 56
  let y12 := op.join (w 11) y11
  let y13 := op.join y7 y12
  let y14 := op.left y1 8
  let w := put (put (put w 10 x0) 23 y1) 10 x1
  let w := put (put (put w 13 y3) 15 y4) 17 y5
  let w := put (put (put w 7 y6) 29 y7) 28 y8
  let w := put (put (put w 30 y9) 31 y10) 8 y11
  put (put (put w 11 y12) 11 y13) 23 y14

def joinRegs (op : Alu) (w : Registers) (x0 x1 : Nat) :=
  let y1 := op.join (w 23) x0
  let y2 := op.left (w 13) 8
  let y4 := op.join y2 x1
  let y5 := op.left (w 15) 8
  let y6 := op.join y5 (w 14)
  let y7 := op.left (w 17) 8
  let y8 := op.join y7 (w 16)
  let y9 := op.left (w 7) 8
  let y10 := op.join y9 (w 5)
  let y11 := op.left (w 28) 8
  let y12 := op.join y11 (w 6)
  let y13 := op.left (w 30) 8
  let y14 := op.join y13 (w 1)
  let y15 := op.left (w 31) 8
  let y16 := op.join y15 (w 12)
  let w := put (put (put w 29 x0) 29 y1) 13 y2
  let w := put (put (put w 8 x1) 13 y4) 15 y5
  let w := put (put (put w 14 y6) 17 y7) 15 y8
  let w := put (put (put w 7 y9) 16 y10) 28 y11
  let w := put (put (put w 17 y12) 30 y13) 5 y14
  put (put w 31 y15) 12 y16

def stateRegs (op : Alu) (w : Registers) :=
  let y4 := op.join (w 11) (w 10)
  let y5 := op.right (w 11) 61
  put (put w 13 y4) 11 y5

def sizeRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.mask (w 10) 63
  let y1 := op.plus y0 40
  put (put (put w 10 y0) 11 y1) 10 x0

def pendingRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 2) 104
  let y1 := op.plus (w 18) 40
  let y2 := op.plus (w 10) (2^64-40)
  let y3 := op.plus y0 0
  let w := put (put (put w 19 y0) 11 y1) 12 y2
  put w 10 y3

def partsRegs (w : Registers) (x0 : Nat) :=
  put w 8 x0

def tableRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.plus 0 (2^64-57)
  let y2 := op.plus x0 8
  let y3 := op.right y0 3
  let y4 := op.plus 0 9
  let w := put (put (put w 10 y0) 22 x0) 22 y2
  put (put w 18 y3) 20 y4

def roomRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.minus (w 18) x0
  let y2 := op.plus y1 8
  put (put (put w 10 x0) 21 y1) 10 y2

def frameRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.right x0 8
  let y2 := op.right x0 16
  let y3 := op.right x0 24
  let y4 := op.right x0 32
  let y5 := op.right x0 40
  let y10 := op.right x0 48
  let y11 := op.right x0 56
  let y16 := op.plus (w 2) 72
  let y17 := op.plus (w 2) 176
  let y18 := op.plus 0 8
  let w := put (put (put w 10 x0) 11 y1) 12 y2
  let w := put (put (put w 13 y3) 14 y4) 15 y5
  let w := put (put (put w 11 y10) 10 y11) 10 y16
  put (put w 11 y17) 12 y18

def rawRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 10) 0
  put w 21 y0

def partSpaceRegs (w : Registers) (x0 : Nat) :=
  put w 12 x0

def inputRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.plus (w 2) 72
  put (put w 11 x0) 10 y1

def nextRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 9) (2^64-1)
  let y1 := op.plus (w 22) 16
  put (put w 9 y0) 22 y1

def modeRegs (w : Registers) (x0 : Nat) :=
  put w 10 x0

def paddingRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.plus 0 55
  let y2 := op.left x0 3
  let y3 := op.subWord y1 x0
  let y4 := op.mask y3 63
  let y5 := op.plus y4 1
  let y7 := op.plus 0x1d000 (2^64-1168)
  let y8 := op.plus (w 2) 72
  let y9 := op.plus (w 2) 72
  let w := put (put (put w 9 x0) 10 y1) 18 y2
  let w := put (put (put w 10 y3) 12 y4) 12 y5
  let w := put (put (put w 11 0x1d000) 11 y7) 10 y8
  put w 8 y9

def bitsRegs (op : Alu) (w : Registers) :=
  let y0 := op.right (w 9) 5
  let y1 := op.right (w 9) 13
  let y2 := op.right (w 9) 21
  let y3 := op.right (w 9) 29
  let y4 := op.right (w 9) 37
  let y9 := op.right (w 9) 45
  let y10 := op.right (w 9) 53
  let y15 := op.plus (w 2) 72
  let y16 := op.plus (w 2) 176
  let y17 := op.plus 0 8
  let w := put (put (put w 10 y0) 11 y1) 12 y2
  let w := put (put (put w 13 y3) 14 y4) 10 y9
  let w := put (put (put w 9 y10) 10 y15) 11 y16
  put w 12 y17

def digestRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.plus 0 0
  let y1 := op.plus 0 0
  let y2 := op.plus 0 32
  let w := put (put (put w 10 y0) 11 y1) 12 y2
  put w 13 x0

def digestByteRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.mask (w 11) (2^64-4)
  let y1 := op.plus (w 8) y0
  let y2 := op.signed 32 x0
  let y3 := op.xor (w 10) (2^64-1)
  let y4 := op.mask y3 24
  let y5 := op.shift y2 y4
  let y6 := op.plus (w 13) (w 11)
  let y7 := op.plus (w 11) 1
  let y9 := op.plus (w 10) 8
  let w := put (put (put w 14 y0) 14 y1) 14 y2
  let w := put (put (put w 15 y3) 15 y4) 14 y5
  put (put (put w 15 y6) 11 y7) 10 y9

def doneRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus 0 32
  put w 10 y0

def failedRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus 0 0
  put w 10 y0

def saveRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.plus 0 0
  let y1 := op.plus 0 0
  let y2 := op.plus (w 2) 72
  let y3 := op.plus 0 32
  let w := put (put (put w 11 y0) 12 y1) 13 y2
  put (put w 14 y3) 10 x0

def stateByteRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.mask (w 12) (2^64-4)
  let y1 := op.plus (w 13) y0
  let y2 := op.signed 32 x0
  let y3 := op.xor (w 11) (2^64-1)
  let y4 := op.mask y3 24
  let y5 := op.shift y2 y4
  let y6 := op.plus (w 10) (w 12)
  let y7 := op.plus (w 12) 1
  let y9 := op.plus (w 11) 8
  let w := put (put (put w 15 y0) 15 y1) 15 y2
  let w := put (put (put w 16 y3) 16 y4) 15 y5
  put (put (put w 16 y6) 12 y7) 11 y9

def storeCountRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.right x0 8
  let y2 := op.right x0 16
  let y3 := op.right x0 24
  let y4 := op.right x0 32
  let y5 := op.right x0 40
  let y6 := op.right x0 48
  let y11 := op.right x0 56
  let y16 := op.plus (w 10) 40
  let y17 := op.mask x0 63
  let y18 := op.plus (w 19) 0
  let w := put (put (put w 11 x0) 12 y1) 13 y2
  let w := put (put (put w 14 y3) 15 y4) 16 y5
  let w := put (put (put w 17 y6) 12 y11) 10 y16
  put (put w 12 y17) 11 y18

def resultRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.mask x0 63
  let y2 := op.plus y1 40
  put (put (put w 10 x0) 10 y1) 10 y2

structure Code (code : List Insn) (start update : Nat) : Prop where
  push : ∀ op w, runSegment code op 14 start w =
    let f := op.plus (w 2) (2^64-288)
    Spill.save op w f (.tail (address (start+14)) (put w 2 f)) slots
  length : ∀ op w, runSegment code op 3 (start+14) w =
    let t := lengthRegs op w
    if (w 11) < (op.plus 0 40) then .tail (address (start+252)) t else .tail (address (start+17)) t
  prepare : ∀ op w, runSegment code op 9 (start+17) w =
    (.write 8 (op.plus (w 2) 32) (w 15) <|
    .write 8 (op.plus (w 2) 40) (w 11) <|
    .write 8 (op.plus (w 2) 24) (w 12) <|
    .write 8 (op.plus (w 2) 16) (w 14) <|
    .write 8 (op.plus (w 2) 8) (w 16) <|
    .tail (address (start+26)) (prepareRegs op w))
  clear : Replay.callTarget code (start+26) = some (address 49153)
  stateLow : ∀ op w, runSegment code op 19 (start+28) w =
    .read 1 (op.plus (w 18) 0) fun x0 =>
    .read 1 (op.plus (w 18) 1) fun x1 =>
    .read 1 (op.plus (w 18) 2) fun x2 =>
    .write 8 (op.plus (w 2) 48) x2 <|
    .read 1 (op.plus (w 18) 3) fun x3 =>
    .write 8 (op.plus (w 2) 64) x3 <|
    .read 1 (op.plus (w 18) 4) fun x4 =>
    .read 1 (op.plus (w 18) 5) fun x5 =>
    .read 1 (op.plus (w 18) 6) fun x6 =>
    .read 1 (op.plus (w 18) 7) fun x7 =>
    .write 8 (op.plus (w 2) 56) x7 <|
    .read 1 (op.plus (w 18) 8) fun x8 =>
    .read 1 (op.plus (w 18) 9) fun x9 =>
    .read 1 (op.plus (w 18) 10) fun x10 =>
    .read 1 (op.plus (w 18) 11) fun x11 =>
    .read 1 (op.plus (w 18) 12) fun x12 =>
    .read 1 (op.plus (w 18) 13) fun x13 =>
    .read 1 (op.plus (w 18) 14) fun x14 =>
    .read 1 (op.plus (w 18) 15) fun x15 =>
    .tail (address (start+47)) (stateLowRegs w x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15)
  stateHigh : ∀ op w, runSegment code op 20 (start+47) w =
    .read 1 (op.plus (w 18) 33) fun x0 =>
    .read 1 (op.plus (w 18) 34) fun x1 =>
    .read 1 (op.plus (w 18) 35) fun x2 =>
    .read 1 (op.plus (w 18) 16) fun x3 =>
    .read 1 (op.plus (w 18) 17) fun x4 =>
    .read 1 (op.plus (w 18) 18) fun x5 =>
    .read 1 (op.plus (w 18) 19) fun x6 =>
    .read 1 (op.plus (w 18) 20) fun x7 =>
    .read 1 (op.plus (w 18) 21) fun x8 =>
    .read 1 (op.plus (w 18) 22) fun x9 =>
    .read 1 (op.plus (w 18) 23) fun x10 =>
    .tail (address (start+67)) (stateHighRegs op w x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10)
  countLow : ∀ op w, runSegment code op 16 (start+67) w =
    .read 1 (op.plus (w 18) 36) fun x0 =>
    .read 1 (op.plus (w 18) 37) fun x1 =>
    .read 1 (op.plus (w 18) 38) fun x2 =>
    .read 1 (op.plus (w 18) 39) fun x3 =>
    .tail (address (start+83)) (countLowRegs op w x0 x1 x2 x3)
  countHigh : ∀ op w, runSegment code op 20 (start+83) w =
    .read 1 (op.plus (w 18) 24) fun x0 =>
    .read 1 (op.plus (w 18) 25) fun x1 =>
    .read 1 (op.plus (w 18) 26) fun x2 =>
    .read 1 (op.plus (w 18) 27) fun x3 =>
    .read 1 (op.plus (w 18) 28) fun x4 =>
    .read 1 (op.plus (w 18) 29) fun x5 =>
    .read 1 (op.plus (w 18) 30) fun x6 =>
    .read 1 (op.plus (w 18) 31) fun x7 =>
    .tail (address (start+103)) (countHighRegs op w x0 x1 x2 x3 x4 x5 x6 x7)
  assemble : ∀ op w, runSegment code op 15 (start+103) w =
    .read 8 (op.plus (w 2) 48) fun x0 =>
    .read 1 (op.plus (w 18) 32) fun x1 =>
    .tail (address (start+118)) (assembleRegs op w x0 x1)
  join : ∀ op w, runSegment code op 17 (start+118) w =
    .read 8 (op.plus (w 2) 64) fun x0 =>
    .read 8 (op.plus (w 2) 56) fun x1 =>
    .tail (address (start+135)) (joinRegs op w x0 x1)
  state : ∀ op w, runSegment code op 12 (start+135) w =
    (.write 4 (op.plus (w 2) 72) (op.low (w 29)) <|
    .write 4 (op.plus (w 2) 76) (op.low (w 13)) <|
    .write 4 (op.plus (w 2) 80) (op.low (w 14)) <|
    .write 4 (op.plus (w 2) 84) (op.low (w 15)) <|
    .write 4 (op.plus (w 2) 88) (op.low (w 16)) <|
    .write 4 (op.plus (w 2) 92) (op.low (w 17)) <|
    .write 4 (op.plus (w 2) 96) (op.low (w 5)) <|
    .write 4 (op.plus (w 2) 100) (op.low (w 12)) <|
    .write 8 (op.plus (w 2) 168) (op.join (w 11) (w 10)) <|
    let t := stateRegs op w
    if (op.right (w 11) 61) ≠ 0 then .tail (address (start+252)) t else .tail (address (start+147)) t)
  size : ∀ op w, runSegment code op 4 (start+147) w =
    .read 8 (op.plus (w 2) 40) fun x0 =>
    let t := sizeRegs op w x0
    if x0 ≠ (op.plus (op.mask (w 10) 63) 40) then .tail (address (start+252)) t else .tail (address (start+151)) t
  pending : ∀ op w, runSegment code op 4 (start+151) w =
    .tail (address (start+155)) (pendingRegs op w)
  copyPending : Replay.callTarget code (start+155) = some (address 49152)
  parts : ∀ op w, runSegment code op 2 (start+157) w =
    .read 8 (op.plus (w 2) 32) fun x0 =>
    let t := partsRegs w x0
    if (w 9) = 0 then .tail (address (start+201)) t else .tail (address (start+159)) t
  table : ∀ op w, runSegment code op 5 (start+159) w =
    .read 8 (op.plus (w 2) 24) fun x0 =>
    .tail (address (start+164)) (tableRegs op w x0)
  room : ∀ op w, runSegment code op 4 (start+164) w =
    .read 8 (op.plus (w 2) 168) fun x0 =>
    let t := roomRegs op w x0
    if (w 8) = 0 then .tail (address (start+191)) t else .tail (address (start+168)) t
  frameSpace : ∀ w, runSegment code rv 1 (start+168) w =
    if (w 10) < (w 20) then .tail (address (start+252)) w else .tail (address (start+169)) w
  frame : ∀ op w, runSegment code op 19 (start+169) w =
    .read 8 (op.plus (w 22) 0) fun x0 =>
    .write 1 (op.plus (w 2) 176) (op.byte x0) <|
    .write 1 (op.plus (w 2) 177) (op.byte (op.right x0 8)) <|
    .write 1 (op.plus (w 2) 178) (op.byte (op.right x0 16)) <|
    .write 1 (op.plus (w 2) 179) (op.byte (op.right x0 24)) <|
    .write 1 (op.plus (w 2) 180) (op.byte (op.right x0 32)) <|
    .write 1 (op.plus (w 2) 181) (op.byte (op.right x0 40)) <|
    .write 1 (op.plus (w 2) 182) (op.byte (op.right x0 48)) <|
    .write 1 (op.plus (w 2) 183) (op.byte (op.right x0 56)) <|
    .tail (address (start+188)) (frameRegs op w x0)
  frameUpdate : Replay.callTarget code (start+188) = some (address update)
  framed : ∀ w, runSegment code rv 1 (start+190) w =
    .tail (address (start+192)) w
  raw : ∀ op w, runSegment code op 1 (start+191) w =
    .tail (address (start+192)) (rawRegs op w)
  partSpace : ∀ op w, runSegment code op 2 (start+192) w =
    .read 8 (op.plus (w 22) 0) fun x0 =>
    let t := partSpaceRegs w x0
    if x0 ≥ (w 21) then .tail (address (start+252)) t else .tail (address (start+194)) t
  input : ∀ op w, runSegment code op 2 (start+194) w =
    .read 8 (op.plus (w 22) (2^64-8)) fun x0 =>
    .tail (address (start+196)) (inputRegs op w x0)
  inputUpdate : Replay.callTarget code (start+196) = some (address update)
  next : ∀ op w, runSegment code op 3 (start+198) w =
    let t := nextRegs op w
    if (op.plus (w 9) (2^64-1)) ≠ 0 then .tail (address (start+164)) t else .tail (address (start+201)) t
  mode : ∀ op w, runSegment code op 2 (start+201) w =
    .read 8 (op.plus (w 2) 16) fun x0 =>
    let t := modeRegs w x0
    if x0 = 0 then .tail (address (start+268)) t else .tail (address (start+203)) t
  padding : ∀ op w, runSegment code op 10 (start+203) w =
    .read 8 (op.plus (w 2) 168) fun x0 =>
    .tail (address (start+213)) (paddingRegs op w x0)
  padUpdate : Replay.callTarget code (start+213) = some (address update)
  bits : ∀ op w, runSegment code op 18 (start+215) w =
    (.write 1 (op.plus (w 2) 180) (op.byte (op.right (w 9) 21)) <|
    .write 1 (op.plus (w 2) 181) (op.byte (op.right (w 9) 13)) <|
    .write 1 (op.plus (w 2) 182) (op.byte (op.right (w 9) 5)) <|
    .write 1 (op.plus (w 2) 183) (op.byte (w 18)) <|
    .write 1 (op.plus (w 2) 176) (op.byte (op.right (w 9) 53)) <|
    .write 1 (op.plus (w 2) 177) (op.byte (op.right (w 9) 45)) <|
    .write 1 (op.plus (w 2) 178) (op.byte (op.right (w 9) 37)) <|
    .write 1 (op.plus (w 2) 179) (op.byte (op.right (w 9) 29)) <|
    .tail (address (start+233)) (bitsRegs op w))
  lengthUpdate : Replay.callTarget code (start+233) = some (address update)
  digest : ∀ op w, runSegment code op 4 (start+235) w =
    .read 8 (op.plus (w 2) 8) fun x0 =>
    .tail (address (start+239)) (digestRegs op w x0)
  digestByte : ∀ op w, runSegment code op 11 (start+239) w =
    .read 4 (op.plus (op.plus (w 8) (op.mask (w 11) (2^64-4))) 0) fun x0 =>
    .write 1 (op.plus (op.plus (w 13) (w 11)) 0) (op.byte (op.shift (op.signed 32 x0) (op.mask (op.xor (w 10) (2^64-1)) 24))) <|
    let t := digestByteRegs op w x0
    if (op.plus (w 11) 1) ≠ (w 12) then .tail (address (start+239)) t else .tail (address (start+250)) t
  done : ∀ op w, runSegment code op 2 (start+250) w =
    .tail (address (start+253)) (doneRegs op w)
  failed : ∀ op w, runSegment code op 1 (start+252) w =
    .tail (address (start+253)) (failedRegs op w)
  pop : Link.Epilogue code (start+253) 288 slots
  save : ∀ op w, runSegment code op 5 (start+268) w =
    .read 8 (op.plus (w 2) 8) fun x0 =>
    .tail (address (start+273)) (saveRegs op w x0)
  stateByte : ∀ op w, runSegment code op 11 (start+273) w =
    .read 4 (op.plus (op.plus (w 13) (op.mask (w 12) (2^64-4))) 0) fun x0 =>
    .write 1 (op.plus (op.plus (w 10) (w 12)) 0) (op.byte (op.shift (op.signed 32 x0) (op.mask (op.xor (w 11) (2^64-1)) 24))) <|
    let t := stateByteRegs op w x0
    if (op.plus (w 12) 1) ≠ (w 14) then .tail (address (start+273)) t else .tail (address (start+284)) t
  storeCount : ∀ op w, runSegment code op 19 (start+284) w =
    .read 8 (op.plus (w 2) 168) fun x0 =>
    .write 1 (op.plus (w 10) 32) (op.byte x0) <|
    .write 1 (op.plus (w 10) 33) (op.byte (op.right x0 8)) <|
    .write 1 (op.plus (w 10) 34) (op.byte (op.right x0 16)) <|
    .write 1 (op.plus (w 10) 35) (op.byte (op.right x0 24)) <|
    .write 1 (op.plus (w 10) 36) (op.byte (op.right x0 32)) <|
    .write 1 (op.plus (w 10) 37) (op.byte (op.right x0 40)) <|
    .write 1 (op.plus (w 10) 38) (op.byte (op.right x0 48)) <|
    .write 1 (op.plus (w 10) 39) (op.byte (op.right x0 56)) <|
    .tail (address (start+303)) (storeCountRegs op w x0)
  writePending : Replay.callTarget code (start+303) = some (address 49152)
  result : ∀ op w, runSegment code op 4 (start+305) w =
    .read 8 (op.plus (w 2) 168) fun x0 =>
    .tail (address (start+253)) (resultRegs op w x0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
