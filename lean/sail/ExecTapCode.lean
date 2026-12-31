import ExecHashFrame

/-! The resident TAPBRANCH helper reads the node, bank and count. It
  sorts each pair, resumes SHA-256, then updates the deque and counters. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

open Verifier

def slots : List (Nat × Nat) :=
  [(1, 264), (8, 256), (9, 248), (18, 240), (19, 232), (20, 224),
    (21, 216), (22, 208), (23, 200), (24, 192), (25, 184), (26, 176), (27, 168)]

def setupRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 12) 0
  let y1 := op.plus (w 11) 0
  let y2 := op.plus (w 10) 0
  let y3 := op.plus (w 2) 152
  let w := put (put (put w 8 y0) 18 y1) 9 y2
  put w 12 y3

def readRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 10) 0
  let y1 := op.plus 0 0
  put (put w 11 y0) 10 y1

def sizeRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.plus 0 32
  put (put w 11 x0) 12 y1

def bankRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 2) 151
  let y1 := op.plus (w 18) 0
  put (put w 11 y0) 10 y1

def depthRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 2) 136
  let y1 := op.plus (w 9) 0
  let y2 := op.plus (w 18) 0
  put (put (put w 12 y0) 10 y1) 11 y2

def limitRegs (op : Alu) (w : Registers) (x0 x1 x2 : Nat) :=
  let y2 := op.signed 32 x2
  put (put (put w 22 x0) 10 x1) 11 y2

def widthRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.left (w 10) 3
  let y1 := op.left (w 10) 5
  let y2 := op.minus y1 y0
  let y3 := op.plus (w 22) y2
  let y4 := op.signed 32 x0
  let y5 := op.plus 0 32
  let w := put (put (put w 11 y0) 10 y1) 10 y2
  put (put (put w 22 y3) 10 y4) 11 y5

def strideRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.signed 32 x0
  let y1 := op.plus y0 (2^64-32)
  let y2 := op.ltU 0 y1
  let y3 := op.plus y2 (2^64-1)
  let y4 := op.mask y3 (w 22)
  let y5 := op.plus 0 0
  let w := put (put (put w 10 y0) 10 y1) 10 y2
  put (put (put w 10 y3) 20 y4) 10 y5

def levelsRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.plus 0 128
  put (put w 21 x0) 11 y1

def availableRegs (w : Registers) (x0 : Nat) :=
  put w 10 x0

def chargeRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.plus (w 21) 9
  let y2 := op.right y0 3
  let y3 := op.left (w 21) 2
  let y4 := op.plus y2 y3
  let y5 := op.plus y4 1
  let w := put (put (put w 11 y0) 12 x0) 11 y2
  put (put (put w 13 y3) 11 y4) 11 y5

def debitRegs (op : Alu) (w : Registers) (x0 x1 : Nat) :=
  let y0 := op.signed 32 x0
  let y1 := op.subWord (w 12) (w 11)
  let y2 := op.signed 32 x1
  let y3 := op.plus y0 (w 11)
  let w := put (put (put w 13 y0) 12 y1) 23 y2
  put w 11 y3

def firstRegs (op : Alu) (w : Registers) (x0 x1 x2 x3 : Nat) :=
  let y3 := op.plus (w 2) 16
  let y5 := op.plus x2 x1
  let y6 := op.left (w 23) 37
  let y7 := op.right y6 32
  let y8 := op.plus y5 y7
  let y9 := op.plus 0 32
  let y10 := op.plus 0 32
  let y11 := op.plus y8 0
  let w := put (put (put w 10 x0) 11 x1) 12 x2
  let w := put (put (put w 24 y3) 10 x3) 11 y5
  let w := put (put (put w 12 y6) 12 y7) 18 y8
  put (put (put w 12 y9) 19 y10) 11 y11

def firstLeftRegs (w : Registers) (x0 x1 : Nat) :=
  put (put w 10 x0) 11 x1

def identityRegs (w : Registers) (x0 : Nat) :=
  put w 12 x0

def firstRightRegs (w : Registers) (x0 x1 : Nat) :=
  put (put w 10 x0) 11 x1

def firstPairRegs (op : Alu) (w : Registers) :=
  let y1 := op.plus 0x1c000 (2^64-1596)
  let y2 := op.plus 0 1
  let y3 := op.plus 0 40
  let y4 := op.plus (w 2) 0
  let y5 := op.plus 0 2
  let y6 := op.plus 0 1
  let y7 := op.plus (w 2) 33
  let y8 := op.plus (w 2) 33
  let y9 := op.plus y1 0
  let y10 := op.plus 0 0
  let w := put (put (put w 18 0x1c000) 18 y1) 19 y2
  let w := put (put (put w 11 y3) 12 y4) 13 y5
  let w := put (put (put w 14 y6) 16 y7) 25 y8
  put (put w 10 y9) 15 y10

def firstSizeRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus 0 32
  put w 11 y0

def firstAdvanceRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.signed 32 x0
  let y3 := op.addWord (w 23) 1
  let y4 := op.xor y3 y0
  let y5 := op.ltU y4 1
  let y6 := op.plus y5 (2^64-1)
  let y7 := op.mask y6 y3
  let w := put (put (put w 10 y0) 23 y3) 10 y4
  put (put (put w 10 y5) 10 y6) 23 y7

def loopRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 21) (2^64-1)
  let y1 := op.plus (w 2) 33
  let y2 := op.plus 0 32
  put (put (put w 25 y0) 26 y1) 27 y2

def siblingRegs (op : Alu) (w : Registers) (x0 x1 x2 : Nat) :=
  let y3 := op.left (w 23) 37
  let y4 := op.right y3 32
  let y5 := op.plus x1 y4
  let y6 := op.plus x2 y5
  let y7 := op.plus (w 2) 33
  let y8 := op.plus 0 32
  let y9 := op.plus y6 0
  let w := put (put (put w 10 x0) 11 x1) 19 x2
  let w := put (put (put w 10 y3) 10 y4) 10 y5
  let w := put (put (put w 19 y6) 10 y7) 12 y8
  put w 11 y9

def leftRegs (w : Registers) (x0 x1 : Nat) :=
  put (put w 10 x0) 11 x1

def rightRegs (w : Registers) (x0 x1 : Nat) :=
  put (put w 10 x0) 11 x1

def pairRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus 0 40
  let y1 := op.plus (w 2) 0
  let y2 := op.plus 0 2
  let y3 := op.plus 0 1
  let y4 := op.plus (w 2) 33
  let y5 := op.plus (w 18) 0
  let y6 := op.plus 0 0
  let w := put (put (put w 11 y0) 12 y1) 13 y2
  let w := put (put (put w 14 y3) 16 y4) 10 y5
  put w 15 y6

def advanceRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.signed 32 x0
  let y3 := op.addWord (w 23) 1
  let y4 := op.xor y3 y0
  let y5 := op.ltU y4 1
  let y6 := op.plus y5 (2^64-1)
  let y7 := op.addWord (w 25) (2^64-1)
  let y8 := op.mask y6 y3
  let w := put (put (put w 10 y0) 23 y3) 10 y4
  let w := put (put (put w 10 y5) 10 y6) 25 y7
  put w 23 y8

def finishRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.signed 32 x0
  let y1 := op.plus (w 2) 33
  let y2 := op.addWord (w 21) 0
  let y3 := op.subWord y0 (w 21)
  let y4 := op.addWord y0 0
  let w := put (put (put w 10 y0) 12 y1) 11 y2
  put (put w 13 y3) 10 y4

def finishZeroRegs (op : Alu) (w : Registers) :=
  let count := op.addWord (w 21) 0
  let left := op.subWord (w 10) (w 21)
  let available := op.addWord (w 10) 0
  put (put (put w 11 count) 13 left) 10 available

def activityRegs (op : Alu) (w : Registers) (x0 x1 x2 : Nat) :=
  let y0 := op.signed 32 x0
  let y1 := op.xor (w 10) (w 11)
  let y2 := op.left (w 21) 1
  let y3 := op.ltU y1 1
  let y4 := op.plus y3 (2^64-1)
  let y5 := op.mask y4 (w 23)
  let y6 := op.signed 32 x1
  let y7 := op.plus y0 (w 21)
  let y10 := op.plus y2 (w 21)
  let y12 := op.plus y6 y10
  let w := put (put (put w 14 y0) 10 y1) 11 y2
  let w := put (put (put w 10 y3) 10 y4) 10 y5
  let w := put (put (put w 15 y6) 14 y7) 11 y10
  put (put w 13 x2) 11 y12

def outputRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 9) 0
  let y1 := op.plus (w 8) 0
  put (put w 10 y0) 11 y1

def rejectRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus 0 0
  put w 10 y0

structure Code (code : List Insn) (start byte operand word sha writer : Nat) : Prop where
  push : ∀ op w, runSegment code op 14 start w =
    let f := op.plus (w 2) (2^64-272)
    Spill.save op w f (.tail (address (start+14)) (put w 2 f)) slots
  setup : ∀ op w, runSegment code op 4 (start+14) w =
    .tail (address (start+18)) (setupRegs op w)
  nodeCall : Replay.callTarget code (start+18) = some (address operand)
  read : ∀ op w, runSegment code op 3 (start+20) w =
    let t := readRegs op w
    if (op.plus (w 10) 0) = 0 then .tail (address (start+203)) t else .tail (address (start+23)) t
  size : ∀ op w, runSegment code op 3 (start+23) w =
    .read 8 (op.plus (w 2) 160) fun x0 =>
    let t := sizeRegs op w x0
    if x0 ≠ (op.plus 0 32) then .tail (address (start+203)) t else .tail (address (start+26)) t
  bank : ∀ op w, runSegment code op 2 (start+26) w =
    .tail (address (start+28)) (bankRegs op w)
  bankCall : Replay.callTarget code (start+28) = some (address byte)
  bankCheck : ∀ w, runSegment code rv 1 (start+30) w =
    if (w 10) = 0 then .tail (address (start+203)) w else .tail (address (start+31)) w
  depth : ∀ op w, runSegment code op 3 (start+31) w =
    .tail (address (start+34)) (depthRegs op w)
  depthCall : Replay.callTarget code (start+34) = some (address word)
  depthCheck : ∀ w, runSegment code rv 1 (start+36) w =
    if (w 10) = 0 then .tail (address (start+203)) w else .tail (address (start+37)) w
  limit : ∀ op w, runSegment code op 4 (start+37) w =
    .read 8 (op.plus (w 9) 344) fun x0 =>
    .read 1 (op.plus (w 2) 151) fun x1 =>
    .read 4 (op.plus x0 1540) fun x2 =>
    let t := limitRegs op w x0 x1 x2
    if x1 ≥ (op.signed 32 x2) then .tail (address (start+202)) t else .tail (address (start+41)) t
  width : ∀ op w, runSegment code op 7 (start+41) w =
    .read 4 (op.plus (op.plus (w 22) (op.minus (op.left (w 10) 5) (op.left (w 10) 3))) 16) fun x0 =>
    let t := widthRegs op w x0
    if (op.signed 32 x0) ≠ (op.plus 0 32) then .tail (address (start+202)) t else .tail (address (start+48)) t
  stride : ∀ op w, runSegment code op 7 (start+48) w =
    .read 4 (op.plus (w 22) 20) fun x0 =>
    let t := strideRegs op w x0
    if (op.mask (op.plus (op.ltU 0 (op.plus (op.signed 32 x0) (2^64-32))) (2^64-1)) (w 22)) = 0 then .tail (address (start+203)) t else .tail (address (start+55)) t
  levels : ∀ op w, runSegment code op 3 (start+55) w =
    .read 8 (op.plus (w 2) 136) fun x0 =>
    let t := levelsRegs op w x0
    if (op.plus 0 128) < x0 then .tail (address (start+203)) t else .tail (address (start+58)) t
  available : ∀ op w, runSegment code op 2 (start+58) w =
    .read 4 (op.plus (w 20) 12) fun x0 =>
    let t := availableRegs w x0
    if x0 < (w 21) then .tail (address (start+202)) t else .tail (address (start+60)) t
  charge : ∀ op w, runSegment code op 7 (start+60) w =
    .read 4 (op.plus (w 9) 20) fun x0 =>
    let t := chargeRegs op w x0
    if x0 < (op.plus (op.plus (op.right (op.plus (w 21) 9) 3) (op.left (w 21) 2)) 1) then .tail (address (start+202)) t else .tail (address (start+67)) t
  debit : ∀ op w, runSegment code op 7 (start+67) w =
    .read 4 (op.plus (w 9) 16) fun x0 =>
    .read 4 (op.plus (w 20) 8) fun x1 =>
    .write 4 (op.plus (w 9) 16) (op.low (op.plus (op.signed 32 x0) (w 11))) <|
    .write 4 (op.plus (w 9) 20) (op.low (op.subWord (w 12) (w 11))) <|
    let t := debitRegs op w x0 x1
    if (w 21) = 0 then .tail (address (start+96)) t else .tail (address (start+74)) t
  first : ∀ op w, runSegment code op 12 (start+74) w =
    .read 8 (op.plus (w 9) 344) fun x0 =>
    .read 4 (op.plus (w 22) 0) fun x1 =>
    .read 8 (op.plus x0 1584) fun x2 =>
    .read 8 (op.plus (w 2) 152) fun x3 =>
    .tail (address (start+86)) (firstRegs op w x0 x1 x2 x3)
  firstCompare : Replay.callTarget code (start+86) = some (address 49155)
  firstOrder : ∀ op w, runSegment code op 1 (start+88) w =
    if (op.signedKey 0) < (op.signedKey (w 10)) then .tail (address (start+98)) w else .tail (address (start+89)) w
  firstLeft : ∀ op w, runSegment code op 7 (start+89) w =
    .read 8 (op.plus (w 2) 152) fun x0 =>
    .read 8 (op.plus (w 2) 160) fun x1 =>
    .write 8 (op.plus (w 2) 0) x0 <|
    .write 8 (op.plus (w 2) 8) x1 <|
    .write 8 (op.plus (w 2) 16) (w 18) <|
    .write 8 (op.plus (w 2) 24) (w 19) <|
    .tail (address (start+104)) (firstLeftRegs w x0 x1)
  identity : ∀ op w, runSegment code op 2 (start+96) w =
    .read 8 (op.plus (w 2) 152) fun x0 =>
    .tail (address (start+179)) (identityRegs w x0)
  firstRight : ∀ op w, runSegment code op 6 (start+98) w =
    .read 8 (op.plus (w 2) 152) fun x0 =>
    .read 8 (op.plus (w 2) 160) fun x1 =>
    .write 8 (op.plus (w 24) 0) x0 <|
    .write 8 (op.plus (w 24) 8) x1 <|
    .write 8 (op.plus (w 2) 0) (w 18) <|
    .write 8 (op.plus (w 2) 8) (w 19) <|
    .tail (address (start+104)) (firstRightRegs w x0 x1)
  firstPair : ∀ op w, runSegment code op 11 (start+104) w =
    .tail (address (start+115)) (firstPairRegs op w)
  firstHash : Replay.callTarget code (start+115) = some (address sha)
  firstSize : ∀ op w, runSegment code op 2 (start+117) w =
    let t := firstSizeRegs op w
    if (w 10) ≠ (op.plus 0 32) then .tail (address (start+202)) t else .tail (address (start+119)) t
  firstAdvance : ∀ op w, runSegment code op 9 (start+119) w =
    .read 4 (op.plus (w 22) 4) fun x0 =>
    .write 8 (op.plus (w 2) 152) (w 25) <|
    .write 8 (op.plus (w 2) 160) (w 11) <|
    let t := firstAdvanceRegs op w x0
    if (w 21) = (w 19) then .tail (address (start+177)) t else .tail (address (start+128)) t
  loop : ∀ op w, runSegment code op 3 (start+128) w =
    .tail (address (start+131)) (loopRegs op w)
  sibling : ∀ op w, runSegment code op 10 (start+131) w =
    .read 8 (op.plus (w 9) 344) fun x0 =>
    .read 4 (op.plus (w 22) 0) fun x1 =>
    .read 8 (op.plus x0 1584) fun x2 =>
    .tail (address (start+141)) (siblingRegs op w x0 x1 x2)
  compare : Replay.callTarget code (start+141) = some (address 49155)
  order : ∀ op w, runSegment code op 1 (start+143) w =
    if (op.signedKey 0) < (op.signedKey (w 10)) then .tail (address (start+151)) w else .tail (address (start+144)) w
  left : ∀ op w, runSegment code op 7 (start+144) w =
    .read 8 (op.plus (w 2) 152) fun x0 =>
    .read 8 (op.plus (w 2) 160) fun x1 =>
    .write 8 (op.plus (w 2) 0) x0 <|
    .write 8 (op.plus (w 2) 8) x1 <|
    .write 8 (op.plus (w 2) 16) (w 19) <|
    .write 8 (op.plus (w 2) 24) (w 27) <|
    .tail (address (start+157)) (leftRegs w x0 x1)
  right : ∀ op w, runSegment code op 6 (start+151) w =
    .read 8 (op.plus (w 2) 152) fun x0 =>
    .read 8 (op.plus (w 2) 160) fun x1 =>
    .write 8 (op.plus (w 24) 0) x0 <|
    .write 8 (op.plus (w 24) 8) x1 <|
    .write 8 (op.plus (w 2) 0) (w 19) <|
    .write 8 (op.plus (w 2) 8) (w 27) <|
    .tail (address (start+157)) (rightRegs w x0 x1)
  pair : ∀ op w, runSegment code op 7 (start+157) w =
    .tail (address (start+164)) (pairRegs op w)
  hash : Replay.callTarget code (start+164) = some (address sha)
  result : ∀ w, runSegment code rv 1 (start+166) w =
    if (w 10) ≠ (w 27) then .tail (address (start+202)) w else .tail (address (start+167)) w
  advance : ∀ op w, runSegment code op 10 (start+167) w =
    .read 4 (op.plus (w 22) 4) fun x0 =>
    .write 8 (op.plus (w 2) 152) (w 26) <|
    .write 8 (op.plus (w 2) 160) (w 27) <|
    let t := advanceRegs op w x0
    if (op.addWord (w 25) (2^64-1)) ≠ 0 then .tail (address (start+131)) t else .tail (address (start+177)) t
  finish : ∀ op w, runSegment code op 5 (start+177) w =
    .read 4 (op.plus (w 20) 12) fun x0 =>
    .tail (address (start+182)) (finishRegs op w x0)
  finishZero : ∀ op w, runSegment code op 3 (start+179) w =
    .tail (address (start+182)) (finishZeroRegs op w)
  activity : ∀ op w, runSegment code op 15 (start+182) w =
    .read 4 (op.plus (w 9) 28) fun x0 =>
    .read 4 (op.plus (w 9) 32) fun x1 =>
    .write 4 (op.plus (w 20) 8) (op.low (op.mask (op.plus (op.ltU (op.xor (w 10) (w 11)) 1) (2^64-1)) (w 23))) <|
    .write 4 (op.plus (w 20) 12) (op.low (w 13)) <|
    .read 8 (op.plus (w 2) 160) fun x2 =>
    .write 4 (op.plus (w 9) 28) (op.low (op.plus (op.signed 32 x0) (w 21))) <|
    .write 4 (op.plus (w 9) 32) (op.low (op.plus (op.signed 32 x1) (op.plus (op.left (w 21) 1) (w 21)))) <|
    .tail (address (start+197)) (activityRegs op w x0 x1 x2)
  output : ∀ op w, runSegment code op 2 (start+197) w =
    .tail (address (start+199)) (outputRegs op w)
  write : Replay.callTarget code (start+199) = some (address writer)
  done : ∀ w, runSegment code rv 1 (start+201) w =
    .tail (address (start+203)) w
  reject : ∀ op w, runSegment code op 1 (start+202) w =
    .tail (address (start+203)) (rejectRegs op w)
  pop : Link.Epilogue code (start+203) 272 slots

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
