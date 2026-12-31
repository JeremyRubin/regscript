import ExecHashFrame

/-! The update loop fills the pending block, expands its message
  schedule, runs the 64 compression rounds, and adds back the saved state. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

open Verifier

def slots : List (Nat × Nat) :=
  [(1, 424), (8, 416), (9, 408), (18, 400), (19, 392), (20, 384),
    (21, 376), (22, 368), (23, 360), (24, 352), (25, 344), (26, 336), (27, 328)]

def beginInputRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.plus (w 12) 0
  let y1 := op.plus (w 11) 0
  let y2 := op.plus (w 10) 0
  let y3 := op.plus (w 10) 32
  let y5 := op.plus (w 10) 35
  let y7 := op.plus (w 2) 136
  let y8 := op.plus (w 2) 328
  let y9 := op.plus 0 64
  let w := put (put (put w 8 y0) 9 y1) 18 y2
  let w := put (put (put w 21 y3) 11 x0) 10 y5
  put (put (put w 22 y7) 23 y8) 24 y9

def advanceRegs (op : Alu) (w : Registers) :=
  let y0 := op.minus (w 8) (w 19)
  let y1 := op.plus (w 9) (w 19)
  put (put w 8 y0) 9 y1

def amountRegs (op : Alu) (w : Registers) :=
  let y0 := op.mask (w 11) 63
  let y1 := op.minus (w 24) y0
  put (put w 20 y0) 19 y1

def smallerRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 8) 0
  put w 19 y0

def copyRegs (op : Alu) (w : Registers) :=
  let y0 := op.plus (w 21) (w 20)
  let y1 := op.plus (w 9) 0
  let y2 := op.plus (w 19) 0
  put (put (put w 10 y0) 11 y1) 12 y2

def lengthRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.plus (w 19) x0
  let y2 := op.plus (w 19) (w 20)
  put (put (put w 10 x0) 11 y1) 20 y2

def blockRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y1 := op.plus (w 2) 72
  put (put w 11 y1) 12 x0

def wordRegs (op : Alu) (w : Registers) (x0 x1 x2 x3 : Nat) :=
  let y4 := op.left x0 24
  let y5 := op.left x1 16
  let y6 := op.join y5 y4
  let y7 := op.left x2 8
  let y8 := op.join y7 x3
  let y9 := op.join y6 y8
  let y11 := op.plus (w 11) 4
  let y12 := op.plus (w 12) 4
  let w := put (put (put w 13 x0) 14 x1) 15 x2
  let w := put (put (put w 16 x3) 13 y4) 14 y5
  let w := put (put (put w 13 y6) 15 y7) 14 y8
  put (put (put w 13 y9) 11 y11) 12 y12

def scheduleRegs (op : Alu) (w : Registers) (x0 : Nat) :=
  let y0 := op.signed 32 x0
  let y1 := op.plus (w 22) 0
  put (put w 12 y0) 11 y1

def expandWord (op : Alu) (prev x0 x1 x2 : Nat) :=
  let y := op.signed 32 x1
  let hi := op.xor (op.xor
    (op.join (op.left y 15) (op.shift y 17))
    (op.join (op.left y 13) (op.shift y 19))) (op.shift y 10)
  let lo := op.xor (op.xor
    (op.join (op.left x2 25) (op.right x2 7))
    (op.join (op.left x2 14) (op.right x2 18))) (op.right x2 3)
  op.plus (op.plus (op.plus (op.signed 32 x0) prev) lo) hi

def expandRegs (op : Alu) (w : Registers) (x0 x1 x2 : Nat) :=
  let y0 := op.signed 32 x0
  let y1 := op.signed 32 x1
  let y3 := op.plus y0 (w 12)
  let y4 := op.shift y1 17
  let y5 := op.left y1 15
  let y6 := op.shift y1 19
  let y7 := op.left y1 13
  let y8 := op.right x2 7
  let y9 := op.join y5 y4
  let y10 := op.left x2 25
  let y11 := op.join y7 y6
  let y12 := op.right x2 18
  let y13 := op.join y10 y8
  let y14 := op.left x2 14
  let y15 := op.join y14 y12
  let y16 := op.shift y1 10
  let y17 := op.xor y9 y11
  let y18 := op.right x2 3
  let y19 := op.xor y13 y15
  let y20 := op.xor y17 y16
  let y21 := op.xor y19 y18
  let y22 := op.plus y3 y21
  let y23 := op.plus y22 y20
  let y25 := op.plus (w 11) 4
  let y26 := op.plus x2 0
  let w := put (put (put w 13 y0) 14 y1) 15 x2
  let w := put (put (put w 12 y3) 13 y4) 16 y5
  let w := put (put (put w 17 y6) 5 y7) 6 y8
  let w := put (put (put w 13 y9) 16 y10) 17 y11
  let w := put (put (put w 5 y12) 16 y13) 6 y14
  let w := put (put (put w 5 y15) 14 y16) 13 y17
  let w := put (put (put w 17 y18) 16 y19) 13 y20
  let w := put (put (put w 14 y21) 12 y22) 12 y23
  put (put w 11 y25) 12 y26

def stateRegs (op : Alu) (w : Registers) (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :=
  let y0 := op.signed 32 x0
  let y1 := op.signed 32 x1
  let y2 := op.signed 32 x2
  let y3 := op.signed 32 x3
  let y4 := op.signed 32 x4
  let y5 := op.signed 32 x5
  let y6 := op.signed 32 x6
  let y7 := op.signed 32 x7
  let y8 := op.plus (w 2) 72
  let y10 := op.plus 0x1c000 (2^64-1376)
  let y17 := op.plus y1 0
  let y18 := op.plus y0 0
  let w := put (put (put w 21 y0) 11 y1) 16 y2
  let w := put (put (put w 30 y3) 14 y4) 13 y5
  let w := put (put (put w 12 y6) 31 y7) 6 y8
  let w := put (put (put w 7 0x1c000) 7 y10) 20 y17
  put w 5 y18

def roundRegs (op : Alu) (w : Registers) (x0 x1 : Nat) :=
  let y0 := op.plus (w 5) 0
  let y1 := op.plus (w 14) 0
  let y2 := op.shift (w 14) 6
  let y3 := op.left y1 26
  let y4 := op.shift y1 11
  let y5 := op.left y1 21
  let y6 := op.shift y1 25
  let y7 := op.left y1 7
  let y8 := op.shift y0 2
  let y9 := op.join y3 y2
  let y10 := op.left y0 30
  let y11 := op.join y5 y4
  let y12 := op.shift y0 13
  let y13 := op.join y7 y6
  let y14 := op.left y0 19
  let y15 := op.join y10 y8
  let y16 := op.shift y0 22
  let y17 := op.join y14 y12
  let y18 := op.left y0 10
  let y19 := op.join y18 y16
  let y20 := op.plus (w 20) 0
  let y21 := op.plus (w 16) 0
  let y22 := op.plus (w 13) 0
  let y23 := op.plus (w 12) 0
  let y24 := op.xor y9 y11
  let y25 := op.xor (w 20) (w 16)
  let y26 := op.xor y15 y17
  let y27 := op.mask (w 20) (w 16)
  let y28 := op.mask y25 y0
  let y29 := op.xor y28 y27
  let y30 := op.xor y22 y23
  let y31 := op.xor y24 y13
  let y32 := op.signed 32 x0
  let y33 := op.mask y30 y1
  let y34 := op.xor y33 y23
  let y35 := op.plus y34 (w 31)
  let y36 := op.signed 32 x1
  let y37 := op.plus (w 6) 4
  let y38 := op.xor y26 y19
  let y39 := op.plus y35 y31
  let y40 := op.plus y32 y36
  let y41 := op.plus y38 y29
  let y42 := op.plus y39 y40
  let y43 := op.plus y42 (w 30)
  let y44 := op.plus y41 y42
  let y45 := op.plus (w 7) 4
  let y46 := op.plus y23 0
  let y47 := op.plus y22 0
  let y48 := op.plus y1 0
  let y49 := op.plus y21 0
  let y50 := op.plus (w 20) 0
  let y51 := op.plus y0 0
  let w := put (put (put w 29 y0) 28 y1) 14 y2
  let w := put (put (put w 17 y3) 5 y4) 26 y5
  let w := put (put (put w 27 y6) 1 y7) 25 y8
  let w := put (put (put w 14 y9) 17 y10) 5 y11
  let w := put (put (put w 26 y12) 15 y13) 27 y14
  let w := put (put (put w 25 y15) 17 y16) 24 y17
  let w := put (put (put w 26 y18) 10 y19) 17 y20
  let w := put (put (put w 1 y21) 27 y22) 26 y23
  let w := put (put (put w 12 y24) 13 y25) 14 y26
  let w := put (put (put w 16 y27) 13 y28) 13 y29
  let w := put (put (put w 16 y30) 12 y31) 15 y32
  let w := put (put (put w 16 y33) 16 y34) 16 y35
  let w := put (put (put w 5 y36) 6 y37) 10 y38
  let w := put (put (put w 12 y39) 15 y40) 10 y41
  let w := put (put (put w 12 y42) 14 y43) 5 y44
  let w := put (put (put w 7 y45) 31 y46) 12 y47
  let w := put (put (put w 13 y48) 30 y49) 16 y50
  put w 20 y51

def commitRegs (op : Alu) (w : Registers) (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :=
  let y0 := op.plus (w 5) (w 21)
  let y1 := op.plus (w 29) (w 11)
  let y3 := op.plus (w 17) x0
  let y5 := op.plus (w 1) x1
  let y7 := op.plus (w 14) x2
  let y9 := op.plus (w 28) x3
  let y11 := op.plus (w 27) x4
  let y13 := op.plus (w 26) x5
  let y23 := op.plus 0 64
  let w := put (put (put w 5 y0) 11 y1) 10 x0
  let w := put (put (put w 17 y3) 10 x1) 1 y5
  let w := put (put (put w 10 x2) 14 y7) 10 x3
  let w := put (put (put w 28 y9) 10 x4) 27 y11
  let w := put (put (put w 10 x5) 26 y13) 21 x6
  put (put w 24 y23) 11 x7

structure Code (code : List Insn) (start : Nat) : Prop where
  empty : ∀ w, runSegment code rv 1 start w =
    if (w 12) = 0 then .tail (address (start+203)) w else .tail (address (start+1)) w
  push : ∀ op w, runSegment code op 14 (start+1) w =
    let f := op.plus (w 2) (2^64-432)
    Spill.save op w f (.tail (address (start+15)) (put w 2 f)) slots
  beginInput : ∀ op w, runSegment code op 12 (start+15) w =
    .read 8 (op.plus (w 10) 96) fun x0 =>
    .write 8 (op.plus (w 2) 0) (op.plus (w 10) 35) <|
    .write 8 (op.plus (w 2) 8) (op.plus (w 10) 32) <|
    .tail (address (start+30)) (beginInputRegs op w x0)
  advance : ∀ op w, runSegment code op 3 (start+27) w =
    let t := advanceRegs op w
    if (op.minus (w 8) (w 19)) = 0 then .tail (address (start+189)) t else .tail (address (start+30)) t
  amount : ∀ op w, runSegment code op 3 (start+30) w =
    let t := amountRegs op w
    if (op.minus (w 24) (op.mask (w 11) 63)) < (w 8) then .tail (address (start+34)) t else .tail (address (start+33)) t
  smaller : ∀ op w, runSegment code op 1 (start+33) w =
    .tail (address (start+34)) (smallerRegs op w)
  copy : ∀ op w, runSegment code op 3 (start+34) w =
    .tail (address (start+37)) (copyRegs op w)
  copyCall : Replay.callTarget code (start+37) = some (address 49152)
  length : ∀ op w, runSegment code op 5 (start+39) w =
    .read 8 (op.plus (w 18) 96) fun x0 =>
    .write 8 (op.plus (w 18) 96) (op.plus (w 19) x0) <|
    let t := lengthRegs op w x0
    if (op.plus (w 19) (w 20)) ≠ (w 24) then .tail (address (start+27)) t else .tail (address (start+44)) t
  block : ∀ op w, runSegment code op 3 (start+44) w =
    (.write 8 (op.plus (w 2) 64) (w 11) <|
    .read 8 (op.plus (w 2) 0) fun x0 =>
    .tail (address (start+47)) (blockRegs op w x0))
  word : ∀ op w, runSegment code op 14 (start+47) w =
    .read 1 (op.plus (w 12) (2^64-3)) fun x0 =>
    .read 1 (op.plus (w 12) (2^64-2)) fun x1 =>
    .read 1 (op.plus (w 12) (2^64-1)) fun x2 =>
    .read 1 (op.plus (w 12) 0) fun x3 =>
    .write 4 (op.plus (w 11) 0) (op.low (op.join (op.join (op.left x1 16) (op.left x0 24)) (op.join (op.left x2 8) x3))) <|
    let t := wordRegs op w x0 x1 x2 x3
    if (op.plus (w 11) 4) ≠ (w 22) then .tail (address (start+47)) t else .tail (address (start+61)) t
  schedule : ∀ op w, runSegment code op 2 (start+61) w =
    .read 4 (op.plus (w 2) 72) fun x0 =>
    .tail (address (start+63)) (scheduleRegs op w x0)
  expand : ∀ op w, runSegment code op 28 (start+63) w =
    .read 4 (op.plus (w 11) (2^64-28)) fun x0 =>
    .read 4 (op.plus (w 11) (2^64-8)) fun x1 =>
    .read 4 (op.plus (w 11) (2^64-60)) fun x2 =>
    .write 4 (op.plus (w 11) 0) (op.low (expandWord op (w 12) x0 x1 x2)) <|
    let t := expandRegs op w x0 x1 x2
    if (op.plus (w 11) 4) ≠ (w 23) then .tail (address (start+63)) t else .tail (address (start+91)) t
  state : ∀ op w, runSegment code op 19 (start+91) w =
    .read 4 (op.plus (w 18) 0) fun x0 =>
    .read 4 (op.plus (w 18) 4) fun x1 =>
    .read 4 (op.plus (w 18) 8) fun x2 =>
    .read 4 (op.plus (w 18) 12) fun x3 =>
    .read 4 (op.plus (w 18) 16) fun x4 =>
    .read 4 (op.plus (w 18) 20) fun x5 =>
    .read 4 (op.plus (w 18) 24) fun x6 =>
    .read 4 (op.plus (w 18) 28) fun x7 =>
    .write 8 (op.plus (w 2) 56) (op.signed 32 x7) <|
    .write 8 (op.plus (w 2) 48) (op.signed 32 x6) <|
    .write 8 (op.plus (w 2) 40) (op.signed 32 x5) <|
    .write 8 (op.plus (w 2) 32) (op.signed 32 x4) <|
    .write 8 (op.plus (w 2) 24) (op.signed 32 x3) <|
    .write 8 (op.plus (w 2) 16) (op.signed 32 x2) <|
    .tail (address (start+110)) (stateRegs op w x0 x1 x2 x3 x4 x5 x6 x7)
  round : ∀ op w, runSegment code op 53 (start+110) w =
    .read 4 (op.plus (w 7) 0) fun x0 =>
    .read 4 (op.plus (w 6) 0) fun x1 =>
    let t := roundRegs op w x0 x1
    if (op.plus (w 6) 4) ≠ (w 23) then .tail (address (start+110)) t else .tail (address (start+163)) t
  commit : ∀ op w, runSegment code op 26 (start+163) w =
    .read 8 (op.plus (w 2) 16) fun x0 =>
    .read 8 (op.plus (w 2) 24) fun x1 =>
    .read 8 (op.plus (w 2) 32) fun x2 =>
    .read 8 (op.plus (w 2) 40) fun x3 =>
    .read 8 (op.plus (w 2) 48) fun x4 =>
    .read 8 (op.plus (w 2) 56) fun x5 =>
    .write 4 (op.plus (w 18) 0) (op.low (op.plus (w 5) (w 21))) <|
    .write 4 (op.plus (w 18) 4) (op.low (op.plus (w 29) (w 11))) <|
    .write 4 (op.plus (w 18) 8) (op.low (op.plus (w 17) x0)) <|
    .write 4 (op.plus (w 18) 12) (op.low (op.plus (w 1) x1)) <|
    .write 4 (op.plus (w 18) 16) (op.low (op.plus (w 14) x2)) <|
    .write 4 (op.plus (w 18) 20) (op.low (op.plus (w 28) x3)) <|
    .write 4 (op.plus (w 18) 24) (op.low (op.plus (w 27) x4)) <|
    .write 4 (op.plus (w 18) 28) (op.low (op.plus (w 26) x5)) <|
    .read 8 (op.plus (w 2) 8) fun x6 =>
    .read 8 (op.plus (w 2) 64) fun x7 =>
    .tail (address (start+27)) (commitRegs op w x0 x1 x2 x3 x4 x5 x6 x7)
  pop : Link.Epilogue code (start+189) 432 slots
  ret : ∀ w, runSegment code rv 1 (start+203) w =
    dispatch code.length (jalrTarget (w 1) 0) w (runSegment code rv 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
