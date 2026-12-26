import ExecBankAgeStore
import ExecBankShadow
import ExecPolicyPackCompactBytes

/-! The indexed reader selects a register, requires eight bytes and assembles a big-endian age. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def flag (alu : Alu) (w : Registers) (mask : Nat) :=
  let t := put (put w 12 mask) 12 (alu.shift mask (w 9))
  put t 12 (alu.mask (t 12) 1)

def shadowIndex (alu : Alu) (w : Registers) (shadow : Nat) :=
  let t := put w 15 shadow
  let t := put t 12 (alu.left (t 14) 3)
  let t := put t 16 (alu.left (t 14) 9)
  let t := put t 14 (alu.left (t 14) 1)
  let t := put t 16 (alu.plus (t 16) (t 12))
  put t 14 (alu.plus (t 15) (t 14))

def arena (alu : Alu) (w : Registers) (workspace : Nat) :=
  put (put w 15 workspace) 12 (alu.plus workspace 2047)

def lengthRegs (alu : Alu) (w : Registers) (width : Nat) :=
  let t := put w 16 (alu.signed 32 width)
  let t := put t 12 (alu.left (w 14) 1)
  put t 12 (alu.plus (w 15) (t 12))

def payload (alu : Alu) (w : Registers) (len : Nat) :=
  let t := put w 12 len
  let t := put t 14 (alu.mul (t 16) (t 14))
  let t := put t 14 (alu.left (t 14) 32)
  let t := put t 14 (alu.right (t 14) 32)
  let t := put t 14 (alu.plus (t 15) (t 14))
  let t := put t 14 (alu.plus (t 14) 2047)
  put t 14 (alu.plus (t 14) 1033)

def gather (alu : Alu) (w : Registers) (p a b c d e f g h : Nat) :=
  let t := put (put (put (put (put w 12 p) 14 a) 15 b) 16 c) 17 d
  let t := put (put t 14 (alu.left a 16)) 15 (alu.left b 8)
  let t := put t 14 (alu.join (t 15) (t 14))
  let t := put (put (put (put t 15 e) 5 f) 6 g) 12 h
  let t := put t 17 (alu.left d 24)
  let t := put t 15 (alu.left e 16)
  let t := put t 15 (alu.join (t 17) (t 15))
  let t := put t 14 (alu.join (t 14) c)
  let t := put t 5 (alu.left f 8)
  let t := put t 14 (alu.left (t 14) 32)
  let t := put t 14 (alu.join (t 14) (t 15))
  let t := put t 15 (alu.join (t 5) g)
  let t := put t 14 (alu.join (t 15) (t 14))
  let t := put t 14 (alu.left (t 14) 8)
  put t 9 (alu.join (t 14) h)

def byteReads (op : Alu) (sp : Nat)
    (next : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Trace) : Trace :=
  .read 8 (op.plus sp 8) fun p =>
  .read 1 (op.plus p 0) fun a =>
  .read 1 (op.plus p 1) fun b =>
  .read 1 (op.plus p 2) fun c =>
  .read 1 (op.plus p 3) fun d =>
  .read 1 (op.plus p 4) fun e =>
  .read 1 (op.plus p 5) fun f =>
  .read 1 (op.plus p 6) fun g =>
  .read 1 (op.plus p 7) fun h =>
    next p a b c d e f g h

def ptrReg (shadow : Bool) := if shadow then 15 else 14
def spanStart (shadow : Bool) := if shadow then 430 else 475
def spanSteps (shadow : Bool) := if shadow then 4 else 3

structure RegisterCode (code : List Insn) (start : Nat) : Prop where
  clean : ∀ alu w, runSegment code alu 4 (start+417) w =
    .read 2 (alu.plus (w 8) 1874) fun mask =>
      let t := flag alu w mask
      if t 12 = 0 then .tail (address (start+440)) t else .tail (address (start+421)) t
  shadow : ∀ alu w, runSegment code alu 9 (start+421) w =
    .read 8 (alu.plus (w 8) 1864) fun shadow =>
      let t := shadowIndex alu w shadow
      .read 2 (alu.plus (t 14) 0) fun len =>
        .tail (address (start+430)) (shadowValue alu 15 16 12 t len)
  read : ∀ alu w, runSegment code alu 13 (start+440) w =
    .read 8 (alu.plus (w 10) 0) fun ws =>
      let t := arena alu w ws
      .read 4 (alu.plus (t 12) 1029) fun width =>
        let u := lengthRegs alu t width
        .read 2 (alu.plus (u 12) 1036) fun len =>
          let z := payload alu u len
          if z 12 ≤ z 16 then .tail (address (start+475)) z else .tail (address (start+453)) z
  span : ∀ shadow alu w, runSegment code alu (spanSteps shadow) (start+spanStart shadow) w =
    (.write 8 (alu.plus (w 2) 8) (w (ptrReg shadow)) <|
     .write 8 (alu.plus (w 2) 16) (w 12) <|
       .tail (address (start+478)) (put w 14 (alu.plus 0 1)))
  ok : ∀ w, runSegment code rv 1 (start+478) w =
    if w 14 = 0 then .tail (address (start+71)) w else .tail (address (start+479)) w
  size : ∀ alu w, runSegment code alu 2 (start+479) w =
    let t := put w 14 (alu.plus 0 8)
    if t 12 ≠ t 14 then .tail (address (start+71)) t else .tail (address (start+481)) t
  bytes : ∀ alu w, runSegment code alu 24 (start+481) w =
    byteReads alu (w 2) fun p a b c d e f g h =>
      .tail (address (start+36)) (gather alu w p a b c d e f g h)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
