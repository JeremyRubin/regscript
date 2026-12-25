import ExecBankAgeStore
import ExecBankShadow
import ExecPolicyPackCompactBytes

/-! The indexed reader selects a register, requires eight bytes and assembles a big-endian age. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def flag (alu : Alu) (w : Registers) (mask : Nat) :=
  let t := put (put w 11 mask) 11 (alu.shift mask (w 12))
  put t 11 (alu.mask (t 11) 1)

def shadowIndex (alu : Alu) (w : Registers) (shadow : Nat) :=
  let t := put w 11 shadow
  let t := put t 12 (alu.left (t 14) 3)
  let t := put t 15 (alu.left (t 14) 9)
  let t := put t 14 (alu.left (t 14) 1)
  let t := put t 15 (alu.plus (t 15) (t 12))
  put t 14 (alu.plus (t 11) (t 14))

def arena (alu : Alu) (w : Registers) (workspace : Nat) :=
  put (put (put w 15 workspace) 12 (alu.plus 0 15)) 11 (alu.plus workspace 2047)

def payload (alu : Alu) (w : Registers) (width : Nat) :=
  let t := put w 16 (alu.signed 32 width)
  let t := put t 11 (alu.mul (t 16) (t 14))
  let t := put t 11 (alu.left (t 11) 32)
  let t := put t 11 (alu.right (t 11) 32)
  let t := put t 11 (alu.plus (t 15) (t 11))
  let t := put t 11 (alu.plus (t 11) 2047)
  put t 11 (alu.plus (t 11) 2033)

def lengthRegs (alu : Alu) (w : Registers) :=
  let t := put w 14 (alu.left (w 14) 1)
  put t 14 (alu.plus (w 15) (t 14))

def gather (alu : Alu) (w : Registers) (p a b c d e f g h : Nat) :=
  let t := put (put (put (put (put w 11 p) 12 a) 14 b) 15 c) 16 d
  let t := put (put t 12 (alu.left a 16)) 14 (alu.left b 8)
  let t := put t 12 (alu.join (t 12) (t 14))
  let t := put (put (put (put t 14 e) 17 f) 5 g) 11 h
  let t := put t 16 (alu.left d 8)
  let t := put t 14 (alu.join (t 16) e)
  let t := put t 12 (alu.join (t 12) c)
  let t := put t 12 (alu.left (t 12) 16)
  let t := put t 12 (alu.join (t 12) (t 14))
  let t := put t 17 (alu.left f 8)
  let t := put t 12 (alu.left (t 12) 16)
  let t := put t 14 (alu.join (t 17) g)
  let t := put t 12 (alu.join (t 12) (t 14))
  let t := put t 12 (alu.left (t 12) 8)
  put t 11 (alu.join (t 12) h)

structure RegisterCode (code : List Insn) (start : Nat) : Prop where
  clean : ∀ alu w, runSegment code alu 4 (start+364) w =
    .read 2 (alu.plus (w 8) 1874) fun mask =>
      let t := flag alu w mask
      if t 11 = 0 then .tail (address (start+436)) t else .tail (address (start+368)) t
  shadow : ∀ alu w, runSegment code alu 10 (start+368) w =
    .read 8 (alu.plus (w 8) 1864) fun shadow =>
      let t := shadowIndex alu w shadow
      .read 2 (alu.plus (t 14) 0) fun len =>
        .tail (address (start+480)) (shadowValue alu 11 15 12 t len)
  basePtr : ∀ alu w, runSegment code alu 4 (start+436) w =
    .read 8 (alu.plus (w 10) 0) fun ws =>
      let t := arena alu w ws
      if t 14 < t 12 then .tail (address (start+442)) t else .tail (address (start+440)) t
  addressOf : ∀ alu w, runSegment code alu 8 (start+442) w =
    .read 4 (alu.plus (w 11) 2009) fun width =>
      .tail (address (start+465)) (payload alu w width)
  length : ∀ alu w, runSegment code alu 4 (start+465) w =
    let t := lengthRegs alu w
    .read 2 (alu.plus (t 14) 2016) fun len =>
      let u := put t 12 len
      if u 12 ≤ u 16 then .tail (address (start+480)) u else .tail (address (start+469)) u
  span : ∀ alu w, runSegment code alu 3 (start+480) w =
    (.write 8 (alu.plus (w 2) 16) (w 11) <|
     .write 8 (alu.plus (w 2) 24) (w 12) <|
       .tail (address (start+483)) (put w 11 (alu.plus 0 1)))
  ok : ∀ w, runSegment code rv 1 (start+483) w =
    if w 11 = 0 then .tail (address (start+52)) w else .tail (address (start+484)) w
  size : ∀ alu w, runSegment code alu 2 (start+484) w =
    let t := put w 11 (alu.plus 0 8)
    if t 12 ≠ t 11 then .tail (address (start+52)) t else .tail (address (start+486)) t
  bytes : ∀ alu w, runSegment code alu 24 (start+486) w =
    PolicyOp.Pack.octets alu (w 2) fun p a b c d e f g h =>
      .tail (address (start+195)) (gather alu w p a b c d e f g h)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
