import WalkUnarySource
import WalkExecSchnorrCode

/-! The upper eleven rows of family D share a two-byte policy reader.
Rows 5 through 10 use its second byte as a format. Other rows read
only the selector. -/
namespace RegScript.RV64.SailProof.WalkBatch.Unary

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text bytes : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers}
  {pc p len start byte fuel policy addr : Nat} {m a : RAM} {b tag sel : UInt8}
  {tail rest : Bytes}

def kind (tag : UInt8) : UInt8 :=
  match tag / 16 with
  | 5 | 6 | 7 => 46
  | 8 | 9 | 10 => 45
  | 11 => 44
  | 12 => 41
  | 13 => 40
  | 14 => 11
  | _ => 10

def format (tag : UInt8) :=
  if tag / 16 < 8 then tag / 16 - 5 else tag / 16 - 8

def selector (tag : UInt8) (tail : Bytes) :=
  if tag % 16 = 15 then tail.headD 0 else tag % 16

def Valid (tag : UInt8) (tail : Bytes) : Prop := tag % 16 = 15 → 15 ≤ tail.headD 0

def Width (tag : UInt8) (tail : Bytes) := tail.length = if tag % 16 = 15 then 1 else 0

def rowRegs (op : Alu) (w : Registers) :=
  let t := put w 9 (op.right (w 9) 4)
  let t := put (put t 10 (op.plus (t 9) (2^64-5))) 12 (op.plus 0 3)
  put t 11 (op.plus (t 10) 0)

def tableRegs (op : Alu) (w : Registers) :=
  let t := put (put w 11 (op.plus (w 2) 16)) 12 0x1c000
  let t := put t 12 (op.plus (t 12) (2^64-564))
  put (put t 10 (op.plus (t 12) (w 10))) 15 (op.plus 0 2)

structure ExecCode (code : List Insn) (start policy : Nat) : Prop where
  canonical : ∀ op w, runSegment code op 3 (start+473) w =
    let t := put (put w 12 (op.plus 0 15)) 13 (op.plus (w 18) 0)
    if w 11 ≥ t 12 then .tail (address (start+574)) t else .tail (address (start+476)) t
  reject : ∀ op w, runSegment code op 1 (start+476) w = .tail (address (start+154)) w
  row : ∀ op w, runSegment code op 6 (start+574) w =
    (.write 1 (op.plus (w 2) 16) (op.byte (w 11)) <|
      let t := rowRegs op w
      if t 10 < t 12 then .tail (address (start+581)) t else .tail (address (start+580)) t)
  adjust : ∀ op w, runSegment code op 1 (start+580) w =
    .tail (address (start+581)) (put w 11 (op.plus (w 9) 248))
  table : ∀ op w, runSegment code op 7 (start+581) w =
    (.write 1 (op.plus (w 2) 17) (op.byte (w 11)) <|
    .read 1 (op.plus (tableRegs op w 10) 0) fun k =>
      .tail (address (start+588)) (put (tableRegs op w) 12 k))
  reader : ∀ op w, runSegment code op 4 (start+588) w =
    (.write 8 (op.plus (w 2) 24) (w 11) <|
    .write 8 (op.plus (w 2) 32) (w 15) <|
    .write 8 (op.plus (w 2) 40) 0 <|
    .tail (address (start+592)) (put w 11 (op.plus (w 2) 24)))

def KindTable (domain : Nat → Prop) (m : RAM) :=
  ∀ (tag : UInt8), 80 ≤ tag.toNat →
    let p := 0x1bdcc + (tag.toNat/16-5)
    Mapped domain 1 p ∧ readLE m 1 p = (kind tag).toNat

structure Linked (text bytes : List Nat) (addr start byte policy : Nat) : Prop where
  scan : ScanCode (loadLinked text 0) start byte
  leaf : Link.Leaf text byte rsByteBytes
  dispatch : ExecCode (loadLinked text 0) start policy
  short : ShortSignature.Code (loadLinked text 0) start policy
  table : ∀ {domain m}, Link.Rodata domain addr bytes m → KindTable domain m

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Unary
