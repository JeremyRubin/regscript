import RegScript.ReleaseDigitFields
import RegScript.ReleaseWords
import RegScript.Nano.Walk.Product
import RegScript.ReleaseSliceFields
import RegScript.Nano.Walk.Payload

namespace RegScript.NanoBase.WalkFields
open OperandFrame ControlBranch

abbrev width := (Width+Width)+Width
def inputs (t : Layout width m) := t.inside (Product.left (Width+Width) Width)
def output (t : Layout width m) := t.inside (Product.right (Width+Width) Width)
def left := Product.left Width Width
def right := Product.right Width Width

/-- Byte lanes are in stream order. Within each lane the least
significant bit is pin zero. Only live input bytes are addressable. -/
def payload (port : Layout Width n) (i bit : Nat) : Source n :=
  if h : i<520 ∧ bit<8 then .pin (port.pin ⟨11+8*i+bit,by change _<4171; omega⟩) else .literal false

def row (count : Nat) (data : Nat → Nat → Source n) (i : Fin Width) : Source n :=
  if i.val=0 then .literal true else if i.val≤10 then .literal (count.testBit (i.val-1))
  else if (i.val-11)/8<count then data ((i.val-11)/8) ((i.val-11)%8) else .literal false

def outputNumber (size byte bit : Nat) := 8*(size-1-byte)+bit

def digit (size offset bits out : Nat) (i j : Nat) : Source (Width+Width) :=
  let z := outputNumber out i j
  if z<bits then
    let bit := 8*size-offset-bits+z
    payload left (size-1-bit/8) (bit%8)
  else .literal false

def sliced (size off bits out : Nat) := row out (digit size off bits out)

def digits (size off bits count : Nat) :=
  row count fun i j => digit size (off+bits*i) bits 1 0 j

def numeric (side : Layout Width (Width+Width)) (size bit : Nat) : Source (Width+Width) :=
  if bit<8*size then payload side (size-1-bit/8) (bit%8) else .literal false

def joined (a b shift out : Nat) := row out fun byte pin =>
  let bit := outputNumber out byte pin
  if bit<shift then numeric right b bit else numeric left a (bit-shift)

def zeroAbove (t : Layout (Width+Width) m) (side : Layout Width (Width+Width))
    (size limit : Nat) (next : Plan m) : Plan m :=
  ((List.range (8*size)).drop limit).foldr (fun i tail => match numeric side size i with
    | .pin p => .branch (t.pin p) WalkValue.fail tail
    | .literal _ => tail) next

def emit (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs)
    (dst : Nat) (map : RowSource (Width+Width)) : Plan m :=
  ((inputs t).loadPlan (output t) map).seq (WalkValue.write st (output t) (by omega) dst)

/-- The decoded length can be smaller than the backing pin array. -/
def programSlice (p : WalkPayload.Ports n m bs cs) (stack : 0<bs)
    (length : Fin 64 → Fin m) (capacity : Nat) (dst : Fin 16) (start count : Nat) : Plan m :=
  .word length capacity fun available =>
    if start + count ≤ available then WalkPayload.putRow p stack dst (LiteralRow.pins p.code start count)
    else WalkValue.fail

/-- SIZE PROGRAM reads the admitted program length, including its directory. -/
def sizeProgram (p : WalkPayload.Ports n m bs cs) (stack : 0<bs)
    (length : Fin 64 → Fin m) (capacity : Nat) (dst : Fin 16) : Plan m :=
  .word length capacity fun available =>
    WalkPayload.putRow p stack dst (constant (ReleaseWords.word available))

/-- Resolve the ordinal before charging. PROGRAM reads use the authenticated
leaf length and scalar reads use the selected value's length. -/
def slice (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs)
    (fee : Fee m) (program : Fin 16 → Nat → Nat → Plan m) (dst : Fin 16)
    (spec : ReleaseSliceFields.Fields) : Plan m :=
  let take := fun (ord : Nat) =>
    let start := spec.start + ord * spec.length
    if 0 < spec.width ∧ spec.width ≤ 520 then
      (fee.plan (VM.units spec.width)).seq (
        if spec.program then program dst start spec.length
        else if spec.width ≤ 255 then
          let a := (inputs t).inside left
          WalkValue.source st a short fee spec.selector.toNat (.word (rowSize a.pin) 520 fun size =>
            let unit := if spec.bytes then 8 else 1
            let offset := start * unit
            let bits := spec.length * unit
            if bits ≤ 8*spec.width ∧ offset+bits ≤ 8*size then
              emit st t short dst.val (sliced size offset bits spec.width)
            else WalkValue.fail)
        else WalkValue.fail)
    else WalkValue.fail
  if spec.indexed then .branch (st.pin (StoreFrame.ordinalPresent bs cs))
    (.word (st.pin ∘ StoreFrame.ordinal bs cs) 255 take) WalkValue.fail else take 0

def sliceFields (code : UlebSelect.BytePins m) (pc : Nat) (form : ReleaseSliceFields.Form)
    (next : ReleaseSliceFields.Fields → Plan m) : Plan m :=
  let decode := fun raw => match ReleaseSliceFields.decode form raw with
    | some spec => next spec
    | none => WalkValue.fail
  .word (code pc) 255 fun a => .word (code (pc+1)) 255 fun b =>
    .word (code (pc+2)) 255 fun c =>
      let triple := [a.toUInt8,b.toUInt8,c.toUInt8]
      if ReleaseSliceFields.size form = 3 then decode triple
      else .word (code (pc+3)) 255 fun d => decode (triple ++ [d.toUInt8])

def splitDigits (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs)
    (fee : Fee m) (code : UlebSelect.BytePins m) (dst pc : Nat) : Plan m :=
  let a := (inputs t).inside left
  .word (code (pc+1)) 255 fun hi => .word (code (pc+2)) 255 fun lo =>
    let fields := ReleaseDigitFields.decode hi.toUInt8 lo.toUInt8
    let bits := fields.width.toNat
    let n := fields.count
    WalkValue.source st a short fee fields.source.toNat (.word (rowSize a.pin) 520 fun size =>
      .word (code (pc+3)) 255 fun off =>
        if off+bits*n≤8*size then
          (fee.plan n).seq (emit st t short dst (digits size off bits n)) else WalkValue.fail)

def joinBits (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs)
    (fee : Fee m) (code : UlebSelect.BytePins m) (dst pc : Nat) : Plan m :=
  let a := (inputs t).inside left
  let b := (inputs t).inside right
  .word (code (pc+1)) 255 fun x => WalkValue.source st a short fee x
    (.word (code (pc+2)) 255 fun y => WalkValue.source st b short fee y
      (.word (rowSize a.pin) 8 fun asize => .word (rowSize b.pin) 8 fun bsize =>
        .word (code (pc+3)) 64 fun shift => .word (code (pc+4)) 8 fun out =>
          if out=0 then WalkValue.fail else
          zeroAbove (inputs t) left asize (8*out-shift) (zeroAbove (inputs t) right bsize (min shift (8*out))
            (emit st t short dst (joined asize bsize shift out)))))

def plan (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m)
    (product : Layout ProductALU.width m) (short : 8≤bs)
    (fee : Fee m) (code : UlebSelect.BytePins m) (program : Fin 16 → Nat → Nat → Plan m)
    (size : Fin 16 → Plan m) (next : UInt8 → Nat → Nat → Plan m)
    (h : UInt8) (pc len : Nat) : Plan m :=
  let dst := h.toNat%16
  match h.toNat/16 with
  | 3 => if len=4 then sliceFields code (pc+1) .short
      (slice st t short fee program ⟨dst,Nat.mod_lt _ (by decide)⟩) else WalkValue.fail
  | 11 => .word (code (pc+1)) 255 fun kind =>
      match ReleaseSliceFields.policyForm kind.toUInt8 with
      | some form => if len=6 then sliceFields code (pc+2) form
          (slice st t short fee program ⟨dst,Nat.mod_lt _ (by decide)⟩) else WalkValue.fail
      | none => if ReleaseProduct.handles kind.toUInt8 then
          ProductALU.plan st product short fee code dst kind.toUInt8 pc len
        else if kind.toUInt8=11 then
          if len=3 then size ⟨dst,Nat.mod_lt _ (by decide)⟩ else WalkValue.fail
        else next h pc len
  | 4 => if len=5 then joinBits st t short fee code dst pc else WalkValue.fail
  | 9 => if len=4 then splitDigits st t short fee code dst pc else WalkValue.fail
  | _ => next h pc len

end RegScript.NanoBase.WalkFields
