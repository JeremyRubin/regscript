import RegScript.NanoWalkValue
import RegScript.NanoLiteralRow

namespace RegScript.NanoBase.WalkFields
open OperandFrame ControlBranch

abbrev width := (Width+Width)+Width
private def inputs (t : Layout width m) := t.inside (Product.left (Width+Width) Width)
private def output (t : Layout width m) := t.inside (Product.right (Width+Width) Width)
private def left := Product.left Width Width
private def right := Product.right Width Width

/-- Byte lanes are in stream order. Within each lane the least
significant bit is pin zero. Only live input bytes are addressable. -/
def payload (port : Layout Width n) (i bit : Nat) : Source n :=
  if h : i<520 ∧ bit<8 then .pin (port.pin ⟨11+8*i+bit,by change _<4171; omega⟩) else .literal false

def row (count : Nat) (data : Nat → Nat → Source n) (i : Fin Width) : Source n :=
  if i.val=0 then .literal true else if i.val≤10 then .literal (count.testBit (i.val-1))
  else if (i.val-11)/8<count then data ((i.val-11)/8) ((i.val-11)%8) else .literal false

private def outputNumber (size byte bit : Nat) := 8*(size-1-byte)+bit

private def digit (size offset bits out : Nat) (i j : Nat) : Source (Width+Width) :=
  let z := outputNumber out i j
  if z<bits then
    let bit := 8*size-offset-bits+z
    payload left (size-1-bit/8) (bit%8)
  else .literal false

private def sliced (size off bits out : Nat) := row out (digit size off bits out)

private def digits (size off bits count : Nat) :=
  row count fun i j => digit size (off+bits*i) bits 1 0 j

private def numeric (side : Layout Width (Width+Width)) (size bit : Nat) : Source (Width+Width) :=
  if bit<8*size then payload side (size-1-bit/8) (bit%8) else .literal false

private def joined (a b shift out : Nat) := row out fun byte pin =>
  let bit := outputNumber out byte pin
  if bit<shift then numeric right b bit else numeric left a (bit-shift)

private def zeroAbove (t : Layout (Width+Width) m) (side : Layout Width (Width+Width))
    (size limit : Nat) (next : Plan m) : Plan m :=
  ((List.range (8*size)).drop limit).foldr (fun i tail => match numeric side size i with
    | .pin p => .branch (t.pin p) WalkValue.fail tail
    | .literal _ => tail) next

private def emit (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs)
    (dst : Nat) (map : RowSource (Width+Width)) : Plan m :=
  (Plan.action ((inputs t).load (output t) map (List.finRange Width))).seq (WalkValue.write st (output t) (by omega) dst)

private def slice (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs)
    (fee : Nat → Body m) (code : UlebSelect.BytePins m) (dst pc : Nat) : Plan m :=
  .word (code (pc+1)) 255 fun flags =>
    let a := (inputs t).inside left
    WalkValue.source st a short fee (flags%64) (.word (rowSize a.pin) 520 fun size =>
      .word (code (pc+2)) 255 fun start => .word (code (pc+3)) 255 fun len => .word (code (pc+4)) 255 fun out =>
        let unit := if flags≥128 then 8 else 1
        let take := fun ord =>
          let offset := (start+ord*len)*unit
          let bits := len*unit
          if out>0 ∧ bits≤8*out ∧ offset+bits≤8*size then
            (Plan.action (fee (VM.units out))).seq (emit st t short dst (sliced size offset bits out))
          else WalkValue.fail
        if flags%128≥64 then .branch (st.pin (StoreFrame.ordinalPresent bs cs))
          (.word (st.pin ∘ StoreFrame.ordinal bs cs) 255 take) WalkValue.fail else take 0)

private def splitDigits (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs)
    (fee : Nat → Body m) (code : UlebSelect.BytePins m) (dst pc : Nat) : Plan m :=
  let a := (inputs t).inside left
  .word (code (pc+1)) 255 fun sel =>
    WalkValue.source st a short fee sel (.word (rowSize a.pin) 520 fun size =>
      .word (code (pc+2)) 255 fun off => .word (code (pc+3)) 8 fun bits => .word (code (pc+4)) 64 fun n =>
        if 0<bits ∧ 0<n ∧ off+bits*n≤8*size then
          (Plan.action (fee n)).seq (emit st t short dst (digits size off bits n)) else WalkValue.fail)

private def joinBits (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs)
    (fee : Nat → Body m) (code : UlebSelect.BytePins m) (dst pc : Nat) : Plan m :=
  let a := (inputs t).inside left
  let b := (inputs t).inside right
  .word (code (pc+1)) 255 fun x => WalkValue.source st a short fee x
    (.word (code (pc+2)) 255 fun y => WalkValue.source st b short fee y
      (.word (rowSize a.pin) 8 fun asize => .word (rowSize b.pin) 8 fun bsize =>
        .word (code (pc+3)) 64 fun shift => .word (code (pc+4)) 8 fun out =>
          if out=0 then WalkValue.fail else
          zeroAbove (inputs t) left asize (8*out-shift) (zeroAbove (inputs t) right bsize (min shift (8*out))
            (emit st t short dst (joined asize bsize shift out)))))

def plan (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs)
    (fee : Nat → Body m) (code : UlebSelect.BytePins m) (next : UInt8 → Nat → Nat → Plan m)
    (h : UInt8) (pc len : Nat) : Plan m :=
  let dst := h.toNat%16
  match h.toNat/16 with
  | 3 => if len=5 then slice st t short fee code dst pc else WalkValue.fail
  | 4 => if len=5 then joinBits st t short fee code dst pc else WalkValue.fail
  | 9 => if len=5 then splitDigits st t short fee code dst pc else WalkValue.fail
  | _ => next h pc len

end RegScript.NanoBase.WalkFields
