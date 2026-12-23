import RegScript.Nano.Values.ReductionFold
import RegScript.Nano.Walk.Fields

namespace RegScript.NanoBase.WalkReduction
open OperandFrame ControlBranch ReleaseReduction

def highPins (w : Layout width m) (size : Nat) (j : Fin (32-8*size)) :=
  (sum w).pin ⟨8*size+j.val,by have := j.isLt;omega⟩

def outputBit (n byte pin : Nat) : Source 32 :=
  let bit := 8*(n-1-byte)+pin
  if h : bit<32 then .pin ⟨bit,h⟩ else .literal false

/-- Reject any nonzero bits above the requested output width. -/
def finish (st : Layout (StoreFrame.size bs cs) m) (row : Layout Width m) (work : Layout width m)
    (short : 8≤bs) (dst size : Nat) : Plan m :=
  .word (highPins work size) 0 fun _ =>
    (Plan.action ((sum work).load row (WalkFields.row size (outputBit size)) (List.finRange Width))).seq
      (WalkValue.write st row (by omega) dst)

def compute (st : Layout (StoreFrame.size bs cs) m) (fields : Layout WalkFields.width m)
    (work : Layout width m) (short : 8≤bs) (dst : Nat) (rhs flags : UInt8) : Plan m :=
  let a := (WalkFields.inputs fields).inside WalkFields.left
  let b := (WalkFields.inputs fields).inside WalkFields.right
  let imm := if flags.toNat < 128 then some rhs else none
  .word (rowSize a.pin) 520 fun len =>
    let body := match decode (flags.toNat / 8 % 16) with
      | none => WalkValue.fail
      | some mode =>
        (Plan.action (accumulate a b work mode imm len)).seq
          (finish st (WalkFields.output fields) work short dst (flags.toNat % 8 + 1))
    if flags.toNat < 128 then body else
      .word (rowSize b.pin) 520 fun n => if n=len then body else WalkValue.fail

def plan (code : UlebSelect.BytePins m) (st : Layout (StoreFrame.size bs cs) m)
    (fields : Layout WalkFields.width m) (work : Layout width m) (short : 8≤bs) (fee : Fee m)
    (h : UInt8) (pc len : Nat) : Plan m :=
  if len=4 then
    .word (code (pc+1)) 255 fun lhs =>
    .word (code (pc+2)) 255 fun rhs =>
    .word (code (pc+3)) 255 fun flags =>
      let next := compute st fields work short (h.toNat%16) rhs.toUInt8 flags.toUInt8
      let a := (WalkFields.inputs fields).inside WalkFields.left
      let b := (WalkFields.inputs fields).inside WalkFields.right
      WalkValue.source st a short fee lhs
        (if flags < 128 then next else WalkValue.source st b short fee rhs next)
  else WalkValue.fail

end RegScript.NanoBase.WalkReduction
