import ExecSliceFrame
import SourceBorrow

/-! Packed bit slices emit the partial high byte first. The branch
  at +319 only reads a second byte for a field crossing an input
  byte boundary. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace BitsCode

def setup (op : Alu) (w : Registers) (ptr : Nat) :=
  let buf := op.plus (w 2) 8
  let t := put (put w 10 ptr) 11 buf
  let t := put (put t 19 (op.plus buf (w 19))) 11 (op.plus buf (w 18))
  put (put t 12 (op.plus 0 8)) 13 (op.plus 0 (2^64-1))

def atByte (op : Alu) (w : Registers) :=
  let idx := op.shift (w 21) 3
  put (put w 16 idx) 16 (op.plus (w 10) idx)

def loaded (op : Alu) (w : Registers) (val : Nat) :=
  let off := op.mask (w 21) 7
  let t := put (atByte op w) 15 val
  put (put t 17 off) 17 (op.minus (w 12) off)

def single (op : Alu) (w : Registers) :=
  let shift := op.subWord (w 17) (w 14)
  put (put w 16 shift) 15 (op.shift (w 15) shift)

def spanning (op : Alu) (w : Registers) (val : Nat) :=
  let extra := op.subWord (w 14) (w 17)
  let shift := op.subWord (w 12) extra
  let t := put (put w 16 val) 17 extra
  let t := put (put t 15 (op.leftWord (w 15) extra)) 17 shift
  let t := put t 16 (op.shift val shift)
  put t 15 (op.join (t 16) (t 15))

def masked (op : Alu) (w : Registers) :=
  let ones := op.leftWord (w 13) (w 14)
  let mask := op.xor ones (2^64-1)
  let t := put (put w 16 ones) 21 (op.plus (w 14) (w 21))
  put (put t 16 mask) 15 (op.mask (w 15) mask)

def advance (op : Alu) (w : Registers) :=
  let t := put (masked op w) 19 (op.plus (w 19) 1)
  put t 25 (op.subWord (w 25) (w 14))

end BitsCode

open BitsCode in
structure BitsCode (code : List Insn) (slice : Nat) : Prop where
  empty : ∀ w, runSegment code rv 1 (slice+289) w =
    if w 19 ≥ w 18 then .tail (address (slice+323)) w else .tail (address (slice+290)) w
  init : ∀ op w, runSegment code op 7 (slice+290) w =
    .read 8 (op.plus (w 2) 264) fun ptr =>
      .tail (address (slice+311)) (setup op w ptr)
  count : ∀ op w, runSegment code op 2 (slice+311) w =
    let t := put w 14 (op.mask (w 25) 7)
    if t 14 ≠ 0 then .tail (address (slice+314)) t else .tail (address (slice+313)) t
  full : ∀ op w, runSegment code op 1 (slice+313) w =
    .tail (address (slice+314)) (put w 14 (op.plus 0 8))
  read : ∀ op w, runSegment code op 6 (slice+314) w =
    .read 1 (op.plus (atByte op w 16) 0) fun val =>
      let t := loaded op w val
      if t 17 < t 14 then .tail (address (slice+297)) t else .tail (address (slice+320)) t
  one : ∀ op w, runSegment code op 3 (slice+320) w =
    .tail (address (slice+303)) (single op w)
  two : ∀ op w, runSegment code op 6 (slice+297) w =
    .read 1 (op.plus (w 16) 1) fun val =>
      .tail (address (slice+303)) (spanning op w val)
  store : ∀ op w, runSegment code op 8 (slice+303) w =
    .write 1 (op.plus (w 19) 0) (op.byte (masked op w 15)) (
      let t := advance op w
      if t 19 = t 11 then .tail (address (slice+323)) t else .tail (address (slice+311)) t)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
