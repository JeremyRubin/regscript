import ExecSegmentSelectCode

/-! A plural pop shortens bank zero once, then emits spans in forward
  order. Each ring lookup increments the shared count before emission. -/
namespace RegScript.RV64.SailProof.SegmentOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def rowRegs (op : Alu) (w : Registers) (off cap first stride lengths : Nat) :=
  let t := put (put w 5 (op.subWord (w 14) (w 11))) 14 off
  let t := put (put t 15 (op.signed 32 cap)) 6 (op.signed 32 first)
  put (put t 16 stride) 17 lengths

def suffixRegs (op : Alu) (w : Registers) :=
  put (put w 5 (op.addWord (w 5) (w 6))) 6 (op.addWord (w 16) 0)

def ringIndex (op : Alu) (i cap : Nat) :=
  op.subWord i (op.mask (op.plus (op.ltU i cap) (2^64-1)) cap)

def ringRegs (op : Alu) (w : Registers) (j arena : Nat) :=
  let lt := op.ltU (w 5) (w 15)
  let mask := op.plus lt (2^64-1)
  let wrap := op.mask mask (w 15)
  let index := op.subWord (w 5) wrap
  let origin := op.plus arena (w 14)
  let prod := op.mul index (w 16)
  let word := op.left prod 32
  let bytes := op.right word 32
  let t := put (put (put w 7 j) 28 arena) 29 lt
  let t := put (put (put t 29 mask) 29 wrap) 29 index
  let t := put (put t 30 (op.plus j 1)) 28 origin
  let t := put (put (put t 30 prod) 30 word) 30 bytes
  put t 28 (op.plus origin bytes)

def tableRegs (op : Alu) (w : Registers) (size : Nat) :=
  let x := op.left (w 29) 32
  let y := op.right x 31
  put (put (put (put w 29 x) 29 y) 29 (op.plus (w 17) y)) 29 size

def prefixRegs (op : Alu) (w : Registers) (hi lo : Nat) :=
  let x := op.left hi 8
  let t := put (put (put w 29 hi) 30 lo) 29 x
  put (put t 29 (op.join x lo)) 28 (op.plus (w 28) 2)

def emitRegs (op : Alu) (w : Registers) :=
  let off := op.left (w 7) 4
  let t := put (put w 7 off) 11 (op.addWord (w 11) (2^64-1))
  put (put t 7 (op.plus (w 12) off)) 5 (op.addWord (w 5) 1)

structure PluralCode (code : List Insn) (start : Nat) : Prop where
  pool : ∀ op w, runSegment code op 1 (start+7) w =
    .read 8 (op.plus (w 10) 344) fun p =>
      .tail (address (start+8)) (put w 10 p)
  rows : ∀ op w, runSegment code op 2 (start+8) w =
    .read 4 (op.plus (w 10) 1540) fun n =>
      let t := put w 14 (op.signed 32 n)
      if t 14 = 0 then .tail (address (start+65)) t else .tail (address (start+10)) t
  limit : ∀ op w, runSegment code op 5 (start+10) w =
    .read 8 (op.plus (w 13) 0) fun used =>
      let k := op.plus (w 11) (2^64-127)
      let t := put (put (put (put w 14 used) 11 k) 14 (op.plus used k)) 15 (op.plus 0 64)
      if t 15 < t 14 then .tail (address (start+65)) t else .tail (address (start+15)) t
  available : ∀ op w, runSegment code op 2 (start+15) w =
    .read 4 (op.plus (w 10) 12) fun n =>
      let t := put w 14 (op.signed 32 n)
      if t 14 < w 11 then .tail (address (start+65)) t else .tail (address (start+17)) t
  shorten : ∀ op w, runSegment code op 7 (start+17) w =
    .read 4 (op.plus (w 10) 0) fun off =>
    .read 4 (op.plus (w 10) 4) fun cap =>
    .read 4 (op.plus (w 10) 8) fun first =>
    .read 4 (op.plus (w 10) 20) fun stride =>
    .read 8 (op.plus (w 10) 1560) fun lengths =>
      let t := rowRegs op w off cap first stride lengths
      .write 4 (op.plus (w 10) 12) (op.low (t 5)) (.tail (address (start+24)) t)
  beginLoop : ∀ op w, runSegment code op 3 (start+24) w =
    .tail (address (start+38)) (suffixRegs op w)
  table : ∀ op w, runSegment code op 4 (start+27) w =
    .read 2 (op.plus (op.plus (w 17) (op.right (op.left (w 29) 32) 31)) 0) fun size =>
      .tail (address (start+31)) (tableRegs op w size)
  emit : ∀ op w, runSegment code op 7 (start+31) w =
    let t := emitRegs op w
    .write 8 (op.plus (t 7) 0) (w 28) <|
    .write 8 (op.plus (t 7) 8) (w 29) <|
      if t 11 = 0 then .tail (address (start+76)) t else .tail (address (start+38)) t
  slot : ∀ op w, runSegment code op 14 (start+38) w =
    .read 8 (op.plus (w 13) 0) fun used =>
    .read 8 (op.plus (w 10) 1584) fun arena =>
      let t := ringRegs op w used arena
      .write 8 (op.plus (w 13) 0) (op.plus used 1) <|
        if w 17 ≠ 0 then .tail (address (start+27)) t else .tail (address (start+52)) t
  width : ∀ op w, runSegment code op 2 (start+52) w =
    .read 4 (op.plus (w 10) 16) fun size =>
      let t := put w 29 (op.signed 32 size)
      if w 6 ≠ t 29 then .tail (address (start+56)) t else .tail (address (start+54)) t
  fixed : ∀ op w, runSegment code op 2 (start+54) w =
    .tail (address (start+31)) (put w 29 (op.plus (w 16) 0))
  prefixed : ∀ op w, runSegment code op 6 (start+56) w =
    .read 1 (op.plus (w 28) 1) fun hi =>
    .read 1 (op.plus (w 28) 0) fun lo =>
      .tail (address (start+31)) (prefixRegs op w hi lo)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
