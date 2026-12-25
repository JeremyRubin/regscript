import WalkLongModel

/-! The long program form splits a 32-bit field. The other two forms
  share width inference before checking the encoding's minimality. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch ReleaseSliceFields

def programArgs (op : Alu) (w : Registers) (ptr a b c d : Nat) :=
  let delta := op.plus (w 19) (2^64-23)
  let t := put (put (put w 11 (op.plus 0 0)) 10 ptr) 19 delta
  let t := put (put t 22 (op.plus 0 1)) 12 (op.ltU delta 1)
  put (put (put (put t 13 a) 14 b) 15 c) 10 d

def programFields (op : Alu) (w : Registers) :=
  let hi := op.join (op.left (w 14) 8) (op.left (w 13) 16)
  let lo := LongSlice.lower op (w 15)
  let start := op.join hi (op.mask (w 15) 252)
  let len := op.join lo (w 10)
  let small := op.ltU hi 1024
  let more := op.ltU 0 lo
  let t := put (put (put w 13 (op.left (w 13) 16)) 14 (op.left (w 14) 8)) 16 (op.mask (w 15) 252)
  let t := put (put (put t 15 (op.left (w 15) 62)) 13 hi) 15 lo
  let t := put (put (put t 14 start) 20 len) 10 small
  let t := put (put t 13 more) 21 (op.right start 2)
  let t := put (put t 14 (op.xor small 1)) 14 (op.join (op.xor small 1) more)
  put (put t 13 (op.plus 0 1)) 18 (op.plus len 0)

def shortArgs (op : Alu) (w : Registers) (ptr a c : Nat) :=
  put (put (put (put w 14 ptr) 13 (op.signed 8 a)) 18 c) 10 (op.plus c 0)

def prefixFields (op : Alu) (w : Registers) (b : Nat) :=
  let t := put (put w 22 (op.right (w 13) 63)) 21 b
  let t := put (put t 11 (op.mask (w 13) (w 11))) 12 (op.left (w 13) 56)
  put t 12 (op.right (op.left (w 13) 56) 62)

def implicitWidth (op : Alu) (w : Registers) :=
  let masked := op.mask (w 13) (2^64-65)
  let tag := op.right (op.left (w 13) 58) 62
  let t := put (put (put w 14 masked) 15 (op.left (w 13) 58)) 13 (op.plus masked 113)
  put (put (put t 15 tag) 14 (op.ltU tag 1)) 20 (op.plus (w 10) 0)

def shortFields (op : Alu) (w : Registers) :=
  let width := op.addWord (w 20) 0
  let usual := op.addWord (w 10) 0
  let diff := op.xor width usual
  let explicit := op.ltU 0 diff
  let t := put (put (put w 13 (op.ltU (w 13) 1)) 15 width) 10 usual
  put (put (put t 10 diff) 10 explicit) 14 (op.join (w 14) explicit)

def explicitWidth (op : Alu) (w : Registers) (d : Nat) :=
  put (put (put w 20 d) 13 (op.plus 0 14)) 14 (op.plus 0 1)

def smallWidth (op : Alu) (w : Registers) :=
  let bit := op.right (op.plus 0 276) (w 20 % 64)
  put (put (put w 10 (op.plus 0 276)) 10 bit) 10 (op.mask bit 1)

structure DecodeCode (code : List Insn) (slice : Nat) : Prop where
  taken : ∀ w, runSegment code rv 1 (slice+23) w =
    if w 10 = 0 then .tail (address (slice+140)) w else .tail (address (slice+24)) w
  inputs : ∀ op w, runSegment code op 9 (slice+24) w =
    .read 8 (op.plus (w 2) 0) fun ptr =>
    .read 1 (op.plus ptr 0) fun a =>
    .read 1 (op.plus ptr 1) fun b =>
    .read 1 (op.plus ptr 2) fun c =>
    .read 1 (op.plus ptr 3) fun d =>
      .tail (address (slice+33)) (programArgs op w ptr a b c d)
  program : ∀ op w, runSegment code op 16 (slice+33) w =
    .tail (address (slice+100)) (programFields op w)
  present : ∀ w, runSegment code rv 1 (slice+56) w =
    if w 10 = 0 then .tail (address (slice+140)) w else .tail (address (slice+57)) w
  flags : ∀ op w, runSegment code op 5 (slice+57) w =
    .read 8 (op.plus (w 2) 0) fun ptr =>
    .read 1 (op.plus ptr 0) fun a =>
    .read 1 (op.plus ptr 2) fun c =>
      let t := shortArgs op w ptr a c
      if op.signedKey (t 13) < op.signedKey 0 then .tail (address (slice+65)) t
      else .tail (address (slice+62)) t
  empty : ∀ w, runSegment code rv 1 (slice+62) w =
    if w 18 = 0 then .tail (address (slice+69)) w else .tail (address (slice+63)) w
  roundUp : ∀ op w, runSegment code op 2 (slice+63) w =
    let n := op.plus (w 18) 7
    .tail (address (slice+65)) (put (put w 10 n) 10 (op.right n 3))
  unit : ∀ op w, runSegment code op 1 (slice+69) w =
    .tail (address (slice+70)) (put w 10 (op.plus 0 1))
  mode : ∀ op w, runSegment code op 2 (slice+65) w =
    let t := put w 15 (op.plus 0 48)
    if t 19 = t 15 then .tail (address (slice+72)) t else .tail (address (slice+67)) t
  unitMode : ∀ op w, runSegment code op 2 (slice+70) w =
    let t := put w 15 (op.plus 0 48)
    if t 19 ≠ t 15 then .tail (address (slice+67)) t else .tail (address (slice+72)) t
  longMask : ∀ op w, runSegment code op 2 (slice+67) w =
    .tail (address (slice+73)) (put w 11 (op.plus 0 63))
  shortMask : ∀ op w, runSegment code op 1 (slice+72) w =
    .tail (address (slice+73)) (put w 11 (op.plus 0 15))
  fields : ∀ op w, runSegment code op 6 (slice+73) w =
    .read 1 (op.plus (w 14) 1) fun b =>
      let t := prefixFields op w b
      if t 19 ≠ t 15 then .tail (address (slice+95)) t else .tail (address (slice+79)) t
  implicit : ∀ op w, runSegment code op 7 (slice+79) w =
    let t := implicitWidth op w
    if t 15 = 0 then .tail (address (slice+88)) t else .tail (address (slice+86)) t
  power : ∀ op w, runSegment code op 2 (slice+86) w =
    .tail (address (slice+88))
      (put (put w 16 (op.plus 0 1)) 20 (op.leftWord (op.plus 0 1) (w 15)))
  short : ∀ op w, runSegment code op 7 (slice+88) w =
    .tail (address (slice+100)) (shortFields op w)
  explicit : ∀ op w, runSegment code op 4 (slice+95) w =
    .read 1 (op.plus (w 14) 3) fun d =>
      let t := explicitWidth op w d
      if t 13 ≥ t 11 then .tail (address (slice+132)) t else .tail (address (slice+99)) t
  scalar : ∀ op w, runSegment code op 1 (slice+99) w =
    .tail (address (slice+100)) (put w 13 (op.plus 0 0))
  same : ∀ w, runSegment code rv 1 (slice+132) w =
    if w 10 = w 20 then .tail (address (slice+140)) w else .tail (address (slice+133)) w
  large : ∀ op w, runSegment code op 3 (slice+133) w =
    let t := put (put w 10 (op.plus 0 8)) 13 (op.plus 0 0)
    if t 10 < t 20 then .tail (address (slice+100)) t else .tail (address (slice+136)) t
  small : ∀ op w, runSegment code op 4 (slice+136) w =
    let t := smallWidth op w
    if t 10 = 0 then .tail (address (slice+100)) t else .tail (address (slice+140)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
