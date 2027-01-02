import WalkLongModel

/-! The long program form splits a 32-bit field. The compact selector
  uses a six-bit immediate. Other forms share width inference. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch ReleaseSliceFields

def programArgs (op : Alu) (w : Registers) (ptr a b c d : Nat) :=
  let delta := op.plus (w 19) (2^64-23)
  let t := put (put (put w 11 (op.plus 0 0)) 10 ptr) 12 delta
  let t := put (put t 23 (op.plus 0 1)) 12 (op.ltU delta 1)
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
  let t := put (put (put t 14 start) 24 len) 10 small
  let t := put (put t 13 more) 22 (op.right start 2)
  let t := put (put t 14 (op.xor small 1)) 14 (op.join (op.xor small 1) more)
  put (put t 13 (op.plus 0 1)) 20 (op.plus len 0)

def shortArgs (op : Alu) (w : Registers) (ptr a c : Nat) :=
  put (put (put (put w 14 ptr) 13 (op.signed 8 a)) 20 c) 10 (op.plus c 0)

def prefixFields (op : Alu) (w : Registers) (b : Nat) :=
  let t := put (put w 23 (op.right (w 13) 63)) 22 b
  let t := put (put t 11 (op.mask (w 13) (w 11))) 12 (op.left (w 13) 56)
  put t 12 (op.right (op.left (w 13) 56) 62)

def implicitWidth (op : Alu) (w : Registers) :=
  let masked := op.mask (w 13) (2^64-65)
  let tag := op.right (op.left (w 13) 58) 62
  let t := put (put (put w 14 masked) 15 (op.left (w 13) 58)) 13 (op.plus masked 113)
  put (put (put t 15 tag) 14 (op.ltU tag 1)) 24 (op.plus (w 10) 0)

def shortFields (op : Alu) (w : Registers) :=
  let width := op.addWord (w 24) 0
  let usual := op.addWord (w 10) 0
  let diff := op.xor width usual
  let explicit := op.ltU 0 diff
  let t := put (put (put w 13 (op.ltU (w 13) 1)) 15 width) 10 usual
  put (put (put t 10 diff) 10 explicit) 14 (op.join (w 14) explicit)

def explicitWidth (op : Alu) (w : Registers) (d : Nat) :=
  put (put (put w 24 d) 13 (op.plus 0 14)) 14 (op.plus 0 1)

def smallWidth (op : Alu) (w : Registers) :=
  let bit := op.right (op.plus 0 276) (w 24 % 64)
  put (put (put w 10 (op.plus 0 276)) 10 bit) 10 (op.mask bit 1)

def pairRegs (op : Alu) (w : Registers) (ptr a b : Nat) :=
  let tag := op.signed 8 a
  let t := put (put (put w 10 ptr) 13 tag) 11 b
  let t := put (put (put t 12 (op.mask tag 255)) 10 (op.mask tag 48)) 14 (op.mask b 15)
  put t 10 (op.join (t 14) (t 10))

def bitRegs (op : Alu) (w : Registers) :=
  let small := op.ltU (w 12) 64
  let t := put (put (put w 13 small) 16 (op.plus 0 64)) 15 (op.minus 0 small)
  put (put t 14 (op.plus 0 1)) 20 (op.plus (w 10) 0)

def bitFields (op : Alu) (w : Registers) :=
  let t := put (put (put w 23 (op.plus 0 0)) 12 (op.plus 0 0)) 13 (op.plus 0 0)
  put (put (put t 22 (op.mask (w 15) (w 10))) 11 (op.right (w 11) 4)) 24 (op.plus 0 8)

def indexedRegs (op : Alu) (w : Registers) :=
  let len := op.plus (w 10) (2^64-15)
  let t := put (put (put w 20 len) 13 (op.plus 0 191)) 14 (op.ltU (w 12) 192)
  put t 24 (op.plus len 0)

def indexedWidth (op : Alu) (w : Registers) :=
  let round := op.plus (w 10) (2^64-8)
  put (put w 10 round) 24 (op.shift round 3)

def indexedFields (op : Alu) (w : Registers) :=
  let t := put (put (put w 13 (op.plus 0 0)) 22 (op.plus 0 0)) 23 (op.xor (w 14) 1)
  put (put (put t 11 (op.right (w 11) 4)) 12 (op.plus 0 1)) 14 (op.plus 0 1)

structure DecodeCode (code : List Insn) (slice : Nat) : Prop where
  taken : ∀ w, runSegment code rv 1 (slice+25) w =
    if w 10 = 0 then .tail (address (slice+222)) w else .tail (address (slice+26)) w
  inputs : ∀ op w, runSegment code op 9 (slice+26) w =
    .read 8 (op.plus (w 2) 8) fun ptr =>
    .read 1 (op.plus ptr 0) fun a =>
    .read 1 (op.plus ptr 1) fun b =>
    .read 1 (op.plus ptr 2) fun c =>
    .read 1 (op.plus ptr 3) fun d =>
      .tail (address (slice+35)) (programArgs op w ptr a b c d)
  program : ∀ op w, runSegment code op 16 (slice+35) w =
    .tail (address (slice+142)) (programFields op w)
  pair : ∀ w, runSegment code rv 1 (slice+70) w =
    if w 10 = 0 then .tail (address (slice+222)) w else .tail (address (slice+71)) w
  compact : ∀ op w, runSegment code op 8 (slice+71) w =
    .read 8 (op.plus (w 2) 8) fun ptr =>
    .read 1 (op.plus ptr 0) fun a =>
    .read 1 (op.plus ptr 1) fun b =>
      let t := pairRegs op w ptr a b
      if op.signedKey (t 13) < op.signedKey 0 then .tail (address (slice+275)) t
      else .tail (address (slice+79)) t
  bits : ∀ op w, runSegment code op 6 (slice+79) w =
    let t := bitRegs op w
    if t 12 ≥ t 16 then .tail (address (slice+86)) t else .tail (address (slice+85)) t
  single : ∀ op w, runSegment code op 1 (slice+85) w =
    .tail (address (slice+86)) (put w 20 (op.plus 0 1))
  bitResult : ∀ op w, runSegment code op 7 (slice+86) w =
    .tail (address (slice+142)) (bitFields op w)
  indexed : ∀ op w, runSegment code op 5 (slice+275) w =
    let t := indexedRegs op w
    if t 13 < t 12 then .tail (address (slice+282)) t else .tail (address (slice+280)) t
  infer : ∀ op w, runSegment code op 2 (slice+280) w =
    .tail (address (slice+282)) (indexedWidth op w)
  indexedResult : ∀ op w, runSegment code op 7 (slice+282) w =
    .tail (address (slice+142)) (indexedFields op w)
  present : ∀ w, runSegment code rv 1 (slice+98) w =
    if w 10 = 0 then .tail (address (slice+222)) w else .tail (address (slice+99)) w
  flags : ∀ op w, runSegment code op 5 (slice+99) w =
    .read 8 (op.plus (w 2) 8) fun ptr =>
    .read 1 (op.plus ptr 0) fun a =>
    .read 1 (op.plus ptr 2) fun c =>
      let t := shortArgs op w ptr a c
      if op.signedKey (t 13) < op.signedKey 0 then .tail (address (slice+107)) t
      else .tail (address (slice+104)) t
  empty : ∀ w, runSegment code rv 1 (slice+104) w =
    if w 20 = 0 then .tail (address (slice+111)) w else .tail (address (slice+105)) w
  roundUp : ∀ op w, runSegment code op 2 (slice+105) w =
    let n := op.plus (w 20) 7
    .tail (address (slice+107)) (put (put w 10 n) 10 (op.right n 3))
  unit : ∀ op w, runSegment code op 1 (slice+111) w =
    .tail (address (slice+112)) (put w 10 (op.plus 0 1))
  mode : ∀ op w, runSegment code op 2 (slice+107) w =
    let t := put w 15 (op.plus 0 48)
    if t 19 = t 15 then .tail (address (slice+114)) t else .tail (address (slice+109)) t
  unitMode : ∀ op w, runSegment code op 2 (slice+112) w =
    let t := put w 15 (op.plus 0 48)
    if t 19 ≠ t 15 then .tail (address (slice+109)) t else .tail (address (slice+114)) t
  longMask : ∀ op w, runSegment code op 2 (slice+109) w =
    .tail (address (slice+115)) (put w 11 (op.plus 0 63))
  shortMask : ∀ op w, runSegment code op 1 (slice+114) w =
    .tail (address (slice+115)) (put w 11 (op.plus 0 15))
  fields : ∀ op w, runSegment code op 6 (slice+115) w =
    .read 1 (op.plus (w 14) 1) fun b =>
      let t := prefixFields op w b
      if t 19 ≠ t 15 then .tail (address (slice+137)) t else .tail (address (slice+121)) t
  implicit : ∀ op w, runSegment code op 7 (slice+121) w =
    let t := implicitWidth op w
    if t 15 = 0 then .tail (address (slice+130)) t else .tail (address (slice+128)) t
  power : ∀ op w, runSegment code op 2 (slice+128) w =
    .tail (address (slice+130))
      (put (put w 16 (op.plus 0 1)) 24 (op.leftWord (op.plus 0 1) (w 15)))
  short : ∀ op w, runSegment code op 7 (slice+130) w =
    .tail (address (slice+142)) (shortFields op w)
  explicit : ∀ op w, runSegment code op 4 (slice+137) w =
    .read 1 (op.plus (w 14) 3) fun d =>
      let t := explicitWidth op w d
      if t 13 ≥ t 11 then .tail (address (slice+214)) t else .tail (address (slice+141)) t
  scalar : ∀ op w, runSegment code op 1 (slice+141) w =
    .tail (address (slice+142)) (put w 13 (op.plus 0 0))
  same : ∀ w, runSegment code rv 1 (slice+214) w =
    if w 10 = w 24 then .tail (address (slice+222)) w else .tail (address (slice+215)) w
  large : ∀ op w, runSegment code op 3 (slice+215) w =
    let t := put (put w 10 (op.plus 0 8)) 13 (op.plus 0 0)
    if t 10 < t 24 then .tail (address (slice+142)) t else .tail (address (slice+218)) t
  small : ∀ op w, runSegment code op 4 (slice+218) w =
    let t := smallWidth op w
    if t 10 = 0 then .tail (address (slice+142)) t else .tail (address (slice+222)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
