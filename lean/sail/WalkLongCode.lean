import WalkSliceScan
import WalkPolicySwitch

/-! The packed scalar and program SLICE forms share the short form's
  stack and epilogue. Each reads four bytes after the kind. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace LongSlice

open Slice

def arguments (op : Alu) (w : Registers) :=
  put (put (put w 10 (op.plus (w 11) 0)) 12 (op.plus (w 2) 24)) 11 (op.plus (w 13) 0)

structure Entry (code : List Insn) (start site : Nat) : Prop where
  mode : ∀ w, runSegment code rv 1 (start+286) w =
    if w 14 = 0 then .tail (address (start+445)) w else .tail (address (start+287)) w
  setup : ∀ op w, runSegment code op 5 (start+287) w =
    runSegment code op 2 (start+290) (arguments op w)
  call : Replay.callTarget code (start+290) = some (address site)
  back : ∀ w, runSegment code rv 1 (start+292) w = .tail (address (start+545)) w

def unpack (op : Alu) (w : Registers) :=
  let masked := op.mask (w 12) (2^64-65)
  let wide := op.left (w 12) 57
  let high := op.left (w 12) 56
  let t := put (put (put w 15 (op.mask (w 12) (w 15))) 5 masked) 6 wide
  let t := put (put t 7 high) 5 (op.xor masked (2^64-113))
  put (put t 6 (op.right wide 63)) 7 (op.right high 63)

def explicit (op : Alu) (w : Registers) (width : Nat) :=
  put (put (put w 12 width) 13 (op.plus 0 14)) 11 (op.plus 0 1)

structure Scalar (code : List Insn) (site : Nat) : Prop where
  select : ∀ op w, runSegment code op 2 (site+64) w =
    .tail (address (site+67)) (put w 15 (op.plus 0 63))
  unpack : ∀ op w, runSegment code op 7 (site+67) w =
    .tail (address (site+74)) (LongSlice.unpack op w)
  store : ∀ op w, runSegment code op 5 (site+98) w =
    .read 1 (op.plus (w 11) 3) fun width =>
      let t := explicit op w width
      .write 4 (op.plus (w 8) 8) (op.low width) <|
        if op.plus 0 14 < w 15 then .tail (address (site+105)) t
        else .tail (address (site+103)) t
  usual : ∀ w, runSegment code rv 1 (site+103) w =
    if w 10 ≠ w 12 then .tail (address (site+111)) w else .tail (address (site+104)) w
  large : ∀ op w, runSegment code op 2 (site+111) w =
    let t := put w 10 (op.plus 0 8)
    if op.plus 0 8 < w 12 then .tail (address (site+105)) t
    else .tail (address (site+113)) t
  small : ∀ op w, runSegment code op 3 (site+113) w =
    .tail (address (site+105))
      (put (put w 10 (op.plus 0 235)) 11 (op.right (op.plus 0 235) (w 12 % 64)))

def fields (op : Alu) (w : Registers) (ptr f x b d : Nat) :=
  let delta := op.plus (w 9) (2^64-23)
  let t := put (put (put (put w 10 ptr) 9 delta) 11 (op.plus 0 1)) 12 (op.ltU delta 1)
  put (put (put (put t 13 f) 14 x) 15 b) 10 d

def upper (op : Alu) (f x : Nat) := op.join (op.left f 16) (op.left x 8)
def lower (op : Alu) (b : Nat) := op.right (op.left b 62) 54

def decode (op : Alu) (w : Registers) :=
  let hi := upper op (w 13) (w 14)
  let lo := lower op (w 15)
  let offset := op.join hi (op.mask (w 15) 252)
  let t := put (put (put w 11 (op.plus 0 256)) 13 (op.left (w 13) 16)) 14 (op.left (w 14) 8)
  let t := put (put (put t 13 hi) 12 (op.mask (w 15) 252)) 15 (op.left (w 15) 62)
  let t := put (put (put t 15 lo) 12 offset) 10 (op.join lo (w 10))
  let t := put (put t 13 (op.ltU hi 1024)) 14 (op.ltU 0 lo)
  put (put t 12 (op.right offset 2)) 13 (op.xor (op.ltU hi 1024) 1)

structure Program (code : List Insn) (site take : Nat) : Prop where
  args : ∀ op w, runSegment code op 4 (site+9) w =
    runSegment code op 2 (site+11) (put (put w 11 (op.plus 0 4)) 12 (op.plus (w 2) 8))
  call : Replay.callTarget code (site+11) = some (address take)
  test : ∀ w, runSegment code rv 1 (site+13) w =
    if w 10 = 0 then .tail (address (site+104)) w else .tail (address (site+14)) w
  load : ∀ op w, runSegment code op 8 (site+14) w =
    .read 8 (op.plus (w 2) 8) fun ptr =>
    .read 1 (op.plus ptr 0) fun f =>
    .read 1 (op.plus ptr 1) fun x =>
    .read 1 (op.plus ptr 2) fun b =>
    .read 1 (op.plus ptr 3) fun d =>
      .tail (address (site+22)) (fields op w ptr f x b d)
  flags : ∀ op w, runSegment code op 2 (site+22) w =
    (.write 1 (op.plus (w 8) 14) (op.byte (w 12)) <|
    .write 1 (op.plus (w 8) 15) (op.byte (w 11)) <|
      .tail (address (site+24)) w)
  decode : ∀ op w, runSegment code op 13 (site+24) w =
    .tail (address (site+37)) (LongSlice.decode op w)
  store : ∀ op w, runSegment code op 6 (site+37) w =
    (.write 4 (op.plus (w 8) 0) (op.low (w 12)) <|
    .write 4 (op.plus (w 8) 4) (op.low (w 10)) <|
    .write 4 (op.plus (w 8) 8) (op.low (w 10)) <|
    .write 2 (op.plus (w 8) 12) (op.half (w 11)) <|
      .tail (address (site+105)) (put w 11 (op.join (w 13) (w 14))))

structure Long (text : List Nat) (start site take : Nat) : Prop where
  reader : Slice.Reader text start site take
  entry : Entry (loadLinked text 0) start site
  scalar : Scalar (loadLinked text 0) site
  program : Program (loadLinked text 0) site take

end LongSlice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
