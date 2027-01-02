import WalkBorrow
import WalkSpecial

/-! Only the short SLICE form reaches this helper from packed base
  preflight. The other forms are selected by policy instructions. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Slice

def layout : Helper :=
  ⟨48, 24, [(1,40), (8,32), (9,24)], by decide, by decide, by decide,
    by decide, by decide, by decide⟩

def args (op : Alu) (w : Registers) :=
  put (put (put w 11 (op.plus 0 48)) 10 (op.plus (w 12) 0)) 12 (op.plus (w 2) 24)

def select (op : Alu) (w : Registers) :=
  let t := put (put w 8 (op.plus (w 12) 0)) 9 (op.plus (w 11) 0)
  put (put t 11 (op.mask (w 11) 254)) 12 (op.plus 0 22)

def spanArgs (op : Alu) (w : Registers) :=
  put w 12 (op.plus (w 2) 8)

def inspect (op : Alu) (w : Registers) (len pos : Nat) :=
  put (put (put w 13 len) 12 pos) 11 (op.plus 0 3)

def tagRegs (op : Alu) (w : Registers) (p f : Nat) :=
  let t := put (put w 13 p) 12 (op.plus p (w 12))
  put (put (put t 12 f) 13 (op.mask f 15)) 14 (op.plus 0 15)

def maskRegs (op : Alu) (w : Registers) :=
  put (put w 12 (op.mask (w 12) 176)) 13 (op.plus 0 128)

def raw (op : Alu) (w : Registers) (ptr flags n : Nat) :=
  let t := put (put w 11 ptr) 12 (op.signed 8 flags)
  put (put t 13 n) 10 (op.plus n 0)

def index (op : Alu) (w : Registers) (first : Nat) :=
  put (put (put w 17 first) 14 (op.plus 0 48)) 16 (op.xor (w 9) 48)

def flags (op : Alu) (w : Registers) :=
  let raw := w 12
  let masked := op.mask raw (2^64-65)
  let wide := op.left raw 57
  let high := op.left raw 56
  let t := put (put (put (put w 15 (op.plus 0 15)) 15 (op.mask raw (op.plus 0 15)))
    5 masked) 6 wide
  let t := put (put t 7 high) 5 (op.xor masked (2^64-113))
  put (put t 6 (op.right wide 63)) 7 (op.right high 63)

def program (op : Alu) (w : Registers) :=
  let x := op.join (w 16) (w 5)
  put (put w 13 x) 13 (op.ltU x 1)

def pick (op : Alu) (w : Registers) :=
  let x := op.left (w 12) 58
  let k := op.right x 62
  let t := put (put w 12 x) 13 k
  put (put t 11 (op.ltU k 1)) 12 (op.plus (w 10) 0)

def power (op : Alu) (w : Registers) :=
  put (put w 12 (op.plus 0 1)) 12 (op.leftWord (op.plus 0 1) (w 13))

def compare (op : Alu) (w : Registers) :=
  let width := op.addWord (w 12) 0
  let usual := op.addWord (w 10) 0
  let x := op.xor width usual
  let diff := op.ltU 0 x
  let t := put (put (put (put w 13 width) 10 usual) 10 x) 10 diff
  put t 11 (op.join (w 11) diff)

structure Code (code : List Insn) (start site take : Nat) : Prop where
  args : ∀ op w, runSegment code op 5 (start+513) w =
    runSegment code op 2 (start+516) (Slice.args op w)
  call : Replay.callTarget code (start+516) = some (address site)
  back : ∀ w, runSegment code rv 1 (start+518) w = .tail (address (start+154)) w
  push : layout.prologue code site
  form : ∀ op w, runSegment code op 5 (site+4) w =
    let t := select op w
    if t 11 ≠ t 12 then .tail (address (site+43)) t else .tail (address (site+9)) t
  mode : ∀ op w, runSegment code op 2 (site+43) w =
    let t := put w 11 (op.plus 0 48)
    if w 9 ≠ op.plus 0 48 then .tail (address (site+87)) t else .tail (address (site+45)) t
  scalar : ∀ op w, runSegment code op 1 (site+87) w =
    .tail (address (site+88)) (put w 11 (op.plus 0 4))
  remaining : ∀ op w, runSegment code op 4 (site+45) w =
    .read 8 (op.plus (w 10) 8) fun len =>
    .read 8 (op.plus (w 10) 16) fun pos =>
      let t := inspect op w len pos
      if pos ≥ len then .tail (address (site+88)) t else .tail (address (site+49)) t
  tag : ∀ op w, runSegment code op 6 (site+49) w =
    .read 8 (op.plus (w 10) 0) fun p =>
    .read 1 (op.plus (op.plus p (w 12)) 0) fun f =>
      let t := tagRegs op w p f
      if t 13 ≠ t 14 then .tail (address (site+88)) t else .tail (address (site+55)) t
  mask : ∀ op w, runSegment code op 3 (site+55) w =
    let t := maskRegs op w
    if t 12 = t 13 then .tail (address (site+88)) t else .tail (address (site+58)) t
  span : ∀ op w, runSegment code op 3 (site+88) w =
    runSegment code op 2 (site+89) (spanArgs op w)
  borrow : Replay.callTarget code (site+89) = some (address take)
  test : ∀ w, runSegment code rv 1 (site+91) w =
    if w 10 = 0 then .tail (address (site+146)) w else .tail (address (site+92)) w
  load : ∀ op w, runSegment code op 5 (site+92) w =
    .read 8 (op.plus (w 2) 8) fun ptr =>
    .read 1 (op.plus ptr 0) fun f =>
    .read 1 (op.plus ptr 2) fun n =>
      let t := raw op w ptr f n
      if op.signedKey (t 12) < op.signedKey 0 then .tail (address (site+102)) t
      else .tail (address (site+97)) t
  empty : ∀ w, runSegment code rv 1 (site+97) w =
    if w 13 = 0 then .tail (address (site+101)) w else .tail (address (site+98)) w
  roundUp : ∀ op w, runSegment code op 3 (site+98) w =
    let x := op.plus (w 13) 7
    .tail (address (site+102)) (put (put w 10 x) 10 (op.right x 3))
  unit : ∀ op w, runSegment code op 1 (site+101) w =
    .tail (address (site+102)) (put w 10 (op.plus 0 1))
  first : ∀ op w, runSegment code op 4 (site+102) w =
    .read 1 (op.plus (w 11) 1) fun b =>
      let t := index op w b
      if t 9 = t 14 then .tail (address (site+108)) t else .tail (address (site+106)) t
  flags : ∀ op w, runSegment code op 8 (site+108) w =
    .tail (address (site+116)) (Slice.flags op w)
  save : ∀ op w, runSegment code op 10 (site+116) w =
    let t := program op w
    .write 4 (op.plus (w 8) 0) (op.low (w 17)) <|
    .write 4 (op.plus (w 8) 4) (op.low (w 13)) <|
    .write 4 (op.plus (w 8) 8) (op.low 0) <|
    .write 1 (op.plus (w 8) 12) (op.byte (w 15)) <|
    .write 1 (op.plus (w 8) 13) (op.byte (t 13)) <|
    .write 1 (op.plus (w 8) 14) (op.byte (w 6)) <|
    .write 1 (op.plus (w 8) 15) (op.byte (w 7)) <|
    if t 9 ≠ t 14 then .tail (address (site+140)) t else .tail (address (site+126)) t
  pick : ∀ op w, runSegment code op 5 (site+126) w =
    let t := Slice.pick op w
    if t 13 = 0 then .tail (address (site+133)) t else .tail (address (site+131)) t
  power : ∀ op w, runSegment code op 2 (site+131) w =
    .tail (address (site+133)) (Slice.power op w)
  compare : ∀ op w, runSegment code op 7 (site+133) w =
    .write 4 (op.plus (w 8) 8) (op.low (w 12))
      (.tail (address (site+147)) (Slice.compare op w))
  fail : ∀ op w, runSegment code op 1 (site+146) w =
    .tail (address (site+147)) (put w 11 (op.plus 0 0))
  status : ∀ op w, runSegment code op 1 (site+147) w =
    .tail (address (site+148)) (put w 10 (op.mask (w 11) 1))
  pop : Link.Epilogue code (site+148) layout.size layout.regs

def compactRegs (op : Alu) (w : Registers) (ptr f x : Nat) :=
  let tag := op.signed 8 f
  let t := put (put (put w 10 ptr) 11 tag) 10 x
  let t := put (put (put t 13 (op.mask tag 255)) 12 (op.mask tag 48)) 14 (op.mask x 15)
  put t 12 (op.join (t 14) (t 12))

def bitRegs (op : Alu) (w : Registers) :=
  let small := op.ltU (w 13) 64
  let start := op.subWord 0 small
  let t := put (put (put w 11 small) 15 (op.plus 0 64)) 14 start
  put (put t 14 (op.mask start (w 12))) 11 (op.plus 0 1)

def indexedRegs (op : Alu) (w : Registers) :=
  let small := op.ltU (w 13) 192
  let len := op.plus (w 12) (2^64-15)
  let t := put (put (put w 11 small) 15 len) 17 (op.plus 0 191)
  put (put t 14 (op.xor small 1)) 16 (op.plus len 0)

def indexedWidth (op : Alu) (w : Registers) :=
  let round := op.plus (w 12) (2^64-8)
  put (put w 12 round) 16 (op.shift round 3)

def finishBits (op : Alu) (w : Registers) :=
  put (put w 10 (op.right (w 10) 4)) 13 (op.plus 0 8)

def finishIndexed (op : Alu) (w : Registers) :=
  put (put w 10 (op.right (w 10) 4)) 11 (op.plus 0 1)

/-- Two-byte fields always finish scanning. Width holes and selector
validity are execution checks. The stores affect only the caller's slot. -/
structure Compact (code : List Insn) (site take : Nat) : Prop where
  args : ∀ op w, runSegment code op 4 (site+58) w =
    runSegment code op 2 (site+60) (spanArgs op (put w 11 (op.plus 0 2)))
  call : Replay.callTarget code (site+60) = some (address take)
  test : ∀ w, runSegment code rv 1 (site+62) w =
    if w 10 = 0 then .tail (address (site+146)) w else .tail (address (site+63)) w
  load : ∀ op w, runSegment code op 8 (site+63) w =
    .read 8 (op.plus (w 2) 8) fun ptr =>
    .read 1 (op.plus ptr 0) fun f =>
    .read 1 (op.plus ptr 1) fun x =>
      let t := compactRegs op w ptr f x
      if op.signedKey (t 11) < op.signedKey 0 then .tail (address (site+158)) t
      else .tail (address (site+71)) t
  bits : ∀ op w, runSegment code op 6 (site+71) w =
    let t := bitRegs op w
    if t 13 ≥ t 15 then .tail (address (site+78)) t else .tail (address (site+77)) t
  single : ∀ op w, runSegment code op 1 (site+77) w =
    .tail (address (site+78)) (put w 12 (op.plus 0 1))
  saveBits : ∀ op w, runSegment code op 9 (site+78) w =
    let t := finishBits op w
    .write 4 (op.plus (w 8) 0) (op.low (w 14)) <|
    .write 4 (op.plus (w 8) 4) (op.low (w 12)) <|
    .write 4 (op.plus (w 8) 8) (op.low (t 13)) <|
    .write 1 (op.plus (w 8) 12) (op.byte (t 10)) <|
    .write 1 (op.plus (w 8) 13) (op.byte 0) <|
    .write 2 (op.plus (w 8) 14) (op.half 0) <|
    .tail (address (site+147)) t
  indexed : ∀ op w, runSegment code op 6 (site+158) w =
    let t := indexedRegs op w
    if t 17 < t 13 then .tail (address (site+166)) t else .tail (address (site+164)) t
  infer : ∀ op w, runSegment code op 2 (site+164) w =
    .tail (address (site+166)) (indexedWidth op w)
  saveIndexed : ∀ op w, runSegment code op 10 (site+166) w =
    let t := finishIndexed op w
    .write 4 (op.plus (w 8) 0) (op.low 0) <|
    .write 4 (op.plus (w 8) 4) (op.low (w 15)) <|
    .write 4 (op.plus (w 8) 8) (op.low (w 16)) <|
    .write 1 (op.plus (w 8) 12) (op.byte (t 10)) <|
    .write 1 (op.plus (w 8) 13) (op.byte 0) <|
    .write 1 (op.plus (w 8) 14) (op.byte (t 11)) <|
    .write 1 (op.plus (w 8) 15) (op.byte (w 14)) <|
    .tail (address (site+147)) t

structure Reader (text : List Nat) (start site take : Nat) : Prop where
  code : Code (loadLinked text 0) start site take
  compact : Compact (loadLinked text 0) site take
  leaf : Link.Leaf text take rsTakeBytes
  exit_ : ScanExit text start

end Slice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
