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
  let delta := op.plus (w 9) (2^64-48)
  let long := op.ltU 0 delta
  let t := put (put w 11 delta) 11 long
  put (put t 11 (op.plus long 3)) 12 (op.plus (w 2) 8)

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
  args : ∀ op w, runSegment code op 5 (start+467) w =
    runSegment code op 2 (start+470) (Slice.args op w)
  call : Replay.callTarget code (start+470) = some (address site)
  back : ∀ w, runSegment code rv 1 (start+472) w = .tail (address (start+545)) w
  push : layout.prologue code site
  form : ∀ op w, runSegment code op 5 (site+4) w =
    let t := select op w
    if t 11 ≠ t 12 then .tail (address (site+43)) t else .tail (address (site+9)) t
  span : ∀ op w, runSegment code op 6 (site+43) w =
    runSegment code op 2 (site+47) (spanArgs op w)
  borrow : Replay.callTarget code (site+47) = some (address take)
  test : ∀ w, runSegment code rv 1 (site+49) w =
    if w 10 = 0 then .tail (address (site+104)) w else .tail (address (site+50)) w
  load : ∀ op w, runSegment code op 5 (site+50) w =
    .read 8 (op.plus (w 2) 8) fun ptr =>
    .read 1 (op.plus ptr 0) fun f =>
    .read 1 (op.plus ptr 2) fun n =>
      let t := raw op w ptr f n
      if op.signedKey (t 12) < op.signedKey 0 then .tail (address (site+60)) t
      else .tail (address (site+55)) t
  empty : ∀ w, runSegment code rv 1 (site+55) w =
    if w 13 = 0 then .tail (address (site+59)) w else .tail (address (site+56)) w
  roundUp : ∀ op w, runSegment code op 3 (site+56) w =
    let x := op.plus (w 13) 7
    .tail (address (site+60)) (put (put w 10 x) 10 (op.right x 3))
  unit : ∀ op w, runSegment code op 1 (site+59) w =
    .tail (address (site+60)) (put w 10 (op.plus 0 1))
  first : ∀ op w, runSegment code op 4 (site+60) w =
    .read 1 (op.plus (w 11) 1) fun b =>
      let t := index op w b
      if t 9 = t 14 then .tail (address (site+66)) t else .tail (address (site+64)) t
  flags : ∀ op w, runSegment code op 8 (site+66) w =
    .tail (address (site+74)) (Slice.flags op w)
  save : ∀ op w, runSegment code op 10 (site+74) w =
    let t := program op w
    .write 4 (op.plus (w 8) 0) (op.low (w 17)) <|
    .write 4 (op.plus (w 8) 4) (op.low (w 13)) <|
    .write 4 (op.plus (w 8) 8) (op.low 0) <|
    .write 1 (op.plus (w 8) 12) (op.byte (w 15)) <|
    .write 1 (op.plus (w 8) 13) (op.byte (t 13)) <|
    .write 1 (op.plus (w 8) 14) (op.byte (w 6)) <|
    .write 1 (op.plus (w 8) 15) (op.byte (w 7)) <|
    if t 9 ≠ t 14 then .tail (address (site+98)) t else .tail (address (site+84)) t
  pick : ∀ op w, runSegment code op 5 (site+84) w =
    let t := Slice.pick op w
    if t 13 = 0 then .tail (address (site+91)) t else .tail (address (site+89)) t
  power : ∀ op w, runSegment code op 2 (site+89) w =
    .tail (address (site+91)) (Slice.power op w)
  compare : ∀ op w, runSegment code op 7 (site+91) w =
    .write 4 (op.plus (w 8) 8) (op.low (w 12))
      (.tail (address (site+105)) (Slice.compare op w))
  fail : ∀ op w, runSegment code op 1 (site+104) w =
    .tail (address (site+105)) (put w 11 (op.plus 0 0))
  status : ∀ op w, runSegment code op 1 (site+105) w =
    .tail (address (site+106)) (put w 10 (op.mask (w 11) 1))
  pop : Link.Epilogue code (site+106) layout.size layout.regs

structure Reader (text : List Nat) (start site take : Nat) : Prop where
  code : Code (loadLinked text 0) start site take
  leaf : Link.Leaf text take rsTakeBytes
  exit_ : ScanExit text start

end Slice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
