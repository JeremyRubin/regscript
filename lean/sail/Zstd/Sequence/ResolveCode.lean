import Link.Image

/-! The three repeat distances share an update tail with explicit
offsets. Index zero skips the tail and index one skips its first store. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def resolveValue (op : Alu) (w : Registers) :=
  let power := op.leftWord (op.plus 0 1) (w 10)
  let high := op.right (w 13) 1
  let shift := op.xor (w 10) (2^64-1)
  let low := op.right high (shift % 64)
  let v := put (put (put w 11 (op.plus 0 1)) 11 power) 13 high
  put (put (put (put v 10 shift) 10 low) 23 (op.addWord power low)) 10 (op.plus 0 3)

def resolveIndex (op : Alu) (w : Registers) :=
  let empty := op.ltU (w 22) 1
  let sum := op.plus (w 23) empty
  let v := put (put w 10 empty) 10 sum
  put (put v 11 (op.addWord sum (2^64-1))) 10 (op.plus 0 3)

def resolveMinus (op : Alu) (w : Registers) (ptr first : Nat) :=
  let v := put (put w 10 ptr) 23 (op.signed 32 first)
  put (put v 23 (op.addWord (v 23) (2^64-1))) 10 (op.plus (w 18) 0)

def resolvePick (op : Alu) (w : Registers) (ptr value : Nat) :=
  let skip := op.left (w 11) 2
  let v := put (put (put w 10 skip) 12 ptr) 10 (op.plus ptr skip)
  put (put (put v 23 (op.signed 32 value)) 10 (op.plus (w 18) 0)) 12 (op.plus 0 1)

structure ResolveCode (code : List Insn) (start : Nat) : Prop where
  offset : ∀ op w, runSegment code op 9 (start+1144) w =
    let r := resolveValue op w
    .write 8 (op.plus (w 2) 40) (w 31) <|
      if r 10 < r 23 then .tail (address (start+1162)) r else .tail (address (start+1153)) r
  index : ∀ op w, runSegment code op 5 (start+1153) w =
    let r := resolveIndex op w
    if r 11 = r 10 then .tail (address (start+1165)) r else .tail (address (start+1158)) r
  nonzero : ∀ op w, runSegment code op 1 (start+1158) w =
    if w 11 ≠ 0 then .tail (address (start+1170)) w else .tail (address (start+1159)) w
  keep : ∀ op w, runSegment code op 3 (start+1159) w =
    .read 8 (op.plus (w 2) 16) fun ptr =>
    .read 4 (op.plus ptr 0) fun first =>
      .tail (address (start+1182)) (put (put w 10 ptr) 23 (op.signed 32 first))
  fresh : ∀ op w, runSegment code op 3 (start+1162) w =
    .tail (address (start+1177))
      (put (put w 23 (op.addWord (w 23) (2^64-3))) 10 (op.plus (w 18) 0))
  minus : ∀ op w, runSegment code op 5 (start+1165) w =
    .read 8 (op.plus (w 2) 16) fun ptr =>
    .read 4 (op.plus ptr 0) fun first =>
      .tail (address (start+1177)) (resolveMinus op w ptr first)
  pick : ∀ op w, runSegment code op 7 (start+1170) w =
    .read 8 (op.plus (w 2) 16) fun ptr =>
    .read 4 (op.plus (op.plus ptr (op.left (w 11) 2)) 0) fun value =>
      let r := resolvePick op w ptr value
      if w 11 = r 12 then .tail (address (start+1179)) r else .tail (address (start+1177)) r
  rotate : ∀ op w, runSegment code op 2 (start+1177) w =
    .read 4 (op.plus (w 10) 28) fun second =>
    .write 4 (op.plus (w 10) 32) (op.low (op.signed 32 second)) <|
      .tail (address (start+1179)) (put w 11 (op.signed 32 second))
  install : ∀ op w, runSegment code op 3 (start+1179) w =
    .read 4 (op.plus (w 10) 24) fun first =>
    .write 4 (op.plus (w 10) 24) (op.low (w 23)) <|
    .write 4 (op.plus (w 10) 28) (op.low (op.signed 32 first)) <|
      .tail (address (start+1182)) (put w 11 (op.signed 32 first))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
