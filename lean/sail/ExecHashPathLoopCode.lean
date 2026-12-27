import ExecHashPathStartCode

/-! PATH processes siblings in wire order. The parity bit of the
  current index determines the order of the last two digest inputs. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def pathLoopStart (op : Alu) (w : Registers) :=
  let lvl := op.plus (w 2) 88
  let addr := op.plus (w 2) 80
  let t := put (put (put w 25 (op.plus (w 2) 248)) 10 lvl) 23 (op.plus (w 20) 1)
  let t := put (put (put t 11 addr) 24 (op.plus (w 2) 79)) 27 (op.join lvl (w 21))
  put (put (put t 21 (op.plus addr (w 21))) 26 (op.plus 0 1)) 22 (op.plus (w 2) 48)

def pathSibling (op : Alu) (w : Registers) (siblings : Nat) :=
  let offset := op.mul (op.plus (w 26) (2^64-1)) (w 18)
  let t := put (put w 10 siblings) 11 (op.plus (w 26) (2^64-1))
  put (put (put t 11 offset) 12 (op.mask (w 19) 1)) 10 (op.plus siblings offset)

structure PathLoopCode (code : List Insn) (start : Nat) : Prop where
  enter : ∀ op w, runSegment code op 9 (start+367) w =
    .tail (address (start+376)) (pathLoopStart op w)
  sibling : ∀ op w, runSegment code op 6 (start+376) w =
    .read 8 (op.plus (w 2) 104) fun siblings =>
      let t := pathSibling op w siblings
      if t 12 ≠ 0 then .tail (address (start+390)) t else .tail (address (start+382)) t
  left : ∀ op w, runSegment code op 8 (start+382) w =
    .read 8 (op.plus (w 2) 120) fun node =>
    .read 8 (op.plus (w 2) 128) fun size =>
      let ptr := op.plus (w 2) 232
      .write 8 (op.plus ptr 0) node <|
      .write 8 (op.plus ptr 8) size <|
      .write 8 (op.plus (w 2) 248) (w 10) <|
      .write 8 (op.plus (w 2) 256) (w 18) <|
        .tail (address (start+396)) (put (put (put w 11 node) 12 size) 13 ptr)
  right : ∀ op w, runSegment code op 6 (start+390) w =
    .read 8 (op.plus (w 2) 120) fun node =>
    .read 8 (op.plus (w 2) 128) fun size =>
      .write 8 (op.plus (w 25) 0) node <|
      .write 8 (op.plus (w 25) 8) size <|
      .write 8 (op.plus (w 2) 232) (w 10) <|
      .write 8 (op.plus (w 2) 240) (w 18) <|
        .tail (address (start+396)) (put (put w 11 node) 12 size)
  height : ∀ op w, runSegment code op 4 (start+396) w =
    let index := op.right (w 19) 1
    .write 1 (op.plus (w 27) 0) (op.byte (w 26)) <|
      .tail (address (start+400))
        (put (put (put w 19 index) 10 (op.plus (w 21) 0)) 11 (op.plus index 0))
  advance : ∀ op w, runSegment code op 4 (start+418) w =
    let t := put w 26 (op.plus (w 26) 1)
    .write 8 (op.plus (w 2) 120) (w 22) <|
    .write 8 (op.plus (w 2) 128) (w 18) <|
      if t 26 ≠ w 23 then .tail (address (start+376)) t else .tail (address (start+422)) t
  finish : ∀ op w, runSegment code op 3 (start+422) w =
    .tail (address (start+452)) (put (put w 12 (op.plus (w 2) 48)) 13 (op.plus (w 18) 0))
  leaf : ∀ op w, runSegment code op 3 (start+447) w =
    (.write 8 (op.plus (w 2) 120) (w 22) <|
    .write 8 (op.plus (w 2) 128) (w 18) <|
      if w 20 ≠ 0 then .tail (address (start+367)) w else .tail (address (start+450)) w)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
