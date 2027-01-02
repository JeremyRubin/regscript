import ExecHashPathStartCode

/-! PATH processes siblings in wire order. The parity bit of the
  current index determines the order of the last two digest inputs. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def pathLoopStart (op : Alu) (w : Registers) :=
  let lvl := op.plus (w 2) 96
  let addr := op.plus (w 2) 88
  let t := put (put (put w 27 (op.plus (w 2) 264)) 10 lvl) 25 (op.plus (w 20) 1)
  let t := put (put (put t 24 addr) 22 (op.plus 0 1)) 23 (op.plus (w 2) 87)
  let t := put (put t 11 (op.plus (w 21) 0)) 21 (op.join lvl (w 21))
  put (put t 24 (op.plus addr (op.plus (w 21) 0))) 26 (op.plus (w 2) 56)

def pathSibling (op : Alu) (w : Registers) (siblings : Nat) :=
  let offset := op.mul (op.plus (w 22) (2^64-1)) (w 18)
  let t := put (put w 10 siblings) 11 (op.plus (w 22) (2^64-1))
  put (put (put t 11 offset) 12 (op.mask (w 19) 1)) 10 (op.plus siblings offset)

structure PathLoopCode (code : List Insn) (start : Nat) : Prop where
  enter : ∀ op w, runSegment code op 10 (start+455) w =
    .tail (address (start+465)) (pathLoopStart op w)
  sibling : ∀ op w, runSegment code op 6 (start+465) w =
    .read 8 (op.plus (w 2) 112) fun siblings =>
      let t := pathSibling op w siblings
      if t 12 ≠ 0 then .tail (address (start+479)) t else .tail (address (start+471)) t
  left : ∀ op w, runSegment code op 8 (start+471) w =
    .read 8 (op.plus (w 2) 128) fun node =>
    .read 8 (op.plus (w 2) 136) fun size =>
      let ptr := op.plus (w 2) 248
      .write 8 (op.plus ptr 0) node <|
      .write 8 (op.plus ptr 8) size <|
      .write 8 (op.plus (w 2) 264) (w 10) <|
      .write 8 (op.plus (w 2) 272) (w 18) <|
        .tail (address (start+485)) (put (put (put w 11 node) 12 size) 13 ptr)
  right : ∀ op w, runSegment code op 6 (start+479) w =
    .read 8 (op.plus (w 2) 128) fun node =>
    .read 8 (op.plus (w 2) 136) fun size =>
      .write 8 (op.plus (w 27) 0) node <|
      .write 8 (op.plus (w 27) 8) size <|
      .write 8 (op.plus (w 2) 248) (w 10) <|
      .write 8 (op.plus (w 2) 256) (w 18) <|
        .tail (address (start+485)) (put (put w 11 node) 12 size)
  height : ∀ op w, runSegment code op 4 (start+485) w =
    let index := op.right (w 19) 1
    .write 1 (op.plus (w 21) 0) (op.byte (w 22)) <|
      .tail (address (start+489))
        (put (put (put w 19 index) 10 (op.plus (w 24) 0)) 11 (op.plus index 0))
  advance : ∀ op w, runSegment code op 4 (start+507) w =
    let t := put w 22 (op.plus (w 22) 1)
    .write 8 (op.plus (w 2) 128) (w 26) <|
    .write 8 (op.plus (w 2) 136) (w 18) <|
      if t 22 ≠ w 25 then .tail (address (start+465)) t else .tail (address (start+511)) t
  finish : ∀ op w, runSegment code op 3 (start+511) w =
    .tail (address (start+562)) (put (put w 12 (op.plus (w 2) 56)) 13 (op.plus (w 18) 0))
  leaf : ∀ op w, runSegment code op 3 (start+557) w =
    (.write 8 (op.plus (w 2) 128) (w 22) <|
    .write 8 (op.plus (w 2) 136) (w 18) <|
      if w 20 ≠ 0 then .tail (address (start+455)) w else .tail (address (start+560)) w)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
