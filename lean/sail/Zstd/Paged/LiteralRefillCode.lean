import Link.Image

/-! The paged refill loads its bit pointer from a3+16.
    The zero-byte path doesn't touch the stream pointer. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

noncomputable section

def refillCount (op : Alu) (u : Registers) :=
  let v := put u 16 (op.addWord (u 15) 7)
  put v 17 (op.shift (v 16) 3)

def refillBytes (op : Alu) (u : Registers) (base a b c d e f g h : Nat) :=
  let v := put (put u 16 base) 16 (op.plus base (u 17))
  let v := put (put (put (put v 17 a) 5 b) 6 c) 7 d
  put (put (put (put v 28 e) 29 f) 30 g) 16 h

def refillPack (op : Alu) (u : Registers) :=
  let b := op.left (u 5) 8
  let c := op.left (u 6) 16
  let d := op.left (u 7) 24
  let e := op.left (u 28) 32
  let f := op.left (u 29) 40
  let g := op.left (u 30) 48
  let h := op.left (u 16) 56
  let v := put (put (put (put u 5 b) 7 d) 6 c) 16 h
  let v := put (put (put v 30 g) 29 f) 28 e
  let ab := op.join b (u 17)
  let cd := op.join c d
  let ef := op.join e f
  let v := put (put (put v 17 ab) 5 cd) 6 ef
  let low := op.join ab cd
  let mid := op.join ef g
  let v := put (put (put v 17 low) 5 mid) 17 (op.join low mid)
  put v 5 (op.join (op.join low mid) h)

def refillByte (op : Alu) (u : Registers) (x : Nat) :=
  let v := put (put u 6 x) 5 (op.right (u 5) 8)
  let v := put (put v 6 (op.left x 56)) 16 (op.plus (u 16) 1)
  put v 5 (op.join (v 6) (v 5))

structure WideCode (code : List Insn) (start : Nat) : Prop where
  load : ∀ op u, runSegment code op 10 (start+115) u =
    .read 8 (op.plus (u 13) 16) fun base =>
      let stop := op.plus base (u 17)
      .read 1 (op.plus stop (2^64-8)) fun a =>
      .read 1 (op.plus stop (2^64-7)) fun b =>
      .read 1 (op.plus stop (2^64-6)) fun c =>
      .read 1 (op.plus stop (2^64-5)) fun d =>
      .read 1 (op.plus stop (2^64-4)) fun e =>
      .read 1 (op.plus stop (2^64-3)) fun f =>
      .read 1 (op.plus stop (2^64-2)) fun g =>
      .read 1 (op.plus stop (2^64-1)) fun h =>
        .tail (address (start+125)) (refillBytes op u base a b c d e f g h)
  pack : ∀ op u, runSegment code op 15 (start+125) u =
    .tail (address (start+150)) (refillPack op u)

structure RefillCode (code : List Insn) (start : Nat) : Prop extends WideCode code start where
  count : ∀ op u, runSegment code op 3 (start+112) u =
    let v := refillCount op u
    if u 23 ≥ v 16 then .tail (address (start+140)) v else .tail (address (start+115)) v
  short : ∀ op u, runSegment code op 2 (start+140) u =
    let v := put u 5 (op.plus 0 0)
    if u 16 < u 27 then .tail (address (start+150)) v else .tail (address (start+142)) v
  setup : ∀ op u, runSegment code op 2 (start+142) u =
    .read 8 (op.plus (u 13) 16) fun base =>
      .tail (address (start+144)) (put (put u 16 base) 17 (op.plus base (u 17)))
  next : ∀ op u, runSegment code op 6 (start+144) u =
    .read 1 (op.plus (u 16) 0) fun x =>
      let v := refillByte op u x
      if v 16 ≠ u 17 then .tail (address (start+144)) v else .tail (address (start+150)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
