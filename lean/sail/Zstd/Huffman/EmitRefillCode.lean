import Link.Image

/-! Load a reverse bit window before choosing the next group.
    The zero-byte path doesn't touch the stream pointer. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

def refillCount (op : Alu) (u : Registers) :=
  let v := put u 6 (op.addWord (u 5) 7)
  put v 7 (op.shift (v 6) 3)

def refillBytes (op : Alu) (u : Registers) (base a b c d e f g h : Nat) :=
  let v := put (put u 6 base) 6 (op.plus base (u 7))
  let v := put (put (put (put v 7 a) 28 b) 29 c) 30 d
  put (put (put (put v 31 e) 19 f) 20 g) 6 h

def refillPack (op : Alu) (u : Registers) :=
  let b := op.left (u 28) 8
  let c := op.left (u 29) 16
  let d := op.left (u 30) 24
  let e := op.left (u 31) 32
  let f := op.left (u 19) 40
  let g := op.left (u 20) 48
  let h := op.left (u 6) 56
  let v := put (put (put (put u 28 b) 30 d) 29 c) 6 h
  let v := put (put (put v 20 g) 19 f) 31 e
  let ab := op.join b (u 7)
  let cd := op.join c d
  let ef := op.join e f
  let v := put (put (put v 7 ab) 28 cd) 29 ef
  let low := op.join ab cd
  let mid := op.join ef g
  let v := put (put (put v 7 low) 28 mid) 7 (op.join low mid)
  put v 28 (op.join (op.join low mid) h)

def refillByte (op : Alu) (u : Registers) (x : Nat) :=
  let v := put (put u 29 x) 28 (op.right (u 28) 8)
  let v := put (put v 29 (op.left x 56)) 6 (op.plus (u 6) 1)
  put v 28 (op.join (v 29) (v 28))

structure WideCode (code : List Insn) (start : Nat) : Prop where
  load : ∀ op u, runSegment code op 10 (start+266) u =
    .read 8 (op.plus (u 16) 16) fun base =>
      let stop := op.plus base (u 7)
      .read 1 (op.plus stop (2^64-8)) fun a =>
      .read 1 (op.plus stop (2^64-7)) fun b =>
      .read 1 (op.plus stop (2^64-6)) fun c =>
      .read 1 (op.plus stop (2^64-5)) fun d =>
      .read 1 (op.plus stop (2^64-4)) fun e =>
      .read 1 (op.plus stop (2^64-3)) fun f =>
      .read 1 (op.plus stop (2^64-2)) fun g =>
      .read 1 (op.plus stop (2^64-1)) fun h =>
        .tail (address (start+276)) (refillBytes op u base a b c d e f g h)
  pack : ∀ op u, runSegment code op 15 (start+276) u =
    .tail (address (start+301)) (refillPack op u)

structure RefillCode (code : List Insn) (start : Nat) : Prop extends WideCode code start where
  count : ∀ op u, runSegment code op 3 (start+263) u =
    let v := refillCount op u
    if u 11 ≥ v 6 then .tail (address (start+291)) v else .tail (address (start+266)) v
  short : ∀ op u, runSegment code op 2 (start+291) u =
    let v := put u 28 (op.plus 0 0)
    if u 6 < u 14 then .tail (address (start+301)) v else .tail (address (start+293)) v
  setup : ∀ op u, runSegment code op 2 (start+293) u =
    .read 8 (op.plus (u 16) 16) fun base =>
      .tail (address (start+295)) (put (put u 6 base) 7 (op.plus base (u 7)))
  next : ∀ op u, runSegment code op 6 (start+295) u =
    .read 1 (op.plus (u 6) 0) fun x =>
      let v := refillByte op u x
      if v 6 ≠ u 7 then .tail (address (start+295)) v else .tail (address (start+301)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
