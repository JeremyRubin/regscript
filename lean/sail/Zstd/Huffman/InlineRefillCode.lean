import Link.Image

/-! The inline refill loads the bit pointer directly from a3.
    The zero-byte path doesn't touch the stream pointer. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

def refillCount (op : Alu) (u : Registers) :=
  let v := put u 17 (op.addWord (u 16) 7)
  put v 5 (op.shift (v 17) 3)

def refillBytes (op : Alu) (u : Registers) (base a b c d e f g h : Nat) :=
  let v := put (put u 17 base) 17 (op.plus base (u 5))
  let v := put (put (put (put v 5 a) 6 b) 7 c) 28 d
  put (put (put (put v 29 e) 30 f) 31 g) 17 h

def refillPack (op : Alu) (u : Registers) :=
  let b := op.left (u 6) 8
  let c := op.left (u 7) 16
  let d := op.left (u 28) 24
  let e := op.left (u 29) 32
  let f := op.left (u 30) 40
  let g := op.left (u 31) 48
  let h := op.left (u 17) 56
  let v := put (put (put (put u 6 b) 28 d) 7 c) 17 h
  let v := put (put (put v 31 g) 30 f) 29 e
  let ab := op.join b (u 5)
  let cd := op.join c d
  let ef := op.join e f
  let v := put (put (put v 5 ab) 6 cd) 7 ef
  let low := op.join ab cd
  let mid := op.join ef g
  let v := put (put (put v 5 low) 6 mid) 5 (op.join low mid)
  put v 6 (op.join (op.join low mid) h)

def refillByte (op : Alu) (u : Registers) (x : Nat) :=
  let v := put (put u 7 x) 6 (op.right (u 6) 8)
  let v := put (put v 7 (op.left x 56)) 17 (op.plus (u 17) 1)
  put v 6 (op.join (v 7) (v 6))

structure WideCode (code : List Insn) (start : Nat) : Prop where
  load : ∀ op u, runSegment code op 10 (start+1274) u =
    .read 8 (op.plus (u 13) 0) fun base =>
      let stop := op.plus base (u 5)
      .read 1 (op.plus stop (2^64-8)) fun a =>
      .read 1 (op.plus stop (2^64-7)) fun b =>
      .read 1 (op.plus stop (2^64-6)) fun c =>
      .read 1 (op.plus stop (2^64-5)) fun d =>
      .read 1 (op.plus stop (2^64-4)) fun e =>
      .read 1 (op.plus stop (2^64-3)) fun f =>
      .read 1 (op.plus stop (2^64-2)) fun g =>
      .read 1 (op.plus stop (2^64-1)) fun h =>
        .tail (address (start+1284)) (refillBytes op u base a b c d e f g h)
  pack : ∀ op u, runSegment code op 15 (start+1284) u =
    .tail (address (start+1309)) (refillPack op u)

structure RefillCode (code : List Insn) (start : Nat) : Prop extends WideCode code start where
  count : ∀ op u, runSegment code op 3 (start+1271) u =
    let v := refillCount op u
    if u 19 ≥ v 17 then .tail (address (start+1299)) v else .tail (address (start+1274)) v
  short : ∀ op u, runSegment code op 2 (start+1299) u =
    let v := put u 6 (op.plus 0 0)
    if u 17 < u 24 then .tail (address (start+1309)) v else .tail (address (start+1301)) v
  setup : ∀ op u, runSegment code op 2 (start+1301) u =
    .read 8 (op.plus (u 13) 0) fun base =>
      .tail (address (start+1303)) (put (put u 17 base) 5 (op.plus base (u 5)))
  next : ∀ op u, runSegment code op 6 (start+1303) u =
    .read 1 (op.plus (u 17) 0) fun x =>
      let v := refillByte op u x
      if v 17 ≠ u 5 then .tail (address (start+1303)) v else .tail (address (start+1309)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
