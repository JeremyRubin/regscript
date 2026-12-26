import Link.Image

/-! The weight FSE reader takes its first pair of states from one
    reverse window. Short streams are packed byte by byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def weightLookCount (op : Alu) (u : Registers) :=
  let v := put (put u 15 (op.addWord (u 13) 7)) 17 (op.plus 0 63)
  put v 11 (op.shift (v 15) 3)

def weightWide (op : Alu) (u : Registers) (a b c d e f g h : Nat) :=
  let v := put u 11 (op.plus (u 10) (u 11))
  let v := put (put (put (put v 15 a) 17 b) 5 c) 6 d
  put (put (put (put v 7 e) 28 f) 29 g) 11 h

def weightPack (op : Alu) (u : Registers) :=
  let b := op.left (u 17) 8
  let c := op.left (u 5) 16
  let d := op.left (u 6) 24
  let e := op.left (u 7) 32
  let f := op.left (u 28) 40
  let g := op.left (u 29) 48
  let h := op.left (u 11) 56
  let v := put (put (put (put u 17 b) 6 d) 5 c) 11 h
  let v := put (put (put v 29 g) 28 f) 7 e
  let ab := op.join b (u 15)
  let cd := op.join c d
  let ef := op.join e f
  let v := put (put (put v 15 ab) 17 cd) 5 ef
  let low := op.join ab cd
  let mid := op.join ef g
  let v := put (put (put v 15 low) 17 mid) 15 (op.join low mid)
  put v 17 (op.join (op.join low mid) h)

def weightShort (op : Alu) (u : Registers) :=
  let v := put (put u 17 (op.plus 0 0)) 15 (op.ltU (u 11) 1)
  let v := put v 11 (op.plus (u 10) (u 11))
  put (put v 11 (op.plus (v 11) (v 15))) 15 (op.plus (u 10) 0)

def weightLookByte (op : Alu) (u : Registers) (x : Nat) :=
  let v := put (put u 5 x) 17 (op.right (u 17) 8)
  let v := put (put v 5 (op.left x 56)) 15 (op.plus (u 15) 1)
  put v 17 (op.join (v 5) (v 17))

def weightAlign (op : Alu) (u : Registers) :=
  let v := put (put (put u 11 (op.plus 0 0)) 6 (op.subWord 0 (u 12))) 12 (op.plus 0 63)
  let v := put (put v 5 (op.subWord (u 13) (u 14))) 13 (op.plus (u 2) 472)
  let v := put (put v 14 (op.plus (u 2) 212)) 15 (op.plus 0 254)
  let v := put v 6 (op.mask (v 6) 7)
  put v 17 (op.left (u 17) (v 6 % 64))

def weightFields (op : Alu) (u : Registers) :=
  let v := put (put u 7 (op.subWord (u 12) (u 16))) 16 (op.left (u 17) (u 16 % 64))
  let v := put v 17 (op.right (u 17) 1)
  let v := put (put v 6 (op.right (v 17) (v 7 % 64))) 16 (op.right (v 16) 1)
  put (put v 16 (op.right (v 16) (v 7 % 64))) 17 (op.plus 0 8)

structure WeightInitCode (code : List Insn) (start : Nat) : Prop where
  count : ∀ op u, runSegment code op 4 (start+519) u =
    let v := weightLookCount op u
    if v 17 ≥ v 15 then .tail (address (start+547)) v else .tail (address (start+523)) v
  load : ∀ op u, runSegment code op 9 (start+523) u =
    let stop := op.plus (u 10) (u 11)
    .read 1 (op.plus stop (2^64-8)) fun a =>
    .read 1 (op.plus stop (2^64-7)) fun b =>
    .read 1 (op.plus stop (2^64-6)) fun c =>
    .read 1 (op.plus stop (2^64-5)) fun d =>
    .read 1 (op.plus stop (2^64-4)) fun e =>
    .read 1 (op.plus stop (2^64-3)) fun f =>
    .read 1 (op.plus stop (2^64-2)) fun g =>
    .read 1 (op.plus stop (2^64-1)) fun h =>
      .tail (address (start+532)) (weightWide op u a b c d e f g h)
  pack : ∀ op u, runSegment code op 15 (start+532) u =
    .tail (address (start+652)) (weightPack op u)
  short : ∀ op u, runSegment code op 2 (start+547) u =
    let v := put u 17 (op.plus 0 8)
    if u 15 ≥ v 17 then .tail (address (start+641)) v else .tail (address (start+549)) v
  zero : ∀ op u, runSegment code op 2 (start+549) u =
    .tail (address (start+652)) (put u 17 (op.plus 0 0))
  setup : ∀ op u, runSegment code op 5 (start+641) u =
    .tail (address (start+646)) (weightShort op u)
  next : ∀ op u, runSegment code op 6 (start+646) u =
    .read 1 (op.plus (u 15) 0) fun x =>
      let v := weightLookByte op u x
      if v 15 ≠ u 11 then .tail (address (start+646)) v else .tail (address (start+652)) v
  align : ∀ op u, runSegment code op 9 (start+652) u =
    .tail (address (start+661)) (weightAlign op u)
  fields : ∀ op u, runSegment code op 8 (start+661) u =
    .tail (address (start+704)) (weightFields op u)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
