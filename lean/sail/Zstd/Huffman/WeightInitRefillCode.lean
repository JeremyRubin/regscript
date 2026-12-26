import Link.Image

/-! The weight loop refills a reverse window in t3. This register
    allocation includes the return address and three saved registers. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def weightRefillCount (op : Alu) (u : Registers) :=
  let v := put u 28 (op.addWord (u 5) 7)
  put v 29 (op.shift (v 28) 3)

def weightRefillWide (op : Alu) (u : Registers) (a b c d e f g h : Nat) :=
  let v := put u 29 (op.plus (u 10) (u 29))
  let v := put (put (put (put v 28 a) 30 b) 31 c) 27 d
  put (put (put (put v 1 e) 24 f) 25 g) 29 h

def weightRefillPack (op : Alu) (u : Registers) :=
  let b := op.left (u 30) 8
  let c := op.left (u 31) 16
  let d := op.left (u 27) 24
  let e := op.left (u 1) 32
  let f := op.left (u 24) 40
  let g := op.left (u 25) 48
  let h := op.left (u 29) 56
  let v := put (put (put (put u 30 b) 27 d) 31 c) 29 h
  let v := put (put (put v 25 g) 24 f) 1 e
  let ab := op.join b (u 28)
  let cd := op.join c d
  let ef := op.join e f
  let v := put (put (put v 28 ab) 30 cd) 31 ef
  let low := op.join ab cd
  let mid := op.join ef g
  let v := put (put (put v 28 low) 30 mid) 28 (op.join low mid)
  put v 28 (op.join (op.join low mid) h)

def weightRefillShort (op : Alu) (u : Registers) :=
  let v := put (put u 28 (op.plus 0 0)) 29 (op.plus (u 10) (u 29))
  put v 30 (op.plus (u 10) 0)

def weightRefillByte (op : Alu) (u : Registers) (x : Nat) :=
  let v := put (put u 31 x) 28 (op.right (u 28) 8)
  let v := put (put v 31 (op.left x 56)) 30 (op.plus (u 30) 1)
  put v 28 (op.join (v 31) (v 28))

structure WeightRefillCode (code : List Insn) (start : Nat) : Prop where
  count : ∀ op u, runSegment code op 3 (start+713) u =
    let v := weightRefillCount op u
    if u 12 < v 28 then .tail (address (start+669)) v else .tail (address (start+716)) v
  load : ∀ op u, runSegment code op 9 (start+669) u =
    let stop := op.plus (u 10) (u 29)
    .read 1 (op.plus stop (2^64-8)) fun a =>
    .read 1 (op.plus stop (2^64-7)) fun b =>
    .read 1 (op.plus stop (2^64-6)) fun c =>
    .read 1 (op.plus stop (2^64-5)) fun d =>
    .read 1 (op.plus stop (2^64-4)) fun e =>
    .read 1 (op.plus stop (2^64-3)) fun f =>
    .read 1 (op.plus stop (2^64-2)) fun g =>
    .read 1 (op.plus stop (2^64-1)) fun h =>
      .tail (address (start+678)) (weightRefillWide op u a b c d e f g h)
  pack : ∀ op u, runSegment code op 14 (start+678) u =
    .tail (address (start+692)) (weightRefillPack op u)
  short : ∀ op u, runSegment code op 1 (start+716) u =
    if u 28 ≥ u 17 then .tail (address (start+719)) u else .tail (address (start+717)) u
  zero : ∀ op u, runSegment code op 2 (start+717) u =
    .tail (address (start+692)) (put u 28 (op.plus 0 0))
  setup : ∀ op u, runSegment code op 3 (start+719) u =
    .tail (address (start+722)) (weightRefillShort op u)
  next : ∀ op u, runSegment code op 6 (start+722) u =
    .read 1 (op.plus (u 30) 0) fun x =>
      let v := weightRefillByte op u x
      if v 30 ≠ u 29 then .tail (address (start+722)) v else .tail (address (start+728)) v
  done : ∀ op u, runSegment code op 1 (start+728) u =
    .tail (address (start+692)) u


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
