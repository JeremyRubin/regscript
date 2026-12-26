import Link.Image

/-! The last build_fse loop increments a per-symbol counter, computes the
    number of bits to read, and writes the base and bit count into a row. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

noncomputable section

def rowStart (op : Alu) (w : Registers) :=
  let p := op.plus (w 10) 3
  let high := op.left (w 14) 32
  let t := put (put (put (put w 10 p) 15 high) 12 (op.plus (w 2) 6)) 13 (op.plus 0 2)
  let u := put (put (put (put t 16 0x55555000) 17 0x33333000) 5 0x0f0f1000) 6 0x01010000
  let stride := op.right high 30
  let v := put (put (put u 7 stride) 15 (op.plus 0x55555000 0x555)) 16 (op.plus 0x33333000 0x333)
  let x := put v 17 (op.plus 0x0f0f1000 (2^64-0xf1))
  put (put x 5 (op.plus p stride)) 6 (op.plus 0x01010000 0x101)

def rowIndex (op : Alu) (w : Registers) (x : Nat) :=
  let offset := op.left x 1
  put (put (put w 7 x) 7 offset) 28 (op.plus (w 12) offset)

def rowSpread (op : Alu) (w : Registers) :=
  let half := op.right (w 7) 1
  let pair := op.join (w 7) half
  let a := put (put w 28 half) 28 pair
  let quarter := op.right pair 2
  let quad := op.join pair quarter
  let b := put (put a 29 quarter) 28 quad
  let eighth := op.right quad 4
  let octet := op.join quad eighth
  let c := put (put b 29 eighth) 28 octet
  let high := op.left octet 48
  let upper := op.right high 56
  put (put (put c 29 high) 29 upper) 28 (op.join octet upper)

def rowPop (op : Alu) (w : Registers) :=
  let inv := op.xor (w 28) (2^64-1)
  let high := op.right inv 1
  let odd := op.mask high (w 15)
  let pairs := op.minus inv odd
  let a := put (put (put (put w 28 inv) 29 high) 29 odd) 28 pairs
  let low := op.mask pairs (w 16)
  let high := op.right pairs 2
  let upper := op.mask high (w 16)
  let quads := op.plus low upper
  let b := put (put (put (put a 29 low) 28 high) 28 upper) 28 quads
  let high := op.right quads 4
  let sum := op.plus quads high
  let bytes := op.mask sum (w 17)
  let total := op.mul bytes (w 6)
  let c := put (put (put (put b 29 high) 28 sum) 28 bytes) 28 total
  let ones := op.shift total 24
  put (put c 28 ones) 28 (op.xor ones 31)

def rowFinish (op : Alu) (w : Registers) :=
  let count := op.subWord (w 11) (w 28)
  let next := op.leftWord (w 7) count
  let base := op.subWord next (w 14)
  put (put (put (put w 28 count) 7 next) 7 base) 10 (op.plus (w 10) 4)

structure RowCode (code : List Insn) (start : Nat) : Prop where
  setup : ∀ op w, runSegment code op 15 (start+53) w =
    .tail (address (start+98)) (rowStart op w)
  fetch : ∀ op w, runSegment code op 7 (start+98) w =
    .read 1 (op.plus (w 10) (2^64-1)) fun x =>
      let t := rowIndex op w x
      .read 2 (op.plus (t 28) 0) fun n =>
        let v := op.plus n 1
        let u := put (put t 7 n) 29 v
        .write 2 (op.plus (t 28) 0) (op.half v) <|
          if n ≥ w 13 then .tail (address (start+68)) u else .tail (address (start+105)) u
  small : ∀ op w, runSegment code op 2 (start+105) w =
    .tail (address (start+91)) (put w 28 (op.plus 0 0))
  spread : ∀ op w, runSegment code op 9 (start+68) w =
    .tail (address (start+77)) (rowSpread op w)
  count : ∀ op w, runSegment code op 14 (start+77) w =
    .tail (address (start+91)) (rowPop op w)
  write : ∀ op w, runSegment code op 7 (start+91) w =
    let t := rowFinish op w
    .write 2 (op.plus (w 10) (2^64-3)) (op.half (t 7)) <|
    .write 1 (op.plus (w 10) 0) (op.byte (t 28)) <|
      if t 10 = w 5 then .tail (address (start+107)) t else .tail (address (start+98)) t
  ret : ∀ op w, runSegment code op 2 (start+107) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 2 (op.plus (w 2) 112)) (runSegment code op 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
