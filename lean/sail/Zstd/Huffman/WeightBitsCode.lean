import Link.Image

/-! The two initial weight states share one bit budget. For a marker
    byte of one the compiler bypasses the inlined population count. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def weightIndex (op : Alu) (w : Registers) :=
  put (put w 12 (op.plus 0 1)) 13 (op.left (w 13) 3)

def weightSpread (op : Alu) (w : Registers) :=
  let half := op.right (w 11) 1
  let pair := op.join (w 11) half
  let a := put (put (put w 12 half) 14 0x55555000) 11 pair
  let quarter := op.right pair 2
  let quad := op.join pair quarter
  let b := put (put (put a 12 (op.plus 0x55555000 0x555)) 14 quarter) 11 quad
  let high := op.right quad 4
  put (put b 14 high) 11 (op.join quad high)

def weightPairs (op : Alu) (w : Registers) :=
  let inv := op.xor (w 11) (2^64-1)
  let high := op.right inv 1
  let odd := op.mask high (w 12)
  let a := put (put (put w 11 inv) 14 high) 12 odd
  let mask := op.plus 0x33333000 0x333
  let pairs := op.minus inv odd
  let b := put (put (put a 14 0x33333000) 14 mask) 11 pairs
  let upper := op.right pairs 2
  put (put (put b 12 (op.mask pairs mask)) 11 upper) 11 (op.mask upper mask)

def weightCount (op : Alu) (w : Registers) :=
  let quads := op.plus (w 12) (w 11)
  let high := op.right quads 4
  let sum := op.plus quads high
  let a := put (put (put (put w 14 0x0f0f1000) 11 quads) 12 high) 11 sum
  let mask := op.plus 0x0f0f1000 (2^64-0xf1)
  let bytes := op.mask sum mask
  let scale := op.plus 0x01010000 0x101
  let b := put (put (put (put a 12 0x01010000) 14 mask) 11 bytes) 12 scale
  let prod := op.mul bytes scale
  let ones := op.shift prod 24
  put (put (put b 11 prod) 11 ones) 12 (op.xor ones 31)

def weightThreshold (op : Alu) (w : Registers) (log : Nat) :=
  let value := op.signed 32 log
  let r := put (put w 16 value) 13 (op.addWord (w 12) (w 13))
  put r 14 (op.leftWord value 1)

structure WeightBitsCode (code : List Insn) (start : Nat) : Prop where
  index : ∀ op w, runSegment code op 3 (start+106) w =
    let t := weightIndex op w
    if w 11 ≠ op.plus 0 1 then .tail (address (start+470)) t else .tail (address (start+109)) t
  one : ∀ op w, runSegment code op 2 (start+109) w =
    .tail (address (start+498)) (put w 12 (op.plus 0 0))
  spread : ∀ op w, runSegment code op 8 (start+470) w =
    .tail (address (start+478)) (weightSpread op w)
  pairs : ∀ op w, runSegment code op 9 (start+478) w =
    .tail (address (start+487)) (weightPairs op w)
  count : ∀ op w, runSegment code op 11 (start+487) w =
    .tail (address (start+498)) (weightCount op w)
  check : ∀ op w, runSegment code op 4 (start+498) w =
    .read 4 (op.plus (w 2) 468) fun log =>
      let t := weightThreshold op w log
      if t 13 ≥ t 14 then .tail (address (start+519)) t else .tail (address (start+502)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
