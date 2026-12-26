import ZstdBlockCode

/-! The inlined start_bits after all three sequence tables are installed.
    Clang specializes the floor-logarithm spread to a single byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def lastRegs (op : Alu) (w : Registers) (base b : Nat) :=
  let index := op.plus (w 15) (2^64-1)
  let v := put (put w 11 base) 15 index
  put (put v 11 (op.plus base index)) 14 b

def logRegs (op : Alu) (w : Registers) (ll off ml : Nat) :=
  let a := put (put (put w 12 (op.signed 32 ll)) 11 (op.signed 32 off)) 10 (op.signed 32 ml)
  let sum := op.plus (a 11) (a 12)
  let b := put (put (put a 16 (op.plus 0 1)) 13 sum) 13 (op.addWord sum (a 10))
  put b 15 (op.left (w 15) 3)

def byteSpread (op : Alu) (w : Registers) :=
  let half := op.right (w 14) 1
  let pair := op.join (w 14) half
  let a := put (put (put w 16 half) 17 0x55555000) 14 pair
  let quarter := op.right pair 2
  let quad := op.join pair quarter
  let b := put (put (put a 16 (op.plus 0x55555000 0x555)) 17 quarter) 14 quad
  let high := op.right quad 4
  put (put b 17 high) 14 (op.join quad high)

def bytePairs (op : Alu) (w : Registers) :=
  let inv := op.xor (w 14) (2^64-1)
  let high := op.right inv 1
  let odd := op.mask high (w 16)
  let a := put (put (put w 14 inv) 17 high) 16 odd
  let mask := op.plus 0x33333000 0x333
  let pairs := op.minus inv odd
  let b := put (put (put a 17 0x33333000) 17 mask) 14 pairs
  let upper := op.right pairs 2
  put (put (put b 16 (op.mask pairs mask)) 14 upper) 14 (op.mask upper mask)

def byteCount (op : Alu) (w : Registers) :=
  let quads := op.plus (w 16) (w 14)
  let high := op.right quads 4
  let sum := op.plus quads high
  let a := put (put (put (put w 17 0x0f0f1000) 14 quads) 16 high) 14 sum
  let mask := op.plus 0x0f0f1000 (2^64-0xf1)
  let bytes := op.mask sum mask
  let scale := op.plus 0x01010000 0x101
  let b := put (put (put (put a 16 0x01010000) 17 mask) 14 bytes) 16 scale
  let prod := op.mul bytes scale
  let ones := op.shift prod 24
  put (put (put b 14 prod) 14 ones) 14 (op.xor ones 31)

structure StartCode (code : List Insn) (start : Nat) : Prop where
  size : ∀ op w, runSegment code op 4 (start+189) w =
    .read 8 (op.plus (w 2) 200) fun n =>
      let t := put (put w 15 n) 11 (op.plus 0 1)
      .write 1 (op.plus (w 18) 36) (op.byte (op.plus 0 1)) <|
        if n = 0 then .tail (address (start+502)) t else .tail (address (start+193)) t
  last : ∀ op w, runSegment code op 8 (start+193) w =
    (.write 8 (op.plus (w 2) 48) (w 19) <|
    .write 8 (op.plus (w 2) 56) (w 21) <|
    .read 8 (op.plus (w 2) 192) fun base =>
      .write 8 (op.plus (w 2) 88) base <|
      .read 1 (op.plus (op.plus base (op.plus (w 15) (2^64-1))) 0) fun b =>
        let t := lastRegs op w base b
        if b = 0 then .tail (address (start+502)) t else .tail (address (start+201)) t)
  logs : ∀ op w, runSegment code op 8 (start+201) w =
    .read 4 (op.plus (w 18) 12) fun ll =>
    .read 4 (op.plus (w 18) 16) fun off =>
    .read 4 (op.plus (w 18) 20) fun ml =>
      let t := logRegs op w ll off ml
      if w 14 ≠ op.plus 0 1 then .tail (address (start+795)) t
      else .tail (address (start+209)) t
  one : ∀ op w, runSegment code op 2 (start+209) w =
    .tail (address (start+823)) (put w 14 (op.plus 0 0))
  spread : ∀ op w, runSegment code op 8 (start+795) w =
    .tail (address (start+803)) (byteSpread op w)
  pairs : ∀ op w, runSegment code op 9 (start+803) w =
    .tail (address (start+812)) (bytePairs op w)
  count : ∀ op w, runSegment code op 11 (start+812) w =
    .tail (address (start+823)) (byteCount op w)
  enough : ∀ op w, runSegment code op 2 (start+823) w =
    let bits := op.addWord (w 14) (w 15)
    let t := put w 15 bits
    if bits < w 13 then .tail (address (start+502)) t else .tail (address (start+825)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
