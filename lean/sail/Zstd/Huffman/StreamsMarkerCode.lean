import Link.Image

/-! The five marker sites share the same inlined byte logarithm.
    Only the code offsets and register assignments vary. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

def spread (op : Alu) (v : Registers) (src d b c : Nat) :=
  let half := op.right (v src) 1
  let pair := op.join (v src) half
  let a := put (put (put v (if src = d then b else d) half) c 0x55555000) d pair
  let quarter := op.right pair 2
  let quad := op.join pair quarter
  let a := put (put (put a b (op.plus 0x55555000 0x555)) c quarter) d quad
  let high := op.right quad 4
  put (put a c high) d (op.join quad high)

def pairs (op : Alu) (v : Registers) (d b c : Nat) :=
  let inv := op.xor (v d) (2^64-1)
  let high := op.right inv 1
  let odd := op.mask high (v b)
  let a := put (put (put v d inv) c high) b odd
  let mask := op.plus 0x33333000 0x333
  let pair := op.minus inv odd
  let a := put (put (put a c 0x33333000) c mask) d pair
  let upper := op.right pair 2
  put (put (put a b (op.mask pair mask)) d upper) d (op.mask upper mask)

def count (op : Alu) (v : Registers) (d b c : Nat) :=
  let quads := op.plus (v b) (v d)
  let high := op.right quads 4
  let sum := op.plus quads high
  let a := put (put (put (put v c 0x0f0f1000) d quads) b high) d sum
  let mask := op.plus 0x0f0f1000 (2^64-0xf1)
  let bytes := op.mask sum mask
  let scale := op.plus 0x01010000 0x101
  let a := put (put (put (put a b 0x01010000) c mask) d bytes) b scale
  let prod := op.mul bytes scale
  let ones := op.shift prod 24
  put (put (put a d prod) d ones) d (op.xor ones 31)

structure MarkerCode (code : List Insn) (pc p src cmp d b c : Nat) : Prop where
  branch : ∀ op v, runSegment code op 1 pc v =
    if v src ≠ v cmp then .tail (address p) v else .tail (address (pc+1)) v
  unit : ∀ op v, runSegment code op 2 (pc+1) v =
    .tail (address (p+28)) (put v d (op.plus 0 0))
  spread : ∀ op v, runSegment code op 8 p v =
    .tail (address (p+8)) (spread op v src d b c)
  pairs : ∀ op v, runSegment code op 9 (p+8) v =
    .tail (address (p+17)) (pairs op v d b c)
  count : ∀ op v, runSegment code op 11 (p+17) v =
    .tail (address (p+28)) (count op v d b c)


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
