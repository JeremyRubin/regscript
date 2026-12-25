import ZstdFseCode

/-! read_fse computes the number of bits in a frequency field with
    a word-sized spread followed by a parallel population count. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

def spread (op : Alu) (x n : Nat) := op.join x (op.shift x n)

def spreadWord (op : Alu) (x : Nat) :=
  let lo := spread op (spread op x 1) 2
  let hi := spread op (spread op lo 4) 8
  spread op hi 16

def spreadStep (op : Alu) (w : Registers) (n : Nat) :=
  let shifted := op.shift (w 11) n
  put (put w 22 shifted) 11 (op.join (w 11) shifted)

def spreadRegs (op : Alu) (w : Registers) :=
  let lo := spreadStep op (spreadStep op w 1) 2
  let hi := spreadStep op (spreadStep op lo 4) 8
  spreadStep op hi 16

/-- The masks are hoisted out of the loop. The last shift is a
    logical word shift, so the count includes only the low 32 bits. -/
def countBits (op : Alu) (m1 m2 m4 scale bits : Nat) :=
  let inv := op.xor bits (2^64-1)
  let pairs := op.minus inv (op.mask (op.right inv 1) m1)
  let quads := op.plus (op.mask pairs m2) (op.mask (op.right pairs 2) m2)
  let bytes := op.mask (op.plus quads (op.right quads 4)) m4
  op.xor (op.shift (op.mul bytes scale) 24) 31

def countRegs (op : Alu) (w : Registers) :=
  let inv := op.xor (w 11) (2^64-1)
  let high := op.right inv 1
  let odd := op.mask high (w 7)
  let pairs := op.minus inv odd
  let a := put (put (put (put w 11 inv) 22 high) 22 odd) 11 pairs
  let low := op.mask pairs (w 28)
  let high := op.right pairs 2
  let upper := op.mask high (w 28)
  let quads := op.plus low upper
  let b := put (put (put (put a 22 low) 11 high) 11 upper) 11 quads
  let high := op.right quads 4
  let sum := op.plus quads high
  let bytes := op.mask sum (w 29)
  let total := op.mul bytes (w 31)
  let c := put (put (put (put b 22 high) 11 sum) 11 bytes) 11 total
  let ones := op.shift total 24
  put (put c 11 ones) 22 (op.xor ones 31)

structure WidthCode (code : List Insn) (start : Nat) : Prop where
  room : ∀ op w, runSegment code op 1 (start+68) w =
    (if w 13 ≥ w 15 then .tail (address (start+20)) w
     else .tail (address (start+69)) w)
  seed : ∀ op w, runSegment code op 2 (start+69) w =
    let x := op.addWord (w 19) 1
    if x ≥ w 16 then .tail (address (start+75)) (put w 11 x)
    else .tail (address (start+71)) (put w 11 x)
  spread : ∀ op w, runSegment code op 10 (start+75) w =
    .tail (address (start+85)) (spreadRegs op w)
  count : ∀ op w, runSegment code op 14 (start+85) w =
    .tail (address (start+99)) (countRegs op w)
  enough : ∀ op w, runSegment code op 1 (start+99) w =
    (if w 30 ≥ w 22 then .tail (address (start+73)) w
     else .tail (address (start+100)) w)
  ready : ∀ op w, runSegment code op 2 (start+73) w =
    .tail (address (start+122)) (put w 24 (op.plus (w 21) 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
