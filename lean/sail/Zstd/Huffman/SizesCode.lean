import Link.Image

/-! Linked literal-size and encoded-size guards. The literal count
    reaches the stack before either guard. The new input cursor is
    installed only after both checks pass. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def decodedRegs (op : Alu) (w : Registers) :=
  let sizes := op.right (w 17) 4
  let ones := op.plus 0 (2^64-1)
  let high := op.leftWord ones (w 6)
  let mask := op.xor high (2^64-1)
  let count := op.mask sizes mask
  let t := put (put (put w 7 sizes) 28 ones) 6 high
  put (put (put t 6 mask) 8 count) 6 (op.plus count (2^64-1))

def encodedRegs (op : Alu) (w : Registers) :=
  let shift := op.join (w 5) 2
  let t := put (put w 6 (op.minus (w 12) (w 16))) 12 shift
  put t 23 (op.right (w 17) (shift%64))

def codedCursor (op : Alu) (w : Registers) :=
  let data := op.plus (w 11) (w 16)
  let t := put (put w 12 data) 18 (op.minus (w 6) (w 23))
  put (put t 11 (op.plus 0 2)) 9 (op.plus data (w 23))

structure SizesCode (code : List Insn) (start : Nat) : Prop where
  count : ∀ op w, runSegment code op 8 (start+60) w =
    let t := decodedRegs op w
    .write 4 (op.plus (w 2) 108) (op.low (t 8)) <|
      if t 6 ≥ w 14 then .tail (address (start+502)) t else .tail (address (start+68)) t
  size : ∀ op w, runSegment code op 4 (start+68) w =
    let t := encodedRegs op w
    if t 6 < t 23 then .tail (address (start+502)) t else .tail (address (start+72)) t
  cursor : ∀ op w, runSegment code op 7 (start+72) w =
    let t := codedCursor op w
    .write 8 (op.plus (w 2) 192) (t 9) <|
    .write 8 (op.plus (w 2) 200) (t 18) <|
      if w 15 ≠ t 11 then .tail (address (start+211)) t else .tail (address (start+79)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
