import Link.Image
import Link.Effects

/-! The direct Huffman weight header selects one to 128 symbols.
    Each pair is unpacked high nibble first. The final low nibble
    is ignored for an odd count. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Nibbles

noncomputable section

def measure (op : Alu) (t : Registers) :=
  let head := op.mask (t 21) 255
  let n := op.plus head (2^64-126)
  put (put (put t 11 head) 12 n) 21 (op.shift n 1)

def init (op : Alu) (t : Registers) :=
  let n := op.plus (t 11) (2^64-127)
  let hi := op.left n 32
  let u := put (put (put t 12 (op.plus 0 0)) 11 n) 15 hi
  put (put u 15 (op.right hi 32)) 16 (op.plus (t 2) 212)

def source (op : Alu) (t : Registers) := op.plus (t 22) (op.shift (t 12) 1)

def loaded (op : Alu) (t : Registers) (x : Nat) :=
  let u := put (put t 17 (op.shift (t 12) 1)) 17 (source op t)
  put (put u 17 x) 5 (op.mask (t 12) 1)

def advance (op : Alu) (t : Registers) :=
  put (put t 12 (op.plus (t 12) 1)) 16 (op.plus (t 16) 1)

structure Code (code : List Insn) (start : Nat) : Prop where
  check : ∀ op t, runSegment code op 4 (start+281) t =
    let u := measure op t
    if t 23 < u 21 then .tail (address (start+502)) u else .tail (address (start+285)) u
  setup : ∀ op t, runSegment code op 6 (start+285) t = .tail (address (start+296)) (init op t)
  load : ∀ op t, runSegment code op 5 (start+296) t =
    .read 1 (op.plus (source op t) 0) fun x =>
      let u := loaded op t x
      if u 5 ≠ 0 then .tail (address (start+291)) u else .tail (address (start+301)) u
  low : ∀ op t, runSegment code op 1 (start+291) t =
    .tail (address (start+292)) (put t 17 (op.mask (t 17) 15))
  high : ∀ op t, runSegment code op 2 (start+301) t =
    .tail (address (start+292)) (put t 17 (op.right (t 17) 4))
  emit : ∀ op t, runSegment code op 4 (start+292) t =
    let u := advance op t
    .write 1 (op.plus (t 16) 0) (op.byte (t 17))
      (if u 12 = t 15 then .tail (address (start+303)) u else .tail (address (start+296)) u)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Nibbles
