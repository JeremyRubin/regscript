import ZstdBlockWidth

/-! The entropy-coded literal header occupies three through five
    bytes. The linked code reads the low three bytes unconditionally
    after its width check, and loads the others one byte at a time. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

theorem codedWidth.bounds (b : Nat) : 3 ≤ codedWidth b ∧ codedWidth b ≤ 5 := by
  have := formatBound b
  unfold codedWidth
  split <;> omega

structure CodedHeader (w t : Registers) (m : RAM) : Prop extends Fixed w t where
  state : t 10 = w 10
  data : t 11 = w 11
  len : t 12 = w 12
  out : t 13 = w 13
  limit : t 14 = w 14
  first : t 8 = byte w m
  mode : t 15 = kind (byte w m)
  width : t 16 = codedWidth (byte w m)
  word : t 17 = readLE m (codedWidth (byte w m)) (w 11)
  form : t 19 = format (byte w m)
  scaled : t 5 = 4*codedWidth (byte w m)
  bits : t 6 = 4*codedWidth (byte w m)-2

def codedLow (op : Alu) (w : Registers) (b c : Nat) :=
  let pair := op.join (op.left b 8) (w 8)
  let r := put (put (put (put w 17 b) 5 c) 17 (op.left b 8)) 17 pair
  let r := put (put r 6 (op.plus 0 2)) 5 (op.left c 16)
  put (put r 17 (op.join pair (op.left c 16))) 5 (op.left (w 16) 2)

def codedExtend (op : Alu) (w : Registers) (i shift b : Nat) :=
  let hi := op.left b shift
  put (put (put w i b) i hi) 17 (op.join hi (w 17))

def codedBits (op : Alu) (w : Registers) :=
  let r := put (put w 7 (op.addWord (w 16) 0)) 28 (op.plus 0 5)
  put r 6 (op.plus (w 5) (2^64-2))

structure CodedHeaderCode (code : List Insn) (start : Nat) : Prop where
  low : ∀ op w, runSegment code op 9 (start+41) w =
    .read 1 (op.plus (w 11) 1) fun b =>
    .read 1 (op.plus (w 11) 2) fun c =>
      let t := codedLow op w b c
      if w 19 < op.plus 0 2 then .tail (address (start+53)) t
      else .tail (address (start+50)) t
  fourth : ∀ op w, runSegment code op 3 (start+50) w =
    .read 1 (op.plus (w 11) 3) fun b =>
      .tail (address (start+53)) (codedExtend op w 6 24 b)
  bits : ∀ op w, runSegment code op 4 (start+53) w =
    let t := codedBits op w
    if op.addWord (w 16) 0 ≠ op.plus 0 5 then .tail (address (start+60)) t
    else .tail (address (start+57)) t
  fifth : ∀ op w, runSegment code op 3 (start+57) w =
    .read 1 (op.plus (w 11) 4) fun b =>
      .tail (address (start+60)) (codedExtend op w 7 32 b)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
