import Link.Image
import Link.Effects

/-! Linked Huffman table construction. Counts first become offsets,
    then each symbol advances the cursor of its own rank. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Canonical

noncomputable section

def init (op : Alu) (v : Registers) :=
  let r := put (put v 5 (op.plus 0 0)) 16 (op.addWord (v 11) 1)
  let first := op.plus (v 2) 476
  let r := put (put r 11 (op.plus (v 17) 1)) 6 first
  let hi := op.left (v 17) 32
  let bytes := op.right hi 30
  put (put (put r 17 hi) 17 bytes) 17 (op.plus first bytes)

def offset (op : Alu) (r : Registers) (bin : Nat) :=
  let size := op.leftWord (op.signed 32 bin) (r 15)
  let t := put (put r 7 (op.signed 32 bin)) 6 (op.plus (r 6) 4)
  put (put (put t 7 size) 5 (op.plus size (r 5))) 15 (op.plus (r 15) 1)

def symbols (op : Alu) (r : Registers) :=
  let high := op.left (r 16) 32
  let t := put (put r 15 (op.plus 0 0)) 5 high
  let t := put (put t 16 (op.plus (r 2) 212)) 17 (op.plus 0 1)
  put (put t 5 (op.right high 32)) 6 (op.plus (r 2) 472)

structure OffsetCode (code : List Insn) (start : Nat) : Prop where
  setup : ∀ op v, runSegment code op 7 (start+597) v =
    .tail (address (start+604)) (init op v)
  update : ∀ op r, runSegment code op 7 (start+604) r =
    .read 4 (op.plus (r 6) 0) fun bin =>
      let t := offset op r bin
      .write 4 (op.plus (r 6) 0) (op.low (r 5))
        (if t 6 ≠ r 17 then .tail (address (start+604)) t else .tail (address (start+611)) t)

structure RankCode (code : List Insn) (start : Nat) : Prop extends OffsetCode code start where
  check : ∀ op r, runSegment code op 1 (start+611) r =
    (if r 16 = 0 then .tail (address (start+213)) r else .tail (address (start+612)) r)
  first : ∀ op r, runSegment code op 7 (start+612) r =
    .tail (address (start+621)) (symbols op r)

def lookup (op : Alu) (r : Registers) :=
  op.plus (r 6) (op.left (r 30) 2)

def entry (op : Alu) (r : Registers) (idx : Nat) :=
  let sym := op.left (r 15) 8
  let bits := op.subWord (r 11) (r 30)
  let t := put (put (put r 28 sym) 31 bits) 7 (op.left (r 30) 2)
  let t := put (put t 7 (lookup op r)) 29 (op.signed 32 idx)
  let shift := op.plus (r 30) (2^64-1)
  put (put (put t 28 (op.join bits sym)) 30 shift) 30 (op.leftWord (r 17) shift)

def emit (op : Alu) (r : Registers) :=
  let high := op.left (r 29) 32
  let off := op.right high 31
  let t := put (put (put r 31 high) 29 (op.plus (r 29) 1)) 31 off
  put (put t 31 (op.plus (r 20) off)) 30 (op.addWord (r 30) (2^64-1))

structure SymbolCode (code : List Insn) (start : Nat) : Prop where
  next : ∀ op r, runSegment code op 2 (start+619) r =
    let t := put r 15 (op.plus (r 15) 1)
    if t 15 = r 5 then .tail (address (start+213)) t else .tail (address (start+621)) t
  load : ∀ op r, runSegment code op 3 (start+621) r =
    let src := op.plus (r 16) (r 15)
    .read 1 (op.plus src 0) fun w =>
      let t := put (put r 7 src) 30 w
      if w = 0 then .tail (address (start+619)) t else .tail (address (start+624)) t
  prepare : ∀ op r, runSegment code op 8 (start+624) r =
    .read 4 (op.plus (lookup op r) 0) fun idx =>
      .tail (address (start+632)) (entry op r idx)
  save : ∀ op r, runSegment code op 2 (start+639) r =
    .write 4 (op.plus (r 7) 0) (op.low (r 29)) (.tail (address (start+619)) r)

def WriteCode (code : List Insn) (start : Nat) : Prop :=
  ∀ op r, runSegment code op 7 (start+632) r =
    let t := emit op r
    .write 2 (op.plus (t 31) 0) (op.half (r 28))
      (if t 30 ≠ 0 then .tail (address (start+632)) t else .tail (address (start+639)) t)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Canonical
