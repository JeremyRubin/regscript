import Link.Image

/-! The Huffman-weight bitstream immediately follows the normalized
    counts. A zero length rejects before the pointer load. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def weightMarkerRegs (op : Alu) (v : Registers) (p byte : Nat) :=
  let n := op.plus (v 13) (2^64-1)
  put (put (put (put v 10 p) 13 n) 11 (op.plus p n)) 11 byte

structure WeightReadCode (code : List Insn) (start : Nat) : Prop where
  status : ∀ op v, runSegment code op 1 (start+98) v =
    if v 10 = 0 then .tail (address (start+502)) v else .tail (address (start+99)) v
  length : ∀ op v, runSegment code op 2 (start+99) v =
    .read 8 (op.plus (v 2) 736) fun n =>
      if n = 0 then .tail (address (start+502)) (put v 13 n)
      else .tail (address (start+101)) (put v 13 n)
  marker : ∀ op v, runSegment code op 5 (start+101) v =
    .read 8 (op.plus (v 2) 728) fun p =>
    .read 1 (op.plus (op.plus p (op.plus (v 13) (2^64-1))) 0) fun b =>
      let r := weightMarkerRegs op v p b
      if b = 0 then .tail (address (start+502)) r else .tail (address (start+106)) r

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
