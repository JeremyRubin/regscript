import Link.Image

/-! One Huffman stream. The cursor starts immediately below the
    highest set bit of the last input byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

def singleRead (op : Alu) (v : Registers) (x : Nat) :=
  let n := op.plus (v 23) (2^64-1)
  put (put (put v 11 n) 15 (op.plus (v 12) n)) 15 x

def singleMark (op : Alu) (v : Registers) :=
  put (put v 12 (op.plus 0 1)) 11 (op.left (v 11) 3)

structure SingleCode (code : List Insn) (start : Nat) : Prop where
  read : ∀ op v, runSegment code op 4 (start+271) v =
    let n := op.plus (v 23) (2^64-1)
    .read 1 (op.plus (op.plus (v 12) n) 0) fun x =>
      let t := singleRead op v x
      if x = 0 then .tail (address (start+502)) t else .tail (address (start+275)) t
  mark : ∀ op v, runSegment code op 3 (start+275) v =
    .write 8 (op.plus (v 2) 112) (v 12) (.tail (address (start+278)) (singleMark op v))
  finish : ∀ op v, runSegment code op 3 (start+419) v =
    let t := put v 11 (op.plus (v 12) (v 11))
    .write 4 (op.plus (v 2) 120) (op.low (t 11)) (.tail (address (start+130)) t)


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
