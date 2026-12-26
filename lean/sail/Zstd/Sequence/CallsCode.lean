import ZstdBlockCode

/-! The second and third sequence_table calls reload the mode byte.
    The compiler forms the workspace offsets with a shared s3 value. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def offsetArgs (op : Alu) (v : Registers) (b : Nat) :=
  let t := put (put v 10 b) 19 (op.plus (v 9) 2047)
  let t := put (put t 21 (op.plus (t 19) 1)) 10 (op.left b 58)
  let t := put (put t 14 (op.right (t 10) 62)) 11 (op.plus (v 2) 192)
  put (put (put t 13 (op.plus 0 1)) 10 (op.plus (v 18) 0)) 12 (op.plus (t 21) 0)

def matchArgs (op : Alu) (v : Registers) (b : Nat) :=
  let t := put (put v 10 b) 19 (op.plus (v 19) 1025)
  let t := put t 10 (op.left b 60)
  let t := put (put t 14 (op.right (t 10) 62)) 11 (op.plus (v 2) 192)
  put (put (put t 13 (op.plus 0 2)) 10 (op.plus (v 18) 0)) 12 (op.plus (t 19) 0)

structure CallsCode (code : List Insn) (start table : Nat) : Prop where
  offsets : ∀ op v, runSegment code op 9 (start+166) v =
    .read 1 (op.plus (v 20) 0) fun b => .tail (address (start+175)) (offsetArgs op v b)
  offsetCall : Replay.callTarget code (start+175) = some (address table)
  offsetResult : ∀ op v, runSegment code op 1 (start+177) v =
    (if v 10 = 0 then .tail (address (start+502)) v else .tail (address (start+178)) v)
  matchLengths : ∀ op v, runSegment code op 8 (start+178) v =
    .read 1 (op.plus (v 20) 0) fun b => .tail (address (start+186)) (matchArgs op v b)
  matchCall : Replay.callTarget code (start+186) = some (address table)
  matchResult : ∀ op v, runSegment code op 1 (start+188) v =
    (if v 10 = 0 then .tail (address (start+502)) v else .tail (address (start+189)) v)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
