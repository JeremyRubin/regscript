import Link.Image
import Link.Effects

/-! A single stream occupies the entire payload. Four streams require
    at least six literals and start with three little-endian lengths. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

def splitCount (op : Alu) (v : Registers) :=
  put (put v 15 (op.plus 0 6)) 11 (op.plus 0 0)

def jump (op : Alu) (v : Registers) (lo hi : Nat) :=
  let r := put (put v 15 lo) 16 hi
  let r := put (put r 23 (op.plus (v 23) (2^64-6))) 11 (op.plus (v 8) 3)
  let r := put (put r 11 (op.right (r 11) 2)) 16 (op.left hi 8)
  put r 15 (op.join (r 16) lo)

structure PrefixCode (code : List Insn) (start : Nat) : Prop where
  dispatch : ∀ op v, runSegment code op 2 (start+213) v =
    .write 4 (op.plus (v 2) 176) (op.low 0)
      (if v 19 = 0 then .tail (address (start+268)) v else .tail (address (start+215)) v)
  single : ∀ op v, runSegment code op 3 (start+268) v =
    .write 4 (op.plus (v 2) 180) (op.low (v 8))
    (.write 4 (op.plus (v 2) 184) (op.low (v 8))
      (if v 23 = 0 then .tail (address (start+502)) v else .tail (address (start+271)) v))
  count : ∀ op v, runSegment code op 3 (start+215) v =
    let r := splitCount op v
    if v 8 < r 15 then .tail (address (start+503)) r else .tail (address (start+218)) r
  size : ∀ op v, runSegment code op 1 (start+218) v =
    if v 23 < v 15 then .tail (address (start+503)) v else .tail (address (start+219)) v
  first : ∀ op v, runSegment code op 10 (start+219) v =
    .read 1 (op.plus (v 12) 0) fun lo =>
    .read 1 (op.plus (v 12) 1) fun hi =>
      let r := jump op v lo hi
      .write 4 (op.plus (v 2) 180) (op.low (r 11))
      (.write 4 (op.plus (v 2) 184) (op.low (r 11))
        (if r 23 < r 15 then .tail (address (start+502)) r else .tail (address (start+229)) r))
  live : ∀ op v, runSegment code op 1 (start+229) v =
    if v 15 = 0 then .tail (address (start+502)) v else .tail (address (start+230)) v


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
