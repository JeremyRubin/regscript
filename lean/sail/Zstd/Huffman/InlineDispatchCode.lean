import Link.Image
import Link.Effects

/-! The command loop has already saved the output target at sp+24.
    It consumes at most the active quota on each visit. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

def reserve (op : Alu) (u : Registers) (index total : Nat) :=
  let v := put (put (put u 13 index) 16 (op.signed 32 total)) 14 (op.subWord (u 15) (u 12))
  let v := put (put v 13 (op.left index 4)) 16 (op.subWord (v 16) (u 12))
  let v := put v 17 (op.plus (u 2) 112)
  put v 13 (op.plus (v 17) (v 13))

def startStream (op : Alu) (u : Registers) (left : Nat) :=
  let v := put (put u 16 (op.signed 32 left)) 14 (op.plus (u 12) 0)
  let v := put v 15 (op.plus (u 18) 0)
  put (put v 19 (op.plus 0 63)) 24 (op.plus 0 8)

structure DispatchCode (code : List Insn) (start : Nat) : Prop where
  entry : ∀ op u, runSegment code op 4 (start+1244) u =
    .read 4 (op.plus (u 2) 184) fun available =>
    .read 8 (op.plus (u 2) 24) fun dst =>
      .tail (address (start+1253))
        (put (put (put u 15 (op.signed 32 available)) 11 dst) 10 (op.plus (u 22) 0))
  choose : ∀ op u, runSegment code op 2 (start+1253) u =
    let v := put u 12 (op.plus (u 10) 0)
    if u 10 < u 15 then .tail (address (start+1256)) v else .tail (address (start+1255)) v
  all : ∀ op u, runSegment code op 1 (start+1255) u =
    .tail (address (start+1256)) (put u 12 (op.plus (u 15) 0))
  take : ∀ op u, runSegment code op 10 (start+1256) u =
    .read 4 (op.plus (u 2) 176) fun index =>
    .read 4 (op.plus (u 2) 108) fun total =>
      let v := reserve op u index total
      .write 4 (op.plus (u 2) 184) (op.low (v 14)) <|
      .write 4 (op.plus (u 2) 108) (op.low (v 16)) <|
        if u 15 = 0 then .tail (address (start+1344)) v else .tail (address (start+1266)) v
  bits : ∀ op u, runSegment code op 5 (start+1266) u =
    .read 4 (op.plus (u 13) 8) fun left =>
      .tail (address (start+1271)) (startStream op u left)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
