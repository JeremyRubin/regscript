import Link.Image
import Link.Effects

/-! An exhausted quota must coincide with the end of the bit stream.
    The common tail restores the saved command destination. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

def nextStream (op : Alu) (u : Registers) (index segment total : Nat) :=
  let v := put (put (put u 15 (op.signed 32 index)) 14 (op.signed 32 segment)) 13 (op.signed 32 total)
  put v 15 (op.plus (v 15) 1)

structure AdvanceCode (code : List Insn) (start : Nat) : Prop where
  available : ∀ op u, runSegment code op 1 (start+1343) u =
    .read 4 (op.plus (u 2) 184) fun n =>
      .tail (address (start+1344)) (put u 14 (op.signed 32 n))
  someLeft : ∀ op u, runSegment code op 1 (start+1344) u =
    if u 14 ≠ 0 then .tail (address (start+1249)) u else .tail (address (start+1345)) u
  exactEnd : ∀ op u, runSegment code op 2 (start+1345) u =
    .read 4 (op.plus (u 13) 8) fun left =>
      let v := put u 13 (op.signed 32 left)
      if op.signed 32 left ≠ 0 then .tail (address (start+502)) v else .tail (address (start+1347)) v
  select : ∀ op u, runSegment code op 6 (start+1347) u =
    .read 4 (op.plus (u 2) 176) fun index =>
    .read 4 (op.plus (u 2) 180) fun segment =>
    .read 4 (op.plus (u 2) 108) fun total =>
      let v := nextStream op u index segment total
      .write 4 (op.plus (u 2) 176) (op.low (v 15)) <|
        if v 14 < v 13 then .tail (address (start+1248)) v else .tail (address (start+1353)) v
  last : ∀ op u, runSegment code op 2 (start+1353) u =
    .tail (address (start+1248)) (put u 14 (op.plus (u 13) 0))
  save : ∀ op u, runSegment code op 1 (start+1248) u =
    .write 4 (op.plus (u 2) 184) (op.low (u 14)) (.tail (address (start+1249)) u)
  more : ∀ op u, runSegment code op 4 (start+1249) u =
    let v := put (put u 10 (op.subWord (u 10) (u 12))) 15 (op.plus (u 14) 0)
    .read 8 (op.plus (u 2) 24) fun dst =>
      let v := put v 12 dst
      if v 10 = 0 then .tail (address (start+1368)) v else .tail (address (start+1253)) v

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
