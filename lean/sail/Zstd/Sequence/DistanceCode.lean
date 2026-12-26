import Link.Image

/-! A null tape selects the direct output path. The unsigned branch
    checks distance minus one against the position after the literals. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def distanceLoad (op : Alu) (w : Registers) (tape pos : Nat) :=
  put (put w 11 tape) 10 (op.signed 32 pos)

def distanceRegs (op : Alu) (w : Registers) :=
  let r := put (put w 12 (op.plus 0 0)) 11 (op.addWord (w 10) (w 22))
  put r 13 (op.addWord (w 23) (2^64-1))

structure DistanceCode (code : List Insn) (start : Nat) : Prop where
  load : ∀ op w, runSegment code op 3 (start+1182) w =
    .read 8 (op.plus (w 8) 16) fun tape =>
    .read 4 (op.plus (w 8) 8) fun pos =>
      let r := distanceLoad op w tape pos
      if tape = 0 then .tail (address (start+1210)) r else .tail (address (start+1185)) r
  check : ∀ op w, runSegment code op 4 (start+1210) w =
    let r := distanceRegs op w
    if r 13 ≥ r 11 then .tail (address (start+502)) r else .tail (address (start+1214)) r

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
