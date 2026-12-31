import ExecBaseByte
import Link.Tail
import RegScript.RV.Transfer

/-! Direct and tail calls in rs_base_op. These sites depend only
  on the callee ABI and are independent of the surrounding walker. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

structure BaseForward (code : List Insn) (site dest : Nat) : Prop where
  setup : ∀ op r, runSegment code op 12 site r =
    let u := put (put (put r 10 (op.plus (r 8) 0)) 11 (op.plus (r 18) 0)) 13 (op.plus (r 9) 0)
    Spill.restore op (r 2) (fun v =>
      .tail (address (site+12)) (put v 2 (op.plus (v 2) 1648))) BaseOp.slots u
  jump : Link.tailTarget code (site+12) = some (address dest)

structure BaseTails (code : List Insn) (base hash slice : Nat) : Prop where
  hashing : BaseForward code (base+21) hash
  short : ∀ op r, runSegment code op 1 (base+185) r =
    .tail (address (base+186)) (put r 12 (op.plus 0 48))
  slicing : BaseForward code (base+186) slice

structure ToOperand (code : List Insn) (site operand offset : Nat) : Prop where
  setup : ∀ op r, runSegment code op 3 site r =
    let u := put (put r 12 (op.plus (r 2) offset)) 10 (op.plus (r 8) 0)
    .tail (address (site+3)) (put u 11 (op.plus (r 18) 0))
  call : RV64.Replay.callTarget code (site+3) = some (address operand)

structure BaseCalls (code : List Insn) (base operand segments source : Nat) : Prop where
  bits : ToOperand code (base+200) operand 528
  clear : ∀ op r, runSegment code op 2 (base+35) r =
    (.write 8 (op.plus (r 2) 1560) 0 <| .write 8 (op.plus (r 2) 1568) 0 <|
      .tail (address (base+37)) r)
  reduction : ToOperand code (base+37) operand 8
  join : ∀ op r, runSegment code op 4 (base+106) r =
    let u := put (put r 12 (op.plus (r 2) 528)) 13 (op.plus (r 2) 1560)
    let u := put (put u 10 (op.plus (r 8) 0)) 11 (op.plus (r 18) 0)
    .tail (address (base+110)) u
  joinCall : RV64.Replay.callTarget code (base+110) = some (address segments)
  equal : ∀ op r, runSegment code op 3 (base+298) r =
    let u := put (put r 11 (op.mask (r 9) 255)) 12 (op.plus (r 2) 528)
    .tail (address (base+301)) (put u 10 (op.plus (r 8) 0))
  equalCall : RV64.Replay.callTarget code (base+301) = some (address source)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
