import ExecSegmentSelectCode
import RegScript.RV.Transfer

/-! A singular selector calls rs_source with the next descriptor slot.
  The caller returns with a zero status on lookup failure and advances
  the descriptor count only on success. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def sourceArgs (op : Alu) (w : Registers) :=
  let x := op.left (w 21) 4
  let t := put (put w 12 x) 12 (op.plus (w 19) x)
  put t 10 (op.plus (w 8) 0)

structure SingleCode (code : List Insn) (start source : Nat) : Prop where
  full : ∀ w, runSegment code rv 1 (start+110) w =
    if w 21 = w 26 then .tail (address (start+127)) w else .tail (address (start+111)) w
  args : ∀ op w, runSegment code op 3 (start+111) w =
    .tail (address (start+114)) (sourceArgs op w)
  call : RV64.Replay.callTarget code (start+114) = some (address source)
  test : ∀ w, runSegment code rv 1 (start+116) w =
    if w 10 ≠ 0 then .tail (address (start+37)) w else .tail (address (start+117)) w
  failed : ∀ op w, runSegment code op 1 (start+117) w =
    .tail (address (start+128)) w
  advance : ∀ op w, runSegment code op 1 (start+37) w =
    .tail (address (start+38)) (put w 21 (op.plus (w 21) 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
