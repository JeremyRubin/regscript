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
  let x := op.left (w 25) 4
  let t := put (put w 12 x) 12 (op.plus (w 19) x)
  put t 10 (op.plus (w 8) 0)

structure SingleCode (code : List Insn) (start source : Nat) : Prop where
  full : ∀ w, runSegment code rv 1 (start+133) w =
    if w 25 = w 27 then .tail (address (start+23)) w else .tail (address (start+134)) w
  args : ∀ op w, runSegment code op 3 (start+134) w =
    .tail (address (start+137)) (sourceArgs op w)
  call : RV64.Replay.callTarget code (start+137) = some (address source)
  test : ∀ w, runSegment code rv 1 (start+139) w =
    if w 10 = 0 then .tail (address (start+24)) w else .tail (address (start+140)) w
  advance : ∀ op w, runSegment code op 2 (start+140) w =
    .tail (address (start+60)) (put w 25 (op.plus (w 25) 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
