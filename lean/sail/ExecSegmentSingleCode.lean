import ExecSegmentSelectCode

/-! A singular selector calls rs_source with the next descriptor slot.
  Only success increments the local count. -/
namespace RegScript.RV64.SailProof.SegmentOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def sourceArgs (op : Alu) (w : Registers) :=
  let x := op.left (w 14) 4
  put (put (put w 8 (op.plus (w 13) 0)) 14 x) 12 (op.plus (w 12) x)

structure SingleCode (code : List Insn) (start source : Nat) : Prop where
  full : ∀ op w, runSegment code op 3 (start+62) w =
    .read 8 (op.plus (w 13) 0) fun n =>
      let t := put (put w 14 n) 15 (op.plus 0 64)
      if n ≠ t 15 then .tail (address (start+67)) t else .tail (address (start+65)) t
  args : ∀ op w, runSegment code op 3 (start+67) w =
    .tail (address (start+70)) (sourceArgs op w)
  call : RV64.Replay.callTarget code (start+70) = some (address source)
  test : ∀ op w, runSegment code op 1 (start+72) w =
    if w 10 = 0 then .tail (address (start+77)) w else .tail (address (start+73)) w
  advance : ∀ op w, runSegment code op 3 (start+73) w =
    .read 8 (op.plus (w 8) 0) fun n =>
      .write 8 (op.plus (w 8) 0) (op.plus n 1) <|
        .tail (address (start+76)) (put (put w 10 n) 10 (op.plus n 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
