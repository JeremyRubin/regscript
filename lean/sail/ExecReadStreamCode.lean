import ExecBaseByte

/-! READ rejects an empty request before rs_take. The two descriptor
  loads occur only after a successful take. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure ReadStream (code : List Insn) (start take : Nat) : Prop where
  count : ∀ op w, runSegment code op 2 (start+144) w =
    .read 1 (op.plus (w 2) 16) fun n =>
      if n = 0 then .tail (address (start+423)) (put w 11 n)
      else .tail (address (start+146)) (put w 11 n)
  args : ∀ op w, runSegment code op 2 (start+146) w =
    .tail (address (start+148))
      (put (put w 10 (op.plus (w 8) 40)) 12 (op.plus (w 2) 536))
  call : Replay.callTarget code (start+148) = some (address take)
  status : ∀ w, runSegment code rv 1 (start+150) w =
    if w 10 = 0 then .tail (address (start+423)) w else .tail (address (start+151)) w
  span : ∀ op w, runSegment code op 3 (start+151) w =
    .read 8 (op.plus (w 2) 536) fun ptr =>
    .read 8 (op.plus (w 2) 544) fun size =>
      .tail (address (start+419)) (put (put w 12 ptr) 13 size)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
