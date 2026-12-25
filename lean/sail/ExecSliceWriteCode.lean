import ExecSliceFrame

/-! PROGRAM passes a pointer into the original leaf to rs_write_value.
  Scalar results come from the stack. Both return via the same jump. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def spanEnd (op : Alu) (w : Registers) (len : Nat) :=
  put (put w 10 len) 11 (op.plus (w 21) (w 18))

def writeArgs (op : Alu) (w : Registers) (ptr size : Nat) :=
  let t := put (put w 12 ptr) 10 (op.plus (w 9) 0)
  put (put t 11 (op.plus (w 8) 0)) 13 (op.plus size 0)

structure WriteCode (code : List Insn) (slice writer : Nat) : Prop where
  mode : ∀ w, runSegment code rv 1 (slice+122) w =
    if w 13 = 0 then .tail (address (slice+153)) w else .tail (address (slice+123)) w
  bounds : ∀ op w, runSegment code op 3 (slice+123) w =
    .read 8 (op.plus (w 9) 88) fun len =>
      let t := spanEnd op w len
      if len < t 11 then .tail (address (slice+140)) t else .tail (address (slice+126)) t
  program : ∀ op w, runSegment code op 6 (slice+126) w =
    .read 8 (op.plus (w 9) 80) fun p =>
      .tail (address (slice+225)) (writeArgs op (put w 12 p) (op.plus p (w 21)) (w 18))
  scalar : ∀ op w, runSegment code op 4 (slice+221) w =
    .tail (address (slice+225)) (writeArgs op w (op.plus (w 2) 0) (w 19))
  call : Replay.callTarget code (slice+225) = some (address writer)
  resume : ∀ w, runSegment code rv 1 (slice+227) w = .tail (address (slice+141)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
