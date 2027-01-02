import ExecSliceFrame

/-! PROGRAM passes a pointer into the original leaf to rs_write_value.
  Scalar results come from the stack. Both return via the same jump. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def spanEnd (op : Alu) (w : Registers) (len : Nat) :=
  let last := op.plus (w 22) (w 20)
  let t := put (put (put w 10 len) 11 last) 11 (op.left last 32)
  put t 11 (op.right (t 11) 32)

def spanArgs (op : Alu) (w : Registers) (p : Nat) :=
  let pos := op.left (w 22) 32
  let len := op.left (w 20) 32
  let t := put (put (put w 22 pos) 12 p) 10 (op.right pos 32)
  let t := put (put t 13 len) 13 (op.right len 32)
  let t := put (put t 12 (op.plus p (t 10))) 10 (op.plus (w 9) 0)
  put t 11 (op.plus (w 8) 0)

def writeArgs (op : Alu) (w : Registers) (ptr size : Nat) :=
  let t := put (put w 12 ptr) 10 (op.plus (w 9) 0)
  put (put t 11 (op.plus (w 8) 0)) 13 (op.plus size 0)

structure WriteCode (code : List Insn) (slice writer : Nat) : Prop where
  mode : ∀ w, runSegment code rv 1 (slice+199) w =
    if w 13 = 0 then .tail (address (slice+236)) w else .tail (address (slice+200)) w
  bounds : ∀ op w, runSegment code op 5 (slice+200) w =
    .read 8 (op.plus (w 9) 80) fun len =>
      let t := spanEnd op w len
      if len < t 11 then .tail (address (slice+222)) t else .tail (address (slice+205)) t
  program : ∀ op w, runSegment code op 9 (slice+205) w =
    .read 8 (op.plus (w 9) 72) fun p =>
      .tail (address (slice+327)) (spanArgs op w p)
  scalar : ∀ op w, runSegment code op 4 (slice+323) w =
    .tail (address (slice+327)) (writeArgs op w (op.plus (w 2) 8) (w 18))
  call : Replay.callTarget code (slice+327) = some (address writer)
  resume : ∀ w, runSegment code rv 1 (slice+329) w = .tail (address (slice+223)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
