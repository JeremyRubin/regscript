import Link.Epilogue
import RegScript.RV.Transfer

/-! put_bool places the eight-byte word immediately
  below its saved return address. Every predicate uses the same writer. -/
namespace RegScript.RV64.SailProof.PolicyOp.PutBool

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def args (op : Alu) (w : Registers) :=
  put (put w 12 (op.plus (w 2) 0)) 13 (op.plus 0 8)

structure Code (code : List Insn) (start writer : Nat) : Prop where
  enter : ∀ op v, runSegment code op 2 start v =
    let sp := op.plus (v 2) (2^64-16)
    .write 8 (op.plus sp 8) (v 1) <|
      .tail (address (start+2)) (put v 2 sp)
  word : ∀ op w, runSegment code op 10 (start+2) w =
    (.write 1 (op.plus (w 2) 0) (op.byte 0) <|
    .write 1 (op.plus (w 2) 1) (op.byte 0) <|
    .write 1 (op.plus (w 2) 2) (op.byte 0) <|
    .write 1 (op.plus (w 2) 3) (op.byte 0) <|
    .write 1 (op.plus (w 2) 4) (op.byte 0) <|
    .write 1 (op.plus (w 2) 5) (op.byte 0) <|
    .write 1 (op.plus (w 2) 6) (op.byte 0) <|
    .write 1 (op.plus (w 2) 7) (op.byte (w 12)) <|
      .tail (address (start+12)) (args op w))
  target : Replay.callTarget code (start+12) = some (address writer)
  room : address (start+14) < 2^64
  pop : Link.Epilogue code (start+14) 16 [(1,8)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.PutBool
