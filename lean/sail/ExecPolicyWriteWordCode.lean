import Link.Epilogue
import RegScript.RV.Transfer

/-! write_word emits the low four bytes first, then the high four.
  The stack word uses little-endian order. -/
namespace RegScript.RV64.SailProof.PolicyOp.WriteWord

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def digits (op : Alu) (v : Registers) (sp : Nat) :=
  let n := v 12
  let t := put (put (put v 2 sp) 13 (op.right n 8)) 14 (op.right n 16)
  let t := put (put t 15 (op.right n 24)) 16 (op.right n 32)
  put t 17 (op.right n 40)

def args (op : Alu) (w : Registers) :=
  let t := put (put w 13 (op.right (w 12) 48)) 12 (op.right (w 12) 56)
  put (put t 12 (op.plus (w 2) 0)) 13 (op.plus 0 8)

structure Code (code : List Insn) (start writer : Nat) : Prop where
  enter : ∀ op v, runSegment code op 7 start v =
    let sp := op.plus (v 2) (2^64-16)
    .write 8 (op.plus sp 8) (v 1) <|
      .tail (address (start+7)) (digits op v sp)
  word : ∀ op w, runSegment code op 12 (start+7) w =
    (.write 1 (op.plus (w 2) 0) (op.byte (w 12)) <|
    .write 1 (op.plus (w 2) 1) (op.byte (w 13)) <|
    .write 1 (op.plus (w 2) 2) (op.byte (w 14)) <|
    .write 1 (op.plus (w 2) 3) (op.byte (w 15)) <|
    .write 1 (op.plus (w 2) 4) (op.byte (w 16)) <|
    .write 1 (op.plus (w 2) 5) (op.byte (w 17)) <|
    .write 1 (op.plus (w 2) 6) (op.byte (op.right (w 12) 48)) <|
    .write 1 (op.plus (w 2) 7) (op.byte (op.right (w 12) 56)) <|
      .tail (address (start+19)) (args op w))
  target : Replay.callTarget code (start+19) = some (address writer)
  room : address (start+21) < 2^64
  pop : Link.Epilogue code (start+21) 16 [(1,8)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.WriteWord
