import Link.Epilogue
import RegScript.RV.Transfer

/-! The packed branch of put_bool places the eight-byte word immediately
  below its saved return address. Every predicate uses the same writer. -/
namespace RegScript.RV64.SailProof.PolicyOp.PutBool

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def loaded (op : Alu) (v : Registers) (sp pool : Nat) :=
  put (put (put v 2 sp) 13 (op.plus (v 12) 0)) 12 pool

def args (op : Alu) (w : Registers) :=
  put (put w 12 (op.plus (w 2) 16)) 13 (op.plus 0 8)

structure Code (code : List Insn) (start writer : Nat) : Prop where
  enter : ∀ op v, runSegment code op 5 start v =
    let sp := op.plus (v 2) (2^64-32)
    .write 8 (op.plus sp 24) (v 1) <|
    .read 8 (op.plus (v 10) 352) fun pool =>
      let t := loaded op v sp pool
      if pool = 0 then .tail (address (start+16)) t else .tail (address (start+5)) t
  word : ∀ op w, runSegment code op 11 (start+5) w =
    (.write 1 (op.plus (w 2) 16) (op.byte 0) <|
    .write 1 (op.plus (w 2) 17) (op.byte 0) <|
    .write 1 (op.plus (w 2) 18) (op.byte 0) <|
    .write 1 (op.plus (w 2) 19) (op.byte 0) <|
    .write 1 (op.plus (w 2) 20) (op.byte 0) <|
    .write 1 (op.plus (w 2) 21) (op.byte 0) <|
    .write 1 (op.plus (w 2) 22) (op.byte 0) <|
    .write 1 (op.plus (w 2) 23) (op.byte (w 13)) <|
      .tail (address (start+19)) (args op w))
  target : Replay.callTarget code (start+19) = some (address writer)
  room : address (start+21) < 2^64
  pop : Link.Epilogue code (start+21) 32 [(1,24)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.PutBool
