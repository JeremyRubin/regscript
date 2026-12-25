import ExecPolicyArithResultStores
import RegScript.RV.Transfer

/-! The packed product writes the high word first. Only a successful
  write reaches the second use of the same eight stack bytes. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def highWriteArgs (op : Alu) (w : Registers) (dst : Nat) :=
  let n := w 21
  let t := put (put (put w 11 dst) 10 (op.right n 8)) 12 (op.right n 16)
  let t := put (put t 13 (op.right n 24)) 14 (op.right n 32)
  let t := put (put (put t 15 (op.right n 40)) 16 (op.right n 48)) 10 (op.right n 56)
  let t := put (put t 12 (op.plus (w 2) 16)) 13 (op.plus 0 8)
  put t 10 (op.plus (w 9) 0)

def lowWriteArgs (op : Alu) (w : Registers) :=
  let n := w 20
  let t := put (put w 10 (op.right n 8)) 11 (op.right n 16)
  let t := put (put t 12 (op.right n 24)) 13 (op.right n 32)
  let t := put (put (put t 14 (op.right n 40)) 15 (op.right n 48)) 10 (op.right n 56)
  let t := put (put t 12 (op.plus (w 2) 16)) 13 (op.plus 0 8)
  put (put t 10 (op.plus (w 9) 0)) 11 (op.plus (w 8) 0)

structure WriteCode (code : List Insn) (product writer : Nat) : Prop where
  high : ∀ op w, runSegment code op 19 (product+228) w =
    .read 1 (op.plus (w 2) 15) fun dst =>
      PolicyOp.Arith.emit op (w 2) (w 21) (.tail (address (product+247)) (highWriteArgs op w dst))
  highCall : Replay.callTarget code (product+247) = some (address writer)
  check : ∀ w, runSegment code rv 1 (product+249) w =
    if w 10 = 0 then .tail (address (product+200)) w else .tail (address (product+250)) w
  low : ∀ op w, runSegment code op 19 (product+250) w =
    PolicyOp.Arith.emit op (w 2) (w 20) (.tail (address (product+269)) (lowWriteArgs op w))
  lowCall : Replay.callTarget code (product+269) = some (address writer)
  resume : ∀ w, runSegment code rv 1 (product+271) w = .tail (address (product+200)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
