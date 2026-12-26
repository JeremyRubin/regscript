import ExecPolicyArithResultCode
import ExecPolicyVerifyCharge

/-! ADD and SUB share the eight-byte word stores. Both predicates
  zero-pad the leading bytes and use the last byte for the Boolean. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def diffRegs (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (put (put w 10 n) 11 (op.right n 8)) 12 (op.right n 16)
  let t := put (put t 13 (op.right n 24)) 14 (op.right n 32)
  let t := put (put t 15 (op.right n 40)) 16 (op.right n 48)
  put t 10 (op.right n 56)

def emit (op : Alu) (sp n : Nat) (next : Trace) : Trace :=
  .write 1 (op.plus sp 20) (op.byte (op.right n 24)) <|
  .write 1 (op.plus sp 21) (op.byte (op.right n 16)) <|
  .write 1 (op.plus sp 22) (op.byte (op.right n 8)) <|
  .write 1 (op.plus sp 23) (op.byte n) <|
  .write 1 (op.plus sp 16) (op.byte (op.right n 56)) <|
  .write 1 (op.plus sp 17) (op.byte (op.right n 48)) <|
  .write 1 (op.plus sp 18) (op.byte (op.right n 40)) <|
  .write 1 (op.plus sp 19) (op.byte (op.right n 32)) next

def padding (op : Alu) (sp : Nat) (next : Trace) : Trace :=
  .write 1 (op.plus sp 16) (op.byte 0) <|
  .write 1 (op.plus sp 17) (op.byte 0) <|
  .write 1 (op.plus sp 18) (op.byte 0) <|
  .write 1 (op.plus sp 19) (op.byte 0) next

structure ResultCode (code : List Insn) (policy : Nat) : Prop
    extends Dispatch code policy where
  sum : ∀ op w, runSegment code op 2 (policy+829) w =
    .tail (address (policy+984)) (put w 10 (op.plus (w 10) (w 20)))
  difference : ∀ op w, runSegment code op 1 (policy+983) w =
    .tail (address (policy+984)) (put w 10 (op.minus (w 20) (w 10)))
  store : ∀ op w, runSegment code op 16 (policy+984) w =
    emit op (w 2) (w 10) (.tail (address (policy+235)) (diffRegs op w (w 10)))
  equal : ∀ op w, runSegment code op 7 (policy+941) w =
    let n := op.xor (w 20) (w 10)
    padding op (w 2) (.tail (address (policy+1005)) (put (put w 10 n) 10 (op.ltU n 1)))
  less : ∀ op w, runSegment code op 5 (policy+1000) w =
    padding op (w 2) (.tail (address (policy+1005)) (put w 10 (op.ltU (w 20) (w 10))))
  flag : ∀ op w, runSegment code op 5 (policy+1005) w =
    (.write 1 (op.plus (w 2) 20) (op.byte 0) <|
    .write 1 (op.plus (w 2) 21) (op.byte 0) <|
    .write 1 (op.plus (w 2) 22) (op.byte 0) <|
    .write 1 (op.plus (w 2) 23) (op.byte (w 10)) <|
      .tail (address (policy+235)) w)
  ptr : ∀ op w, runSegment code op 2 (policy+235) w =
    .tail (address (policy+695)) (put w 12 (op.plus (w 2) 16))
  size : ∀ op w, runSegment code op 1 (policy+695) w =
    .tail (address (policy+696)) (put w 13 (op.plus 0 8))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
