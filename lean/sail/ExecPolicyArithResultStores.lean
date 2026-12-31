import ExecPolicyArithResultCode
import ExecPolicyVerifyCharge

/-! ADD and SUB share the eight-byte word stores. Both predicates
  store the low Boolean byte before seven padding zeros. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def diffRegs (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (put w 11 (op.right n 8)) 12 (op.right n 16)
  let t := put (put t 13 (op.right n 24)) 14 (op.right n 32)
  let t := put (put t 15 (op.right n 40)) 11 (op.right n 48)
  put t 10 (op.right n 56)

def emit (op : Alu) (sp n : Nat) (next : Trace) : Trace :=
  .write 1 (op.plus sp 16) (op.byte n) <|
  .write 1 (op.plus sp 17) (op.byte (op.right n 8)) <|
  .write 1 (op.plus sp 18) (op.byte (op.right n 16)) <|
  .write 1 (op.plus sp 19) (op.byte (op.right n 24)) <|
  .write 1 (op.plus sp 20) (op.byte (op.right n 32)) <|
  .write 1 (op.plus sp 21) (op.byte (op.right n 40)) <|
  .write 1 (op.plus sp 22) (op.byte (op.right n 48)) <|
  .write 1 (op.plus sp 23) (op.byte (op.right n 56)) next

structure ResultCode (code : List Insn) (policy : Nat) : Prop
    extends Dispatch code policy where
  sum : ∀ op w, runSegment code op 2 (policy+947) w =
    .tail (address (policy+1056)) (put w 10 (op.plus (w 10) (w 20)))
  difference : ∀ op w, runSegment code op 1 (policy+1055) w =
    .tail (address (policy+1056)) (put w 10 (op.minus (w 20) (w 10)))
  store : ∀ op w, runSegment code op 16 (policy+1056) w =
    emit op (w 2) (w 10) (.tail (address (policy+218)) (diffRegs op w (w 10)))
  equal : ∀ op w, runSegment code op 3 (policy+951) w =
    let n := op.xor (w 20) (w 10)
    .tail (address (policy+1073)) (put (put w 10 n) 10 (op.ltU n 1))
  less : ∀ op w, runSegment code op 1 (policy+1072) w =
    .tail (address (policy+1073)) (put w 10 (op.ltU (w 20) (w 10)))
  flag : ∀ op w, runSegment code op 9 (policy+1073) w =
    (.write 1 (op.plus (w 2) 16) (op.byte (w 10)) <|
    .write 1 (op.plus (w 2) 17) (op.byte 0) <|
    .write 1 (op.plus (w 2) 18) (op.byte 0) <|
    .write 1 (op.plus (w 2) 19) (op.byte 0) <|
    .write 1 (op.plus (w 2) 20) (op.byte 0) <|
    .write 1 (op.plus (w 2) 21) (op.byte 0) <|
    .write 1 (op.plus (w 2) 22) (op.byte 0) <|
    .write 1 (op.plus (w 2) 23) (op.byte 0) <|
      .tail (address (policy+218)) w)
  ptr : ∀ op w, runSegment code op 1 (policy+218) w =
    .tail (address (policy+219)) (put w 12 (op.plus (w 2) 16))
  size : ∀ (wide : Bool) op w, runSegment code op 2 (policy + if wide then 739 else 219) w =
    .tail (address (policy+767)) (put w 13 (op.plus 0 8))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
