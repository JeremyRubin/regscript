import ExecPolicyArithResultCode
import ExecPolicyVerifyCharge

/-! ADD and SUB emit the low half of the word first. The two
  predicates check packed mode before sharing the final four
  stores and the transfer to the ordinary value writer. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def sumRegs (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (put (put w 19 n) 10 (op.right n 8)) 11 (op.right n 16)
  let t := put (put t 12 (op.right n 24)) 13 (op.right n 32)
  let t := put (put t 14 (op.right n 40)) 15 (op.right n 48)
  put t 10 (op.right n 56)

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

def packedCheck (code : List Insn) (policy start alt : Nat) : Prop :=
  ∀ op w, runSegment code op 2 (policy+start) w =
    .read 8 (op.plus (w 8) 352) fun pool =>
      if pool = 0 then .tail (address (policy+alt)) (put w 10 pool)
      else .tail (address (policy+start+2)) (put w 10 pool)

structure ResultCode (code : List Insn) (bytes : List Nat) (addr policy : Nat) : Prop
    extends Dispatch code bytes addr policy where
  sum : ∀ op w, runSegment code op 17 (policy+1033) w =
    let n := op.plus (w 19) (w 20)
    emit op (w 2) n (.tail (address (policy+287)) (sumRegs op w n))
  difference : ∀ op w, runSegment code op 17 (policy+1162) w =
    let n := op.minus (w 20) (w 19)
    emit op (w 2) n (.tail (address (policy+287)) (diffRegs op w n))
  eqMode : packedCheck code policy 1153 1248
  ltMode : packedCheck code policy 1179 1254
  equal : ∀ op w, runSegment code op 7 (policy+1155) w =
    let n := op.xor (w 20) (w 19)
    padding op (w 2) (.tail (address (policy+1186)) (put (put w 10 n) 10 (op.ltU n 1)))
  less : ∀ op w, runSegment code op 5 (policy+1181) w =
    padding op (w 2) (.tail (address (policy+1186)) (put w 10 (op.ltU (w 20) (w 19))))
  flag : ∀ op w, runSegment code op 5 (policy+1186) w =
    (.write 1 (op.plus (w 2) 20) (op.byte 0) <|
    .write 1 (op.plus (w 2) 21) (op.byte 0) <|
    .write 1 (op.plus (w 2) 22) (op.byte 0) <|
    .write 1 (op.plus (w 2) 23) (op.byte (w 10)) <|
      .tail (address (policy+287)) w)
  ptr : ∀ op w, runSegment code op 2 (policy+287) w =
    .tail (address (policy+838)) (put w 12 (op.plus (w 2) 16))
  size : ∀ op w, runSegment code op 1 (policy+838) w =
    .tail (address (policy+839)) (put w 13 (op.plus 0 8))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
