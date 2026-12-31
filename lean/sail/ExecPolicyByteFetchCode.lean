import ExecPolicyByteState

/-! Byte handlers zero the second descriptor before reading any
  selector. Only the binary operations overwrite that descriptor. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

structure FetchCode (code : List Insn) (policy operand : Nat) : Prop where
  zero : ∀ op w, runSegment code op 2 (policy+20) w =
    .write 8 (op.plus (w 2) 560) 0 (
      .write 8 (op.plus (w 2) 568) 0 (.tail (address (policy+22)) w))
  first : Pair.Site code policy operand (policy+22) 576
  select : ∀ op w, runSegment code op 2 (policy+28) w =
    let t := put w 10 (op.plus 0 39)
    if t 10 < w 18 then .tail (address (policy+260)) t else .tail (address (policy+30)) t
  second : Pair.Site code policy operand (policy+30) 560
  binary : ∀ op w, runSegment code op 2 (policy+36) w =
    .read 8 (op.plus (w 2) 568) fun n => .tail (address (policy+261)) (put w 10 n)
  unary : ∀ op w, runSegment code op 1 (policy+260) w =
    .tail (address (policy+261)) (put w 10 (op.plus 0 0))

def index (kind : Kind) : Fin 47 := ⟨kind.code.toNat, by cases kind <;> decide⟩

structure Linked (text bytes : List Nat) (addr policy operand source : Nat) : Prop where
  fetch : FetchCode (loadLinked text 0) policy operand
  reader : SourceOp.OperandCode (loadLinked text 0) operand source
  target : ∀ {domain m}, Link.Rodata domain addr bytes m → ∀ kind : Kind,
    Target domain m policy (index kind) 20

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
