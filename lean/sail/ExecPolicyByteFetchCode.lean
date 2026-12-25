import ExecPolicyByteState

/-! Byte handlers zero the second descriptor before reading any
  selector. Only the binary operations overwrite that descriptor. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

structure FetchCode (code : List Insn) (policy operand : Nat) : Prop where
  zero : ∀ op w, runSegment code op 2 (policy+87) w =
    .write 8 (op.plus (w 2) 544) 0 (
      .write 8 (op.plus (w 2) 552) 0 (.tail (address (policy+89)) w))
  first : Pair.Site code policy operand (policy+89) 560
  select : ∀ op w, runSegment code op 2 (policy+95) w =
    let t := put w 10 (op.plus 0 39)
    if t 10 < w 18 then .tail (address (policy+341)) t else .tail (address (policy+97)) t
  second : Pair.Site code policy operand (policy+97) 544
  binary : ∀ op w, runSegment code op 2 (policy+103) w =
    .read 8 (op.plus (w 2) 552) fun n => .tail (address (policy+342)) (put w 10 n)
  unary : ∀ op w, runSegment code op 1 (policy+341) w =
    .tail (address (policy+342)) (put w 10 (op.plus 0 0))

def index (kind : Kind) : Fin 47 := ⟨kind.code.toNat, by cases kind <;> decide⟩

structure Linked (text bytes : List Nat) (addr policy operand source : Nat) : Prop where
  fetch : FetchCode (loadLinked text 0) policy operand
  reader : SourceOp.OperandCode (loadLinked text 0) operand source
  target : ∀ {domain m}, Link.Rodata domain addr bytes m → ∀ kind : Kind,
    Target domain m policy (index kind) 87

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
