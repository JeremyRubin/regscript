import ExecPolicyUnary

/-! Instantiate the shared truth handler at the policy table entries
  for TRUTH and NOT. Keep both pre-debit failure exits unchanged. -/
namespace RegScript.RV64.SailProof.PolicyOp.Unary

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {pc policy fuel putBool operand source addr p len : Nat}
  {work : Work} {sel : UInt8} {bs : List UInt8}

structure Linked (text bytes : List Nat) (addr policy operand source putBool : Nat) : Prop where
  verify : VerifyHandler text bytes addr policy operand source
  code : Code (loadLinked text 0) policy putBool
  truthTarget : ∀ {domain m}, Link.Rodata domain addr bytes m → Target domain m policy 3 139
  notTarget : ∀ {domain m}, Link.Rodata domain addr bytes m → Target domain m policy 10 139

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy putBool : Nat) (m : RAM) (work : Work) (value : Option (List UInt8)) :=
  TruthResult text domain s v pc m work value fun a bit =>
    AtPut text domain s v pc policy putBool a (if v 12 = 10 then !bit else bit)

theorem Linked.run {value : Option (List UInt8)}
    (linked : Linked text bytes addr policy operand source putBool)
    (entry : Entry (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (kind : v 12 = 3 ∨ v 12 = 10)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (sel::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr)
    (resolve : ∀ {t n}, VerifyCall domain v t pc policy sel (verifyRAM v len (sel::bs) m) →
      Link.AtPC text domain s n source t (verifyRAM v len (sel::bs) m) →
      SourceOp.Reads text domain s t (policy+144) (verifyRAM v len (sel::bs) m) value) :
    Result text domain s v pc policy putBool (verifyRAM v len (sel::bs) m) work value := by
  have table : ∃ i : Fin 47, v 12 = i.val ∧
      ∀ {d a}, Link.Rodata d addr bytes a → Target d a policy i 139 := by
    rcases kind with truth | negate
    · exact ⟨3, truth, linked.truthTarget⟩
    exact ⟨10, negate, linked.notTarget⟩
  obtain ⟨i, index, target⟩ := table
  have out := linked.verify.shared target entry image hit stack index data
    header above below wire input apart rom safe resolve
  exact out.map (fun tested => linked.code.applyBit linked.verify.handler image kind tested)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Unary
