import ExecPolicyVerifyReturn
import ExecPolicyRun

/-! Run the policy handler from its table entry through return.
  Resolve the operand in RAM after the stack spills and reader update. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand addr p len : Nat}
  {sel : UInt8} {bs : List UInt8}

open WalkBatch CSource.Charge

variable {work : Work} {n : Nat}

structure VerifyHandler (text bytes : List Nat) (addr policy operand source : Nat) : Prop where
  handler : VerifyCode (loadLinked text 0) policy operand
  reader : SourceOp.OperandCode (loadLinked text 0) operand source
  target : ∀ {domain m}, Link.Rodata domain addr bytes m → Target domain m policy 19 140

def verifyRAM (v : Registers) (len : Nat) (input : List UInt8) (m : RAM) :=
  OperandReader.advance (v 11) len input 1 (saved v m)

theorem verifyRAM.keep {i : Nat} (stack : Stack domain v pc)
    (away : i < base v ∨ v 2 ≤ i) (cursor : i < v 11+16 ∨ v 11+24 ≤ i) :
    verifyRAM v len bs m i = m i :=
  (store_outside _ _ _ _ _ cursor).trans (saved.keep stack.room (by omega))

theorem VerifyHandler.shared {i : Fin 47} {value : Option (List UInt8)}
    (code : VerifyHandler text bytes addr policy operand source)
    (target : ∀ {domain m}, Link.Rodata domain addr bytes m → Target domain m policy i 140)
    (entry : Entry (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (kind : v 12 = i.val)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (sel::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr)
    (resolve : ∀ {t n}, VerifyCall domain v t pc policy sel (verifyRAM v len (sel::bs) m) →
      Link.AtPC text domain s n source t (verifyRAM v len (sel::bs) m) →
      SourceOp.Reads text domain s t (policy+145) (verifyRAM v len (sel::bs) m) value) :
    TruthResult text domain s v pc (verifyRAM v len (sel::bs) m) work value
      (Tested text domain s v pc policy) := by
  have table := target (m := saved v m) (domain := domain)
    ⟨rom.mapped, fun j hj => (saved.keep stack.room (by omega)).trans (rom.bytes j hj)⟩
  obtain ⟨_, active, first⟩ := entry.run image hit stack kind table
  have held : OperandReader (v 11) p len (saved v m) (sel::bs) :=
    input.keep (fun k h => saved.keep stack.room (by omega))
  obtain ⟨t, call, next⟩ := code.handler.fetch code.reader image first active data.room
    above header wire held
  exact call.finish code.handler entry.toLayout image
    (data.keep (fun k lo _ => verifyRAM.keep stack (by omega) (by omega))) (resolve call next)

theorem VerifyHandler.run {value : Option (List UInt8)}
    (code : VerifyHandler text bytes addr policy operand source)
    (entry : Entry (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (kind : v 12 = 19)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (sel::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr)
    (resolve : ∀ {t n}, VerifyCall domain v t pc policy sel (verifyRAM v len (sel::bs) m) →
      Link.AtPC text domain s n source t (verifyRAM v len (sel::bs) m) →
      SourceOp.Reads text domain s t (policy+145) (verifyRAM v len (sel::bs) m) value) :
    VerifyResult text domain s v pc (verifyRAM v len (sel::bs) m) work value := by
  have out := code.shared (i := 19) code.target entry image hit stack kind data
    header above below wire input apart rom safe resolve
  apply out.map
  rintro a bit ⟨_, t, frame, value, back⟩
  exact code.handler.result entry.toLayout image back frame.toFrame (frame.kind.trans kind) value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
