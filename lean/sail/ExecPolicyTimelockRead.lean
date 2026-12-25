import ExecPolicyPairMemory

/-! The four timelock effects share one policy block. Resolve the
  selector before the length test, retaining the borrowed amount
  and the kind selected by the caller. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 2048
set_option maxHeartbeats 300000

open Verifier Pair CSource.Charge

structure ReadCode (text bytes : List Nat) (addr policy operand : Nat) : Prop where
  target : ∀ {domain m}, Link.Rodata domain addr bytes m → ∀ i : Fin 47,
    i.val = 17 ∨ i.val = 18 ∨ i.val = 28 ∨ i.val = 29 → Target domain m policy i 105
  amount : Site (loadLinked text 0) policy operand (policy+105) 16

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {text bytes : List Nat} {pc policy operand source p len fuel addr : Nat}
  {work : Work} {sel : UInt8} {bs : Bytes} {x : Option Bytes}

theorem ReadCode.run (code : ReadCode text bytes addr policy operand)
    (reader : SourceOp.OperandCode (loadLinked text 0) operand source)
    (entry : Entry (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel policy v m) (stack : Stack domain v pc)
    (kind : v 12 = 17 ∨ v 12 = 18 ∨ v 12 = 28 ∨ v 12 = 29)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (sel::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr)
    (resolve : ∀ {a t n}, Scratch v a m → Call domain v t pc (policy+105) 16 sel a →
      Link.AtPC text domain s n source t a → First text domain s v t (policy+110) a x) :
    ∃ h, Scratch v h m ∧
      match (generalizing := false) x with
      | none => Answer text domain s v pc h false
      | some xs => ∃ n u i, Active domain v u pc h ∧ VerifyMachine domain v h work ∧
        OperandReader (v 11) p len h bs ∧ Span domain v h 16 i xs ∧ Retained v i xs ∧
        Link.AtPC text domain s n (policy+111) u h := by
  have target := code.target (m := saved v m) (domain := domain)
    ⟨rom.mapped, fun i hi => (saved.keep stack.room (by omega)).trans (rom.bytes i hi)⟩
    ⟨v 12, by omega⟩ kind
  obtain ⟨_, active, first⟩ := entry.run image hit stack rfl target
  have initial : OperandReader (v 11) p len (saved v m) (sel::bs) :=
    input.keep fun _ area => saved.keep stack.room (by omega)
  have writes : Scratch v (saved v m) m := fun _ area _ => saved.keep stack.room (by omega)
  let a := OperandReader.advance (v 11) len (sel::bs) 1 (saved v m)
  have read : Scratch v a m := writes.next
  obtain ⟨t, call, next⟩ := code.amount.fetch reader image first active (by decide)
    data.room above header wire initial
  have value := resolve read call next
  cases x with
  | none => exact ⟨a, read, code.amount.failure entry.toLayout image call value⟩
  | some xs =>
    obtain ⟨i, back, span, clear, kept⟩ := value
    obtain ⟨amount, same, n, u, live, step⟩ := code.amount.success image call (by decide)
      back span clear
    have inside : 16+16 ≤ 576 := by decide
    have changed := read.span stack.top inside same
    have cursor : OperandReader (v 11) p len a bs := initial.skip (k := 1) (by simp)
    exact ⟨_, changed, n, u, i, live, data.keep (fun k lo hi => changed k (by omega) (by omega)),
      slotKeepsReader cursor stack.top above apart inside same, amount, kept, step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
