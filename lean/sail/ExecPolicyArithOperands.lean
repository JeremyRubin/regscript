import ExecPolicyArithSource
import ExecPolicyNumber

/-! Validate the first number before attempting the second read.
  Once both succeed, the two numbers live in registers. The reader
  has advanced by two and the fee fields are unchanged. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Pair CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel site byte source addr p len : Nat}
  {sel kind l r : UInt8} {bs : Bytes} {work : Work} {x y : Option Bytes}

def Operands (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy p len : Nat) (m : RAM) (work : Work) (bs : Bytes) (x y : Option UInt64) :=
  ∃ a, Scratch v a m ∧
    match x, y with
    | some left, some right => ∃ fuel u,
        Frame domain v u pc a ∧ VerifyMachine domain v a work ∧
        OperandReader (v 11) p len a bs ∧ u 8 = v 10 ∧ u 9 = v 13 ∧ u 18 = v 12 ∧
        u 20 = left.toNat ∧ u 19 = right.toNat ∧ Link.AtPC text domain s fuel (policy+1023) u a
    | _, _ => Answer text domain s v pc a false

private theorem InputCode.right {left : UInt64}
    (code : InputCode text bytes addr policy byte source)
    (convert : Number.Code (loadLinked text 0) policy true)
    (layout : Layout (loadLinked text 0) policy)
    (hit : Link.AtPC text domain s fuel (policy+654) w a) (active : Active domain v w pc a)
    (first : w 20 = left.toNat) (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len a (r::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (writes : Scratch v a m)
    (resolve : ByteOp.Resolve text domain s v pc (policy+654+5) 16 source m r y) :
    Operands text domain s v pc policy p len m work bs (some left)
      (y.bind (ReleaseWords.numeric r)) := by
  obtain ⟨z, scratch, loaded⟩ := code.second.fetch layout code.leaf hit active data.room
    above header wire apart input writes resolve
  refine ⟨z, scratch, ?_⟩
  cases y with
  | none => exact loaded
  | some ys =>
    obtain ⟨_, u, _, live, kept, cursor, tag, span, step⟩ := loaded
    have number := convert.run layout code.leaf.toImage step live tag span
    simp only [Option.bind_some]
    cases value : ReleaseWords.numeric r ys <;> rw [value] at number
    · exact number
    obtain ⟨_, t, frame, machine, dest, kind, held, second, next⟩ := number
    exact ⟨_, t, frame, data.keep (fun i lo hi => scratch i (by omega) (by omega)),
      cursor, machine, dest, kind, Eq.trans held (kept.trans first), second, next⟩

theorem InputCode.run (code : InputCode text bytes addr policy byte source)
    (convert : ∀ side, Number.Code (loadLinked text 0) policy side)
    (entry : Entry (loadLinked text 0) policy)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (lo : 4 ≤ v 12) (hi : v 12 ≤ 7)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (l::r::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr)
    (first : ByteOp.Resolve text domain s v pc (policy+40+5) 16 source m l x)
    (second : ByteOp.Resolve text domain s v pc (policy+654+5) 16 source m r y) :
    Operands text domain s v pc policy p len m work bs
      (x.bind (ReleaseWords.numeric l)) (y.bind (ReleaseWords.numeric r)) := by
  obtain ⟨_, _, live, writes, cursor, start⟩ :=
    code.enter entry hit stack lo hi above apart input rom safe
  obtain ⟨z, scratch, loaded⟩ := code.first.fetch entry.toLayout code.leaf start live data.room
    above header wire apart cursor writes first
  have reject (fail : Answer text domain s v pc z false) :
      Operands text domain s v pc policy p len m work bs none (y.bind (ReleaseWords.numeric r)) := by
    cases y.bind (ReleaseWords.numeric r) <;> exact ⟨z, scratch, fail⟩
  cases x with
  | none => exact reject loaded
  | some xs =>
    obtain ⟨_, _, _, active, _, tail, tag, span, step⟩ := loaded
    have number := (convert false).run entry.toLayout code.leaf.toImage step active tag span
    simp only [Option.bind_some]
    cases value : ReleaseWords.numeric l xs <;> rw [value] at number
    · exact reject number
    obtain ⟨_, t, frame, machine, dest, kind, reader, left, next⟩ := number
    exact code.right (convert true) entry.toLayout next ⟨frame, machine, dest, kind, reader⟩
      left data header above below wire tail apart scratch second

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
