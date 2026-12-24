import PolicyConstSpan

/-! For an ordinary scanned literal, policy either rejects before
  reading the value or reaches rs_write_value with the charged
  receipt and exact payload span. -/
namespace RegScript.RV64.SailProof.PolicyOp.Const

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {text bytes : List Nat} {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {pc policy compact take operand writer fuel addr p len : Nat}
  {bs xs rest : List UInt8} {work : Work}

def checked (v : Registers) (m : RAM) (p len : Nat) (bs : List UInt8) :=
  parsed v p len bs (saved v m)

theorem checked.keep {k : Nat} (stack : Stack domain v pc)
    (scratch : k < base v ∨ v 2 ≤ k) (pos : k < v 11+16 ∨ v 11+24 ≤ k) :
    checked v m p len bs k = m k :=
  (parsed.keep stack scratch pos).trans (saved.keep stack.room (by omega))

def charged (v : Registers) (m : RAM) (p len : Nat) (bs xs rest : List UInt8) (work : Work) :=
  span v (receipt v (checked v m p len bs) (bodyCost work (VM.units xs.length))) p len xs rest

theorem Linked.run (linked : Linked text bytes addr policy compact take)
    (entry : Entry (loadLinked text 0) policy)
    (handler : Move.Code (loadLinked text 0) policy operand writer)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (kind : v 12 = 0)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m bs)
    (nonnull : p ≠ 0) (room : p+len < 2^64)
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (meter : p+len ≤ v 10 ∨ v 10+360 ≤ p)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr)
    (read : VM.readCompact bs = some (xs.length,xs++rest)) :
    if 520 < xs.length ∨ work.remaining.toNat < VM.units xs.length then
      Answer text domain s v pc (checked v m p len bs) false
    else
      let z := charged v m p len bs xs rest work
      ∃ f t, Move.Write domain v t pc policy z (payload p len xs rest) xs ∧
        Link.AtPC text domain s f writer t z := by
  have image := linked.length.toImage
  have table := linked.target (m := saved v m) (domain := domain)
    ⟨rom.mapped, fun j hj => (saved.keep stack.room (by omega)).trans (rom.bytes j hj)⟩
  obtain ⟨_, live, start⟩ := entry.run image hit stack kind table
  have held : OperandReader (v 11) p len (saved v m) bs :=
    input.keep (fun k h => saved.keep stack.room (by omega))
  have result := linked.read entry.toLayout start live kind above header wire held apart
  rw [read] at result
  dsimp only at result
  by_cases large : 520 < xs.length
  · rw [if_pos large] at result
    rw [if_pos (.inl large)]
    exact result
  rw [if_neg large] at result
  obtain ⟨_, _, active, size, suffix, ready⟩ := result
  have current : VerifyMachine domain v (checked v m p len bs) work :=
    data.keep fun k lo hi => checked.keep stack (by omega) (by omega)
  have pay := linked.code.charge handler entry.toLayout image ready active size
    (Nat.le_of_not_lt large) current
  by_cases short : work.remaining.toNat < VM.units xs.length
  · rw [if_pos short] at pay
    rw [if_pos (.inr short)]
    exact pay
  rw [if_neg short] at pay
  rw [if_neg (by omega)]
  obtain ⟨_, after, amount, out⟩ := pay
  exact linked.transfer handler out after amount above header
    (suffix.keep (fun k live => receipt_outside _ _ _ _ (by omega))) wire nonnull room apart

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Const
