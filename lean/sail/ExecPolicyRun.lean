import ExecPolicyReserved

/-! Select the reserved effect by its linked table word, run
  rs_take and recover the caller with the advanced cursor. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc policy fuel : Nat}

open Verifier

variable {take p len offset : Nat} {b : UInt8} {bs : List UInt8} {i : Fin 47}
  {bytes : List Nat}

theorem Target.ofData (rom : Link.Rodata domain 0x1b078 bytes m)
    (within : 968 + 4 * i.val + 4 ≤ bytes.length)
    (word : readLE (Link.dataBytes bytes) 4 (968 + 4 * i.val) = address (policy+offset))
    (small : address (policy+offset) < 2^31) :
    Target domain m policy i offset := by
  have load := rom.load (offset := 968 + 4 * i.val) (n := 4) within
  rw [← Nat.add_assoc] at load
  exact ⟨load.1, load.2.trans word, small⟩


def ReservedRAM (v : Registers) (m : RAM) (p len left : Nat) :=
  taken v (saved v m) p len left

theorem ReservedRAM.keep {k left : Nat} (stack : Stack domain v pc)
    (away : k < base v ∨ v 2 ≤ k)
    (cursor : k < v 11+16 ∨ v 11+24 ≤ k) :
    ReservedRAM v m p len left k = m k := by
  have := stack.top
  exact (Take.outside _ _ _ _ _ _ _ _ cursor (.inr (by omega))).trans
    (saved.keep stack.room (by omega))

theorem ReservedRAM.pos {left : Nat} (enough : 1 ≤ left) (fits : len < 2^64)
    (room : left ≤ len) :
    readLE (ReservedRAM v m p len left) 8 (v 11+16) = len-left+1 := by
  rw [ReservedRAM, taken, Take.after, if_pos enough]
  exact read_store _ _ _ _ (by change len-left+1 < 2^64; omega)

structure ReserveCode (text bytes : List Nat) (addr policy take : Nat) : Prop where
  entry : Entry (loadLinked text 0) policy
  handler : Reserved (loadLinked text 0) policy take
  leaf : Link.Leaf text take rsTakeBytes
  target : ∀ {domain m}, Link.Rodata domain addr bytes m → ∀ i : Fin 47,
    i.val = 30 ∨ i.val = 31 → Target domain m policy i 189

theorem ReserveCode.run {addr : Nat} (code : ReserveCode text bytes addr policy take)
    (hit : Link.AtPC text domain s fuel policy v m) (stack : Stack domain v pc)
    (kind : v 12 = 30 ∨ v 12 = 31)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11)
    (input : OperandReader (v 11) p len m (b::bs))
    (wire : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain addr bytes m)
    (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr) :
    ∃ t, Preserved v t ∧ t 10 = 1 ∧
      Link.AtPC text domain s (fuel+55) pc t (ReservedRAM v m p len (b::bs).length) := by
  have table := code.target (m := saved v m) (domain := domain)
    ⟨rom.mapped, fun j hj => (saved.keep stack.room (by omega)).trans (rom.bytes j hj)⟩
    ⟨v 12, by omega⟩ kind
  obtain ⟨_, active, first⟩ := code.entry.run code.leaf.toImage hit stack rfl table
  have held : OperandReader (v 11) p len (saved v m) (b::bs) :=
    input.keep (fun k h => saved.keep stack.room (by omega))
  obtain ⟨_, frame, ok, back⟩ := code.handler.takeByte code.leaf first active header above held
  exact code.handler.finish code.entry.toLayout code.leaf.toImage back frame ok

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
