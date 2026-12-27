import CellWriteShadowMemory

/-! Compute the linked shadow payload pointer from the two shifts
  by nine and three. The zero-length path jumps over this block. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot ptr width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

theorem ShadowCode.choose (code : ShadowCode (loadLinked text 0) cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (cell+13) w m)
    (h : Cell domain v w pc m machine d index p n) (bit : w 8 = 2 ^ index)
    (ptr : Field domain v m 8 (d+1864) shadow) :
    ∃ t, ShadowReady domain v t pc m d index n shadow ∧ t 10 = machine ∧ t 12 = p ∧
      Link.AtPC text domain s (fuel+2) (if n = 0 then cell+31 else cell+15) t m := by
  have := ptr.room
  refine ⟨put w 9 shadow, ⟨h.toFrame.move ((Fixed.refl _).put 9 _ (by decide)),
    h.len, h.reg, h.pool, bit, rfl⟩, h.target, h.data, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.load, h.pool, show rv.plus d 1864 = d+1864 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load ptr.mapped ptr.value ?_
  dsimp only
  rw [h.len]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem addressValue (op : Alu) (w : Registers) :
    Fixed w (shadowAddr op w) ∧
      shadowAddr op w 14 = op.plus (op.plus (w 9)
        (op.plus (op.left (w 11) 9) (op.left (w 11) 3))) 30 :=
  ⟨(((((Fixed.refl w).put 14 _ (by decide)).put 15 _ (by decide)).put 14 _ (by decide)).put
    14 _ (by decide)).put 14 _ (by decide), rfl⟩

theorem shadowAddr.eq (small : index < 15) (room : shadow+7830 ≤ 2^64)
    (reg : w 11 = index) (ptr : w 9 = shadow) :
    shadowAddr rv w 14 = payload shadow index := by
  rw [(addressValue rv w).2, reg, ptr]
  simp only [rv, add, slli, Nat.shiftLeft_eq, payload]
  omega

structure AtPayload (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (machine index p n shadow : Nat) : Prop extends Frame domain v w pc m where
  len : w 13 = n
  reg : w 11 = index
  target : w 10 = machine
  destination : w 14 = payload shadow index
  data : w 12 = p
  bit : w 8 = 2 ^ index
  ptr : w 9 = shadow

theorem ShadowReady.addressOf (ready : ShadowReady domain v w pc m d index n shadow)
    (code : ShadowCode (loadLinked text 0) cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (cell+15) w m) (target : w 10 = machine)
    (data : w 12 = p) (small : index < 15) (room : shadow+7830 ≤ 2^64) :
    ∃ t, AtPayload domain v t pc m machine index p n shadow ∧
      Link.AtPC text domain s (fuel+5) (cell+20) t m :=
  ⟨shadowAddr rv w, ⟨ready.toFrame.move (addressValue rv w).1, ready.len, ready.reg, target,
    shadowAddr.eq small room ready.reg ready.ptr, data, ready.bit, ready.ptr⟩,
    hit.then_tail image (by decide) (code.addressOf rv w)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
