import CellWriteShadowAddress

/-! Reach the imported memmove address with the actual span,
  destination and length. The machine pointer is saved in s4
  for the pool reload on return. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot ptr width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

structure AtMove (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (cell machine index p n shadow : Nat) : Prop extends Frame domain v w pc m where
  len : w 19 = n
  reg : w 18 = index
  bit : w 8 = 2 ^ index
  ptr : w 9 = shadow
  target : w 20 = machine
  destination : w 10 = payload shadow index
  source : w 11 = p
  size : w 12 = n
  abi : Link.MoveCall domain w (cell+28)

private theorem values (op : Alu) (w : Registers) (ret : Nat) :
    let t := put (shadowArgs op w) 1 ret
    Fixed w t ∧ t 20 = op.plus (w 10) 0 ∧ t 10 = op.plus (w 14) 0 ∧ t 11 = op.plus (w 12) 0 ∧
      t 12 = op.plus (w 13) 0 :=
  ⟨(((((((Fixed.refl w).put 20 _ (by decide)).put 10 _ (by decide)).put 18 _ (by decide)).put
    11 _ (by decide)).put 12 _ (by decide)).put 19 _ (by decide)).put 1 _ (by decide), rfl, rfl, rfl, rfl⟩

theorem AtPayload.copy (h : AtPayload domain v w pc m machine index p n shadow)
    (code : ShadowCode (loadLinked text 0) cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (cell+20) w m) (live : n ≠ 0) (bound : n ≤ 520) (small : index < 15)
    (target : Region domain v (payload shadow index) n)
    (source : Region domain v p n) (room : machine < 2^64) :
    ∃ t, AtMove domain v t pc m cell machine index p n shadow ∧
      Link.AtPC text domain s (fuel+8) 49154 t m := by
  have := target.room
  have := source.room
  obtain ⟨fixed, saved, dst, src, size⟩ := values rv w (address (cell+28))
  rw [h.target, show rv.plus machine 0 = machine from Nat.mod_eq_of_lt room] at saved
  rw [h.destination, show rv.plus (payload shadow index) 0 = payload shadow index from
    Nat.mod_eq_of_lt (by omega)] at dst
  rw [h.data, show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)] at src
  rw [h.len, show rv.plus n 0 = n from Nat.mod_eq_of_lt (by omega)] at size
  refine ⟨_, ⟨h.toFrame.move fixed, size,
    (show rv.plus (w 11) 0 = index by rw [h.reg]; exact Nat.mod_eq_of_lt (by omega)), h.bit, h.ptr, saved, dst, src, size, ?_⟩, ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · rw [dst, size]; exact target.room
    · rw [dst, size]; exact target.mapped
    · rw [src, size]; exact source.room
    rw [src, size]; exact source.mapped
  apply hit.then_tail image (by decide)
  rw [code.setup, Replay.direct_call code.target]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
