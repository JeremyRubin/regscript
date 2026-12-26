import CellWriteShadowData

/-! The post-copy and zero-length paths meet at the same length
  store. Update only the selected halfword and retain the dirty
  mask for the following load. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot ptr width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

structure ShadowReady (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (d index n shadow : Nat) : Prop extends Frame domain v w pc m where
  len : w 13 = n
  reg : w 11 = index
  pool : w 14 = d
  bit : w 8 = 2 ^ index
  ptr : w 9 = shadow

def setLength (m : RAM) (shadow index n : Nat) := storeLE m 2 (shadow + 2 * index) n

theorem Shadow.lengthAddress (data : Region domain v shadow 7830) (small : index < 15) :
    rv.plus shadow (rv.left index 1) = shadow + 2 * index := by
  have := data.room
  simp only [rv, add, slli, Nat.shiftLeft_eq]
  omega

theorem Shadow.lengthSlot (data : Region domain v shadow 7830) (small : index < 15) :
    Region domain v (shadow + 2 * index) 2 := by
  have := data.room
  have := data.outside
  exact ⟨by omega, fun k lo hi => data.mapped k (by omega) (by omega), by omega⟩

theorem Frame.storeHalf (h : Frame domain v w pc m)
    (slot : Region domain v dst 2) (x : Nat) :
    Frame domain v w pc (storeLE m 2 dst x) := by
  have := slot.outside
  exact h.keep fun k lo hi => store_outside _ _ _ _ _ (by omega)

theorem ShadowCode.setLength (code : ShadowCode (loadLinked text 0) cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (cell+31) w m)
    (ready : ShadowReady domain v w pc m d index n shadow)
    (small : index < 15) (bound : n ≤ 520) (storage : Region domain v shadow 7830) :
    let a := CellWrite.setLength m shadow index n
    ∃ t, Frame domain v t pc a ∧ t 14 = d ∧ t 8 = 2 ^ index ∧
      Link.AtPC text domain s (fuel+3) (cell+34) t a := by
  have atSlot := Shadow.lengthSlot storage small
  have := atSlot.room
  have keep (op : Alu) :
      Fixed w (lengthRegs op w (w 9)) ∧ lengthRegs op w (w 9) 11 = op.plus (w 9) (op.left (w 11) 1) :=
    ⟨((Fixed.refl w).put 11 _ (by decide)).put 11 _ (by decide), rfl⟩
  refine ⟨_, (ready.toFrame.move (keep rv).1).storeHalf atSlot n, ready.pool, ready.bit, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.length]
  dsimp only
  rw [(keep rv).2, ready.reg, ready.ptr, ready.len, Shadow.lengthAddress storage small,
    show rv.plus (shadow + 2 * index) 0 = shadow + 2 * index from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store (show rv.half n = n from Nat.mod_eq_of_lt (by omega)) ?_
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
