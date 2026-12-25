import CellWriteSelect

/-! Check the packed preservation bit test. Only the low fifteen
  bits can be selected by a batch argument destination. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot ptr width shadow : Nat}
  {mask machine : Nat}

def destination (cell index mask : Nat) :=
  if (2 ^ index &&& mask) = 0 then cell+38 else cell+17

private theorem bit (small : index < 15) : rv.leftWord (rv.plus 0 1) index = 2 ^ index :=
  (show ∀ i : Fin 15, rv.leftWord (rv.plus 0 1) i.val = 2 ^ i.val by decide +kernel)
    ⟨index,small⟩

private theorem values (op : Alu) (w : Registers) (x : Nat) :
    let t := tested op w x
    Fixed w t ∧ t 18 = op.leftWord (op.plus 0 1) (w 9) ∧
      t 11 = op.mask (op.leftWord (op.plus 0 1) (w 9)) x :=
  ⟨((((Fixed.refl w).put 11 _ (by decide)).put 14 _ (by decide)).put
    18 _ (by decide)).put 11 _ (by decide), rfl, rfl⟩

theorem Select.test (code : Select (loadLinked text 0) cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (cell+12) w m)
    (h : Cell domain v w pc m machine d index p n)
    (data : Field domain v m 2 (d+1872) mask) (small : index < 15) :
    ∃ t, Cell domain v t pc m machine d index p n ∧ t 18 = 2 ^ index ∧
      Link.AtPC text domain s (fuel+5) (destination cell index mask) t m := by
  obtain ⟨fixed, reg, cond⟩ := values rv w mask
  rw [h.reg, bit small] at reg cond
  refine ⟨tested rv w mask, ⟨h.toFrame.move fixed, h.len, h.reg, h.target, h.data, h.pool⟩, reg, ?_⟩
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.check, h.pool, show rv.plus d 1872 = d+1872 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load data.mapped data.value ?_
  dsimp only
  rw [cond, destination]
  change Link.Reaches _ (if (2 ^ index &&& mask) = 0 then _ else _) _ _
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Select.run (code : Select (loadLinked text 0) cell) (layout : Layout (loadLinked text 0) cell)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel cell v m)
    (args : Request domain v pc m machine d index p n mask) :
    ∃ t, Cell domain v t pc (saved v m) machine d index p n ∧ t 18 = 2 ^ index ∧
      Link.AtPC text domain s (fuel+17) (destination cell index mask) t (saved v m) := by
  have pushed := layout.enter image hit args.toStack
  obtain ⟨w, active, loaded⟩ := code.load image pushed args
  exact code.test image loaded active
    ⟨args.preserve.room, args.preserve.mapped, args.preserve.outside,
      args.preserve.savedWord args.toStack⟩ args.small

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
