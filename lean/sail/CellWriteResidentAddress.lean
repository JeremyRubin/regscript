import CellWriteResidentData

/-! The width load is signed and both products and widths pass through
  32-bit shifts. Discharge the range obligations before reasoning
  about either the small or wide value branch. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

structure InWorkspace (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (workspace index n : Nat) : Prop extends Frame domain v w pc m where
  len : w 8 = n
  reg : w 9 = index
  ws : w 18 = workspace

structure AtResident (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (machine workspace width index p n : Nat) : Prop
    extends InWorkspace domain v w pc m workspace index n where
  target : w 10 = machine
  destination : w 11 = residentPtr workspace width index
  data : w 12 = p

private theorem low {x : Nat} (bound : x < 2^32) : lowWord rv x = x := by
  simp only [lowWord, rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem offsetValue (small : index < 15) (bound : width ≤ 520) :
    lowWord rv (rv.mul (rv.signed 32 width) index) = width * index := by
  have := residentBound (width := width) small
  have sign : rv.signed 32 width = width := if_pos (by omega)
  rw [sign, show rv.mul width index = width * index from Nat.mod_eq_of_lt (by omega)]
  exact low (by omega)

private theorem values (op : Alu) (w : Registers) (width : Nat) :
    let t := residentRegs op w width
    Fixed w t ∧ t 11 = op.plus (op.plus (op.plus (w 18)
      (lowWord op (op.mul (op.signed 32 width) (w 9)))) 2047) 2033 ∧
    t 13 = lowWord op (op.signed 32 width) :=
  ⟨(((((((((Fixed.refl w).put 13 _ (by decide)).put 11 _ (by decide)).put
    11 _ (by decide)).put 11 _ (by decide)).put 11 _ (by decide)).put 11 _ (by decide)).put
    11 _ (by decide)).put 13 _ (by decide)).put 13 _ (by decide), rfl, rfl⟩

theorem residentRegs.addressOf (small : index < 15) (bound : width ≤ 520)
    (positive : 0 < width) (room : workspace+(4080+15*width) ≤ 2^64) (reg : w 9 = index) (ws : w 18 = workspace) :
    let t := residentRegs rv w width
    Fixed w t ∧ t 11 = residentPtr workspace width index ∧ t 13 = width := by
  obtain ⟨fixed, dst, size⟩ := values rv w width
  rw [reg, ws, offsetValue small bound] at dst
  rw [show rv.signed 32 width = width from if_pos (by omega), low (by omega)] at size
  refine ⟨fixed, dst.trans ?_, size⟩
  have := residentBound (width := width) small
  simp only [rv, add, residentPtr]
  omega

theorem ResidentCode.loadWorkspace (code : ResidentCode (loadLinked text 0) cell)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (cell+38) w m)
    (h : Cell domain v w pc m machine d index p n)
    (data : Resident domain v m machine workspace width) (small : index < 15) :
    ∃ t, InWorkspace domain v t pc m workspace index n ∧ t 10 = machine ∧ t 12 = p ∧
      t 19 = workspace+2047 ∧ Link.AtPC text domain s (fuel+4) (cell+44) t m := by
  have := data.storage.room
  have := data.pointer.room
  have keep (op : Alu) : Fixed w (headerRegs op w workspace) :=
    (((Fixed.refl w).put 18 _ (by decide)).put 11 _ (by decide)).put 19 _ (by decide)
  refine ⟨_, ⟨h.toFrame.move (keep rv), h.len, h.reg, rfl⟩, h.target, h.data,
    show rv.plus workspace 2047 = workspace+2047 from Nat.mod_eq_of_lt (by omega), ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.workspace, h.target, show rv.plus machine 0 = machine from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load data.pointer.mapped data.pointer.value ?_
  dsimp only
  rw [h.reg, if_pos (show index < headerRegs rv w workspace 11 from small)]
  exact Link.Reaches.tail _ _ _ _

theorem ResidentCode.choose (code : ResidentCode (loadLinked text 0) cell)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (cell+38) w m)
    (h : Cell domain v w pc m machine d index p n)
    (data : Resident domain v m machine workspace width) (small : index < 15) :
    ∃ t, AtResident domain v t pc m machine workspace width index p n ∧
      Link.AtPC text domain s (fuel+14) (if width ≥ n then cell+60 else cell+54) t m := by
  obtain ⟨r, active, target, src, header, step⟩ := code.loadWorkspace image hit h data small
  obtain ⟨fixed, dst, size⟩ :=
    residentRegs.addressOf small data.bound data.positive data.storage.room active.reg active.ws
  refine ⟨_, ⟨⟨active.toFrame.move fixed, active.len, active.reg, active.ws⟩, target, dst, src⟩, ?_⟩
  have := data.storage.room
  apply step.then_segment (k := 10) image (by decide)
  rw [code.payload, header, show rv.plus (workspace+2047) 2009 = workspace+4056 from
    Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load data.sizeField.mapped data.size ?_
  dsimp only
  rw [size, active.len]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
