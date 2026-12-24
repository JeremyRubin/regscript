import CellWriteShadowLength

/-! The signed LH load may set upper bits. The halfword store keeps
  exactly the original dirty mask OR the selected register bit. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot ptr width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

def mark (m : RAM) (d dirty index : Nat) :=
  storeLE m 2 (d+1874) (dirty ||| (2 ^ index))

theorem bitFits (small : index < 15) : 2 ^ index < 2^16 :=
  Nat.pow_lt_pow_right (by decide) (by omega)

theorem mark.value (fits : dirty < 2^16) (small : index < 15) :
    readLE (mark m d dirty index) 2 (d+1874) = dirty ||| (2 ^ index) :=
  read_store _ _ _ _ (Nat.or_lt_two_pow fits (bitFits small))

theorem marked.low (fits : dirty < 2^16) (small : index < 15) (reg : w 18 = 2 ^ index) :
    rv.half (marked rv w dirty 10) = dirty ||| (2 ^ index) := by
  have value (op : Alu) : marked op w dirty 10 = op.join (op.signed 16 dirty) (w 18) := rfl
  rw [value, reg]
  change (sx 16 dirty ||| (2 ^ index)) % 2^16 = _
  have low : sx 16 dirty % 2^16 = dirty := by unfold sx; split <;> omega
  rw [Nat.or_mod_two_pow, low, Nat.mod_eq_of_lt (bitFits small)]

theorem ShadowCode.markDirty (code : ShadowCode (loadLinked text 0) cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (cell+34) w m) (frame : Frame domain v w pc m)
    (pool : w 13 = d) (bit : w 18 = 2 ^ index) (small : index < 15)
    (flags : Field domain v m 2 (d+1874) dirty) :
    let a := mark m d dirty index
    ∃ t, Frame domain v t pc a ∧ Link.AtPC text domain s (fuel+4) (cell+69) t a := by
  have := flags.room
  have fits : dirty < 2^16 := by rw [← flags.value]; exact read_fits _ _ _
  have keep : Fixed w (marked rv w dirty) :=
    ((Fixed.refl w).put 10 _ (by decide)).put 10 _ (by decide)
  refine ⟨_, (frame.move keep).storeHalf ⟨flags.room, flags.mapped, flags.outside⟩ _, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.dirty, pool, show rv.plus d 1874 = d+1874 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load flags.mapped flags.value ?_
  refine Link.Reaches.store (marked.low fits small bit) ?_
  exact Link.Reaches.tail _ _ _ _

theorem ShadowReady.finish (ready : ShadowReady domain v w pc m d index n shadow)
    (code : ShadowCode (loadLinked text 0) cell) (layout : Layout (loadLinked text 0) cell)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (cell+31) w m)
    (small : index < 15) (bound : n ≤ 520) (storage : Region domain v shadow 7830)
    (flags : Field domain v m 2 (d+1874) dirty)
    (apart : shadow+7830 ≤ d+1874 ∨ d+1876 ≤ shadow) :
    let a := mark (setLength m shadow index n) d dirty index
    ∃ t, Preserved v t ∧ t 10 = 1 ∧ Link.AtPC text domain s (fuel+17) pc t a := by
  obtain ⟨t, frame, pool, bit, stored⟩ := code.setLength image hit ready small bound storage
  obtain ⟨_, saved, done⟩ := code.markDirty image stored frame pool bit small
    (flags.keep (fun k lo hi => store_outside _ _ _ _ _ (by omega)))
  exact saved.success layout image done

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
