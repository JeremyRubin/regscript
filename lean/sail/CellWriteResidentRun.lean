import CellWriteResidentLength

/-! Run the ordinary register path when the value fits in the cell.
  Only a nonempty span needs a mapped source or a memmove return. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

private theorem values (op : Alu) (w : Registers) (ret : Nat) :
    let t := put (moveArgs op w 8 18) 1 ret
    Fixed w t ∧ t 10 = op.plus (w 14) 0 ∧ t 11 = op.plus (w 12) 0 ∧ t 12 = op.plus (w 13) 0 :=
  ⟨((((((Fixed.refl w).put 10 _ (by decide)).put 8 _ (by decide)).put 11 _ (by decide)).put
    12 _ (by decide)).put 18 _ (by decide)).put 1 _ (by decide), rfl, rfl, rfl⟩

theorem AtResident.copy (h : AtResident domain v w pc m machine workspace width index p n)
    (code : ResidentCode (loadLinked text 0) cell) (layout : Layout (loadLinked text 0) cell)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (cell+60) w m)
    (storage : Region domain v workspace (3080+15*width)) (small : index < 15) (bound : n ≤ 520)
    (fits : n ≤ width) (live : n ≠ 0) (source : Region domain v p n) :
    Link.ThroughMoves text domain (Wrote text domain v pc (residentRAM m workspace width index p n)) s := by
  have target := residentSlot storage small fits
  have := target.room
  have := source.room
  obtain ⟨fixed, dst, src, size⟩ := values rv w (address (cell+67))
  rw [h.destination, show rv.plus (residentPtr workspace width index) 0 =
    residentPtr workspace width index from Nat.mod_eq_of_lt (by omega)] at dst
  rw [h.data, show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)] at src
  rw [h.len, show rv.plus n 0 = n from Nat.mod_eq_of_lt (by omega)] at size
  let r := put (moveArgs rv w 8 18) 1 (address (cell+67))
  change r 10 = residentPtr workspace width index at dst
  change r 11 = p at src
  change r 12 = n at size
  have call : Link.AtPC text domain s (fuel+7) 49154 r m := by
    apply hit.then_tail image (by decide)
    rw [code.setup, Replay.direct_call code.target]
  have abi : Link.MoveCall domain r (cell+67) := by
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · rw [dst, size]; exact target.room
    · rw [dst, size]; exact target.mapped
    · rw [src, size]; exact source.room
    rw [src, size]; exact source.mapped
  have reg : r 8 = index := by
    change rv.plus (w 11) 0 = index
    rw [h.reg]; exact Nat.mod_eq_of_lt (by omega)
  have len : r 18 = n := size
  refine .call call abi ?_
  intro back t ready mem same
  rw [dst, src, size] at mem
  have frame := ((h.toFrame.move fixed).move (.ofRestores same)).keep
    (target.keepMove (m := m) (src := p))
  have keep : Fixed t (resumeArgs rv t 8 18) :=
    ((Fixed.refl t).put 11 _ (by decide)).put 13 _ (by decide)
  have active : InWorkspace domain v (resumeArgs rv t 8 18) pc
      (Link.moveBytes m (residentPtr workspace width index) p n) workspace index n := by
    refine ⟨frame.move keep, ?_, ?_, (same 9 (by decide) rfl).trans h.ws⟩
    · change rv.plus (t 18) 0 = n
      rw [same 18 (by decide) rfl, len]; exact Nat.mod_eq_of_lt (by omega)
    · change rv.plus (t 8) 0 = index
      rw [same 8 (by decide) rfl, reg]; exact Nat.mod_eq_of_lt (by omega)
  exact .done (active.complete code layout image
    (image.segment (fuel := 2) (by decide) ready mem (by rw [code.resume]; exact Link.Reaches.tail _ _ _ _))
    storage small bound)

theorem ResidentCode.run (code : ResidentCode (loadLinked text 0) cell)
    (layout : Layout (loadLinked text 0) cell) (select : Select (loadLinked text 0) cell)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel cell v m)
    (args : Request domain v pc m machine d index p n mask)
    (data : Resident domain v m machine workspace width)
    (source : n ≠ 0 → Region domain v p n) (ordinary : 2 ^ index &&& mask = 0) (fits : n ≤ width) :
    Link.ThroughMoves text domain
      (Wrote text domain v pc (residentRAM (saved v m) workspace width index p n)) s := by
  obtain ⟨_, active, _, step⟩ := select.run layout image hit args
  rw [destination, if_pos ordinary] at step
  obtain ⟨w, ready, test⟩ :=
    code.choose image step active (data.savedFields args.toStack) args.small
  rw [if_pos fits] at test
  have branch : Link.AtPC text domain s (fuel+13+10+1) (if n = 0 then cell+69 else cell+60)
      w (saved v m) := by
    apply test.then_tail image (by decide)
    rw [code.empty, ready.len]
    split <;> rfl
  by_cases zero : n = 0
  · rw [if_pos zero] at branch
    have empty : Link.moveBytes (saved v m) (residentPtr workspace width index) p n = saved v m :=
      funext fun k => if_neg (by omega)
    rw [residentRAM, empty]
    exact .done (ready.complete code layout image branch data.storage args.small args.bound)
  rw [if_neg zero] at branch
  exact ready.copy code layout image branch data.storage args.small args.bound fits zero (source zero)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
