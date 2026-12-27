import ExecBankLoadSite

/-! The dirty mask chooses a fixed shadow slot or the resident workspace.
  Both paths publish a pointer and length even when the value is empty. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {m : RAM} {s : Cpu} {v w : Registers}
  {start pc fuel pool id reg workspace width len p : Nat} {front : Bool}

private theorem ResidentCode.spill (code : ResidentCode (loadLinked text 0) start)
    (image : Link.Image text) (front : Bool)
    (slots : Link.AtPC text domain s fuel (start + if front then 371 else 215) w m)
    (frame : Frame domain v w pc m) (ptr : w (ptrReg front) = p) (n : w (sizeReg front) = len) :
    Frame domain v w pc (span v m p len) ∧
    Link.AtPC text domain s (fuel+2) (start + if front then 373 else 217) w (span v m p len) := by
  refine ⟨frame.keep (.refl w) (fun k lo _ => span.keep (by omega)), ?_⟩
  have := frame.stack.top
  have := frame.stack.fits 2
  apply slots.then_segment image (k := 2) (by decide)
  rw [code.publish, frame.sp,
    show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store ptr (Link.Reaches.store n (.tail _ _ _ _))

private theorem ResidentCode.readClean (code : ResidentCode (loadLinked text 0) start)
    (image : Link.Image text) (front : Bool)
    (hit : Link.AtPC text domain s fuel (start + if front then 348 else 188) w m)
    (frame : Frame domain v w pc m) (machine : w 10 = v 10) (room : v 10 < 2^64)
    (dst : w 13 = reg) (small : reg < 15)
    (data : SourceOp.Workspace domain m (v 10) workspace width)
    (size : readLE m 2 (workspace+1036+2 * reg) = len) (fits : len ≤ width) :
    let a := span v m (CellWrite.residentPtr workspace width reg) len
    ∃ f t, Frame domain v t pc a ∧ t 10 = v 10 ∧ t 8 = w 8 ∧ t 9 = w 9 ∧ t 19 = w 19 ∧
      (front = false → t 11 = w 11) ∧ t (if front then 12 else 15) = len ∧
      Link.AtPC text domain s f (start + if front then 373 else 217) t a := by
  intro a
  obtain ⟨t, kept, mach, _, same, ptr, n, slots⟩ :=
    (LoadSite.inlineSite front).clean image hit (code.cell front rv w) machine room
      (by cases front <;> exact dst) small data size fits
  have result : t (ptrReg front) = CellWrite.residentPtr workspace width reg := by
    cases front <;> exact ptr
  have length : t (sizeReg front) = len := by cases front <;> exact n
  obtain ⟨live, exit⟩ := code.spill image front slots (frame.keep kept (fun _ _ _ => rfl)) result length
  exact ⟨_, t, live, mach, kept 8 rfl, kept 9 rfl, kept 19 rfl,
    fun no => same (by rw [no]; rfl), length, exit⟩

private theorem shadowOutputs (op : Alu) (front : Bool) (w : Registers) (shadow len : Nat) :
    let r := inlineShadow op front w shadow
    let t := shadowValue op (ptrReg front) 14 (sizeReg front) r len
    r 13 = op.plus shadow (op.right (op.left (w 13) 32) 31) ∧
    t (ptrReg front) = op.plus (op.plus shadow (op.plus (op.right (op.left (w 13) 32) 23)
      (op.right (op.left (w 13) 32) 29))) 30 ∧ t (sizeReg front) = len ∧
    Preserved w t ∧ t 10 = w 10 ∧ t 8 = w 8 ∧ t 9 = w 9 ∧ t 19 = w 19 ∧
    (front = false → t 11 = w 11) := by
  cases front <;> refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    by intro h; first | rfl | contradiction⟩ <;>
    unfold shadowValue inlineShadow <;>
    (iterate 9 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)) <;>
    exact .put_reg _ _ _ rfl

theorem ResidentCode.read (code : ResidentCode (loadLinked text 0) start)
    (image : Link.Image text) (front : Bool)
    (hit : Link.AtPC text domain s fuel
      (if dirty m pool reg then start + if front then 157 else 135
       else start + if front then 348 else 188) w m)
    (frame : Frame domain v w pc m) (machine : w 10 = v 10)
    (dst : w 13 = reg) (deques : w 8 = pool)
    (data : EditSource domain v m pool workspace width reg len) :
    let a := span v m (selected m pool workspace width reg) len
    ∃ f t, Frame domain v t pc a ∧ t 10 = v 10 ∧ t 8 = w 8 ∧ t 9 = w 9 ∧ t 19 = w 19 ∧
      (front = false → t 11 = w 11) ∧ t (if front then 12 else 15) = len ∧
      Link.AtPC text domain s f (start + if front then 373 else 217) t a := by
  have slot := data.slot
  unfold Slot at slot
  unfold selected
  have := data.machine
  by_cases flag : dirty m pool reg
  · rw [if_pos flag] at slot hit ⊢
    let r := inlineShadow rv front w (pool+2376)
    let t := shadowValue rv (ptrReg front) 14 (sizeReg front) r len
    obtain ⟨idx, ptr, size, kept, mach, poolEq, bank, kind, same⟩ :=
      shadowOutputs rv front w (pool+2376) len
    obtain ⟨offset, payload⟩ := slot.address data.index
    have address : rv.plus (r 13) 0 = pool+2376+2*reg := by
      unfold r; rw [idx,dst]; exact offset
    have value : t (ptrReg front) = CellWrite.payload (pool+2376) reg := by
      unfold t r; rw [ptr,dst]; exact payload
    have := data.room
    have := data.index
    have slots : Link.AtPC text domain s (fuel+11) (start + if front then 371 else 215) t m := by
      apply hit.then_segment image (by decide)
      rw [code.shadow, deques, show rv.plus pool 1864 = pool+1864 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load slot.mapped slot.pointer ?_
      change Link.Reaches _ (.read 2 (rv.plus (r 13) 0) _) _ _
      rw [address]
      exact Link.Reaches.load (fun i lo hi => slot.lengths i (by omega) (by omega)) slot.size
        (.tail _ _ _ _)
    obtain ⟨live, exit⟩ := code.spill image front slots (frame.keep kept (fun _ _ _ => rfl)) value size
    exact ⟨_, t, live, mach.trans machine, poolEq, bank, kind, same, size, exit⟩
  rw [if_neg flag] at slot hit ⊢
  exact code.readClean image front hit frame machine (by omega) dst data.index data.data slot.1 slot.2

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
