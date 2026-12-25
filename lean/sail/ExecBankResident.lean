import ExecBankCellCode

/-! The dirty mask chooses a fixed shadow slot or the resident workspace.
  Both paths publish a pointer and length even when the value is empty. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {m : RAM} {s : Cpu} {v w : Registers}
  {start pc fuel pool id reg workspace width len p : Nat} {front : Bool}

private theorem lengthAddress (small : reg < 15) (space : workspace + (4080+15*width) ≤ 2^64) :
    rv.plus (rv.plus workspace (rv.right (rv.left reg 32) 31)) 2016 = workspace+2016+2 * reg := by
  simp only [rv, add, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem outputs (op : Alu) (front : Bool) (w : Registers) (workspace width len : Nat) :
    let t := cellBase op front w workspace
    let z := cellData op front t width
    let u := cellIndex op front z
    let a := put u (sizeReg front) len
    t 13 = w 13 ∧ t (limitReg front) = op.plus 0 15 ∧ t 11 = op.plus workspace 2047 ∧
    u 13 = op.plus workspace (op.right (op.left (w 13) 32) 31) ∧
    a (widthReg front) = op.signed 32 width ∧
    a 11 = op.plus (op.plus (op.plus workspace
      (CellWrite.lowWord op (op.mul (op.signed 32 width) (w 13)))) 2047) 2033 ∧
    a (sizeReg front) = len ∧ Preserved w a ∧ a 10 = w 10 ∧ a 19 = w 19 ∧
    a 9 = w 9 ∧ a 8 = w 8 := by
  cases front <;>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩ <;>
    unfold cellIndex cellData cellBase <;>
    (iterate 13 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)) <;>
    exact .put_reg _ _ _ rfl

private theorem cellFields (front : Bool) (dst : w 13 = reg) (small : reg < 15)
    (data : SourceOp.Workspace domain m (v 10) workspace width) :
    let t := cellBase rv front w workspace
    let z := cellData rv front t width
    let u := cellIndex rv front z
    let a := put u (sizeReg front) len
    t 13 < t (limitReg front) ∧ rv.plus (t 11) 2009 = workspace+4056 ∧
    rv.plus (u 13) 2016 = workspace+2016+2 * reg ∧ a (widthReg front) = width ∧
    a 11 = CellWrite.residentPtr workspace width reg ∧ a (sizeReg front) = len ∧
    Preserved w a ∧ a 10 = w 10 ∧ a 19 = w 19 ∧ a 9 = w 9 ∧ a 8 = w 8 := by
  subst reg
  let r := put (put w 9 (w 13)) 18 workspace
  have address := (CellWrite.residentRegs.addressOf (w := r) small data.bound
    data.positive data.space rfl rfl).2.1
  have := data.space
  have := data.bound
  have header : rv.plus (rv.plus workspace 2047) 2009 = workspace+4056 := by
    simp only [rv, add]
    omega
  have size : rv.signed 32 width = width := if_pos (by omega)
  obtain ⟨regEq, limit, addr, index, count, ptr, keep⟩ := outputs rv front w workspace width len
  refine ⟨?_, ?_, ?_, count.trans size, ptr.trans ?_, keep⟩
  · rw [regEq, limit]
    exact small
  · rw [addr]
    exact header
  · rw [index]
    exact lengthAddress small data.space
  exact address

private theorem ResidentCode.spill (code : ResidentCode (loadLinked text 0) start)
    (image : Link.Image text) (front : Bool)
    (slots : Link.AtPC text domain s fuel (start + if front then 399 else 297) w m)
    (frame : Frame domain v w pc m) (ptr : w 11 = p) (n : w (sizeReg front) = len) :
    Frame domain v w pc (span v m p len) ∧
    Link.AtPC text domain s (fuel+2) (start + if front then 401 else 299) w (span v m p len) := by
  refine ⟨frame.keep (.refl w) (fun k lo _ => span.keep (by omega)), ?_⟩
  have := frame.stack.top
  have := frame.stack.fits 2
  apply slots.then_segment image (k := 2) (by decide)
  rw [code.publish, frame.sp,
    show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store ptr (Link.Reaches.store n (.tail _ _ _ _))

private theorem ResidentCode.readClean (code : ResidentCode (loadLinked text 0) start)
    (image : Link.Image text) (front : Bool)
    (hit : Link.AtPC text domain s fuel (start + if front then 261 else 168) w m)
    (frame : Frame domain v w pc m) (machine : w 10 = v 10) (room : v 10 < 2^64)
    (dst : w 13 = reg) (small : reg < 15)
    (data : SourceOp.Workspace domain m (v 10) workspace width)
    (size : readLE m 2 (workspace+2016+2 * reg) = len) (fits : len ≤ width) :
    let a := span v m (CellWrite.residentPtr workspace width reg) len
    ∃ f t, Frame domain v t pc a ∧ t 10 = v 10 ∧ t 8 = w 8 ∧ t 9 = w 9 ∧ t 19 = w 19 ∧
      t (if front then 12 else 15) = len ∧
      Link.AtPC text domain s f (start + if front then 401 else 299) t a := by
  intro a
  let r := cellBase rv front w workspace
  let z := cellData rv front r width
  let u := cellIndex rv front z
  let t := put u (sizeReg front) len
  obtain ⟨ok, header, offset, count, ptr, n, kept, mach, op, bank, pool⟩ :=
    cellFields (len := len) front dst small data
  change rv.plus (r 11) 2009 = _ at header
  change rv.plus (u 13) 2016 = _ at offset
  have := data.space
  have baseRead : Link.AtPC text domain s (fuel+4) (start + if front then 267 else 174) r m := by
    apply hit.then_segment image (by decide)
    rw [code.cell, machine, show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt room]
    refine Link.Reaches.load data.machineField data.pointer ?_
    dsimp only
    rw [if_pos ok]
    exact Link.Reaches.tail _ _ _ _
  have valueRead : Link.AtPC text domain s (fuel+4+8) (start + if front then 385 else 282) z m := by
    apply baseRead.then_segment image (by decide)
    rw [code.value, header]
    exact Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega))
      data.size (.tail _ _ _ _)
  have slots : Link.AtPC text domain s (fuel+4+8+5) (start + if front then 399 else 297) t m := by
    apply valueRead.then_segment image (by decide)
    rw [code.length]
    dsimp only
    change Link.Reaches _ (.read 2 (rv.plus (u 13) 2016) _) _ _
    rw [offset]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) size ?_
    change Link.Reaches _ (if t (widthReg front) ≥ t (sizeReg front) then _ else _) _ _
    change t (widthReg front) = width at count
    change t (sizeReg front) = len at n
    rw [count, n, if_pos fits]
    exact Link.Reaches.tail _ _ _ _
  obtain ⟨live, exit⟩ := code.spill image front slots (frame.keep kept (fun _ _ _ => rfl)) ptr n
  exact ⟨_, t, live, mach.trans machine, pool, bank, op, n, exit⟩

private theorem shadowOutputs (op : Alu) (front : Bool) (w : Registers) (shadow len : Nat) :
    let r := shadowIndex op 11 13 (workReg front) w shadow
    let t := shadowValue op 11 (workReg front) (sizeReg front) r len
    r 13 = op.plus shadow (op.right (op.left (w 13) 32) 31) ∧
    t 11 = op.plus (op.plus shadow (op.plus (op.right (op.left (w 13) 32) 23)
      (op.right (op.left (w 13) 32) 29))) 30 ∧ t (sizeReg front) = len ∧
    Preserved w t ∧ t 10 = w 10 ∧ t 8 = w 8 ∧ t 9 = w 9 ∧ t 19 = w 19 := by
  cases front <;> refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩ <;>
    unfold shadowValue shadowIndex <;>
    (iterate 9 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)) <;>
    exact .put_reg _ _ _ rfl

theorem ResidentCode.read (code : ResidentCode (loadLinked text 0) start)
    (image : Link.Image text) (front : Bool)
    (hit : Link.AtPC text domain s fuel
      (if dirty m pool reg then start + if front then 137 else 115
       else start + if front then 261 else 168) w m)
    (frame : Frame domain v w pc m) (machine : w 10 = v 10)
    (dst : w 13 = reg) (deques : w 8 = pool)
    (data : EditSource domain v m pool workspace width reg len) :
    let a := span v m (selected m pool workspace width reg) len
    ∃ f t, Frame domain v t pc a ∧ t 10 = v 10 ∧ t 8 = w 8 ∧ t 9 = w 9 ∧ t 19 = w 19 ∧
      t (if front then 12 else 15) = len ∧
      Link.AtPC text domain s f (start + if front then 401 else 299) t a := by
  have slot := data.slot
  unfold Slot at slot
  unfold selected
  have := data.machine
  by_cases flag : dirty m pool reg
  · rw [if_pos flag] at slot hit ⊢
    let r := shadowIndex rv 11 13 (workReg front) w (pool+2376)
    let t := shadowValue rv 11 (workReg front) (sizeReg front) r len
    obtain ⟨idx, ptr, size, kept, mach, poolEq, bank, kind⟩ :=
      shadowOutputs rv front w (pool+2376) len
    obtain ⟨offset, payload⟩ := slot.address data.index
    have address : rv.plus (r 13) 0 = pool+2376+2*reg := by
      unfold r; rw [idx,dst]; exact offset
    have value : t 11 = CellWrite.payload (pool+2376) reg := by
      unfold t r; rw [ptr,dst]; exact payload
    have := data.room
    have := data.index
    have slots : Link.AtPC text domain s (fuel+11) (start + if front then 399 else 297) t m := by
      apply hit.then_segment image (by decide)
      rw [code.shadow, deques, show rv.plus pool 1864 = pool+1864 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load slot.mapped slot.pointer ?_
      change Link.Reaches _ (.read 2 (rv.plus (r 13) 0) _) _ _
      rw [address]
      exact Link.Reaches.load (fun i lo hi => slot.lengths i (by omega) (by omega)) slot.size
        (.tail _ _ _ _)
    obtain ⟨live, exit⟩ := code.spill image front slots (frame.keep kept (fun _ _ _ => rfl)) value size
    exact ⟨_, t, live, mach.trans machine, poolEq, bank, kind, size, exit⟩
  rw [if_neg flag] at slot hit ⊢
  exact code.readClean image front hit frame machine (by omega) dst data.index data.data slot.1 slot.2

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
