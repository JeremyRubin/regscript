import ExecBankCursorState

/-! Resolve the validated selector with the same prefix used during scan. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 110000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel pool bank age pos id count prev selector n table len value : Nat}

private theorem slotFields (op : Alu) (r : Registers) (id : Nat) :
    let u := Batch.slotRegs op r
    let w := put (put u 17 id) 10 1
    u 10 = op.plus (r 15) (u 16) ∧
      u 16 = op.shift (op.plus (r 11) (2^64-1)) 1 ∧ w 16 = u 16 :=
  ⟨rfl,rfl,rfl⟩

private theorem Code.afterBound (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+5) t m)
    (frame : Frame v t pc) (pool : t 15 = v 10) (reg : t 11 = v 11)
    (arg : t 12 = v 12) (bankEq : t 13 = v 13) (ageEq : t 14 = v 14)
    (args : Input domain v pc m selector n table len id prev count) :
    ∃ w, Frame v w pc ∧
      Bound domain v (v 10) (v 13) (v 14) (Cursor.position table selector) id m (storeLE m 4 (v 13) id) ∧
      w 10 = 1 ∧ w 15 = v 10 ∧ w 11 = selector ∧ w 12 = rv.signed 32 n ∧ w 13 = v 13 ∧ w 14 = v 14 ∧
      w 17 = id ∧ w 16 = (selector-1)/2 ∧
      Link.AtPC text domain s (fuel+7) (start+12) w (storeLE m 4 (v 13) id) := by
  obtain ⟨_, check⟩ := code.check
  have small := args.small
  have valid := args.valid
  have room := args.space.room
  have out := args.space.outputs
  have low := args.bank
  have sel : v 11 = selector := args.sel.trans (if_pos (by omega))
  let u := Batch.slotRegs rv t
  let w := put (put u 17 id) 10 1
  have fields : u 10 = rv.plus (t 15) (u 16) ∧
      u 16 = rv.shift (rv.plus (t 11) (2^64-1)) 1 ∧ w 16 = u 16 := slotFields rv t id
  have index : u 16 = (selector-1)/2 := by
    rw [fields.2.1, reg, args.sel]
    exact slot valid.1 (by omega)
  have addressEq : u 10 = v 10+(selector-1)/2 := by
    rw [fields.1, pool, index]
    exact Nat.mod_eq_of_lt (by omega)
  have held : Frame v w pc := by
    unfold w u Batch.slotRegs
    dsimp only
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have live : Bound domain v (v 10) (v 13) (v 14) (Cursor.position table selector) id m
      (storeLE m 4 (v 13) id) :=
    ⟨args.space, args.bank, read_store _ _ _ _ (by omega),
      fun i away => store_outside _ _ _ _ _ away.1⟩
  refine ⟨w, held, live, rfl, pool, reg.trans sel, arg.trans args.arg, bankEq, ageEq, rfl, fields.2.2.trans index, ?_⟩
  apply hit.then_segment image (k := 7) (by decide)
  rw [check.bind]
  dsimp only
  unfold u at addressEq
  rw [addressEq, bankEq,
    show rv.plus (v 10+(selector-1)/2) 1592 = v 10+(selector-1)/2+1592
      from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 13) 0 = v 13 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun j lo hi => args.space.mapped j (by omega) (by omega))
    args.binding ?_
  rw [if_neg (show t 14 ≠ 0 by omega)]
  exact Link.Reaches.store (show rv.low id = id from Nat.mod_eq_of_lt (by omega))
    (Link.Reaches.tail _ _ w _)

theorem Code.enter (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m)
    (args : Input domain v pc m selector n table len id prev count) :
    ∃ w, Frame v w pc ∧
      Bound domain v (v 10) (v 13) (v 14) (Cursor.position table selector) id m (storeLE m 4 (v 13) id) ∧
      w 10 = 1 ∧ w 15 = v 10 ∧ w 11 = selector ∧ w 12 = rv.signed 32 n ∧ w 13 = v 13 ∧ w 14 = v 14 ∧
      w 17 = id ∧ w 16 = (selector-1)/2 ∧
      Link.AtPC text domain s (fuel+12) (start+12) w (storeLE m 4 (v 13) id) := by
  obtain ⟨_, check⟩ := code.check
  have small := args.small
  have valid := args.valid
  have room := args.space.room
  have out := args.space.outputs
  have low := args.bank
  have sel : v 11 = selector := args.sel.trans (if_pos (by omega))
  have test := check.nonzero v
  rw [if_neg (show v 11 ≠ 0 by omega)] at test
  let t := Batch.boundRegs rv v len
  have bounded : Link.AtPC text domain s (fuel+5) (start+5) t m := by
    apply (hit.then_tail image (by decide) test).then_segment image (k := 4) (by decide)
    rw [check.bound, show rv.plus (v 10) 1552 = v 10+1552 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j lo hi => args.space.mapped j (by omega) (by omega))
      args.cursorCount ?_
    dsimp only
    rw [if_neg (show ¬ t 10 < v 11 by rw [show t 10 = 2*len from twice len small]; omega)]
    exact Link.Reaches.tail _ _ _ _
  have F : Frame v t pc := by
    unfold t Batch.boundRegs
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact ⟨Preserved.refl _, args.link, args.fits⟩
  exact code.afterBound image bounded F (Nat.mod_eq_of_lt (by omega)) rfl rfl rfl rfl args

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
