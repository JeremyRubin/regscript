import ExecBankCursorState

/-! Check the selector in the shared scan prefix, then enter the
  execution frame and select absolute or relative addressing. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel pool bank age pos id count prev selector n table len value : Nat}

private theorem slotFields (op : Alu) (r : Registers) (id : Nat) :
    let u := Batch.slotRegs op r
    let w := put u 15 id
    u 15 = op.plus (r 10) (u 16) ∧
      u 16 = op.shift (op.plus (r 11) (2^64-1)) 1 ∧ w 16 = u 16 :=
  ⟨rfl, rfl, rfl⟩

theorem Code.enter (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m)
    (args : Input domain v pc m selector n table len id prev count) :
    ∃ w, Preserved v w ∧ Stack domain w pc ∧
      Bound domain w (v 10) (v 13) (v 14) (Cursor.position table selector) id m (storeLE m 4 (v 13) id) ∧
      w 10 = v 10 ∧ w 11 = selector ∧ w 12 = rv.signed 32 n ∧ w 13 = v 13 ∧ w 14 = v 14 ∧
      w 15 = id ∧ w 16 = (selector-1)/2 ∧
      Link.AtPC text domain s (fuel+10) (start+12) w (storeLE m 4 (v 13) id) := by
  obtain ⟨_, check⟩ := code.check
  have small := args.small
  have valid := args.valid
  have room := args.space.room
  have out := args.space.outputs
  have nz := args.stack.room
  have low := args.bank
  have sel : v 11 = selector := args.sel.trans (if_pos (by omega))
  have test := check.nonzero v
  rw [if_neg (show v 11 ≠ 0 by omega)] at test
  let t := put (put v 15 (rv.signed 32 len)) 15 (rv.leftWord (rv.signed 32 len) 1)
  have bounded : Link.AtPC text domain s (fuel+4) (start+6) t m := by
    apply (hit.then_tail image (by decide) test).then_segment image (k := 3) (by decide)
    rw [check.bound, show rv.plus (v 10) 1552 = v 10+1552 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j lo hi => args.space.mapped j (by omega) (by omega))
      args.cursorCount ?_
    dsimp only
    rw [if_pos (show t 15 ≥ v 11 by rw [show t 15 = 2*len from twice len small]; omega)]
    exact Link.Reaches.tail _ _ _ _
  let u := Batch.slotRegs rv t
  let w := put u 15 id
  have fields : u 15 = rv.plus (t 10) (u 16) ∧
      u 16 = rv.shift (rv.plus (t 11) (2^64-1)) 1 ∧ w 16 = u 16 := slotFields rv t id
  have index : u 16 = (selector-1)/2 := by
    rw [fields.2.1, show t 11 = v 11 from rfl, args.sel]
    exact slot valid.1 (by omega)
  have addressEq : u 15 = v 10+(selector-1)/2 := by
    rw [fields.1, show t 10 = v 10 from rfl, index]
    exact Nat.mod_eq_of_lt (by omega)
  have held : Preserved v w := by
    unfold w u Batch.slotRegs t
    dsimp only
    iterate 6 refine Preserved.trans ?_ (Preserved.put_reg _ _ _ (by decide))
    exact Preserved.refl _
  have fits : ∀ i, w i < 2^64 := by
    intro i
    by_cases a : i = 15
    · subst i
      exact show id < 2^64 by omega
    by_cases b : i = 16
    · subst i
      rw [fields.2.2, index]; omega
    simp only [w, u, Batch.slotRegs, t, put, a, b, ↓reduceIte]
    exact args.stack.fits i
  have live : Bound domain w (v 10) (v 13) (v 14) (Cursor.position table selector) id m
      (storeLE m 4 (v 13) id) :=
    ⟨args.space, args.bank, read_store _ _ _ _ (by omega),
      fun i away => store_outside _ _ _ _ _ away.2.1⟩
  refine ⟨w, held, ⟨fits, args.stack.link, args.stack.room, args.stack.mapped⟩, live,
    rfl, sel, args.arg, rfl, rfl, rfl, fields.2.2.trans index, ?_⟩
  apply bounded.then_segment image (k := 6) (by decide)
  rw [check.bind]
  dsimp only
  unfold u at addressEq
  rw [addressEq, show t 13 = v 13 from rfl,
    show rv.plus (v 10+(selector-1)/2) 1592 = v 10+(selector-1)/2+1592
      from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 13) 0 = v 13 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun j lo hi => args.space.mapped j (by omega) (by omega))
    args.binding ?_
  rw [if_neg (show t 14 ≠ 0 from show v 14 ≠ 0 by omega)]
  exact Link.Reaches.store (show rv.low id = id from Nat.mod_eq_of_lt (by omega))
    (Link.Reaches.tail _ _ w _)

theorem Code.addressOf (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+12) v a)
    (stack : Stack domain v pc)
    (data : Bound domain v pool bank age (Cursor.position table selector) id m a)
    (ptr : readLE m 8 (pool+1568) = table)
    (poolEq : v 10 = pool) (sel : v 11 = selector) (arg : v 12 = rv.signed 32 n)
    (bankEq : v 13 = bank) (ageEq : v 14 = age) (byte : v 15 = id)
    (index : v 16 = (selector-1)/2) :
    ∃ w, Frame domain v w pc (saved v a) ∧
      Bound domain v pool bank age (Cursor.position table selector) id m (saved v a) ∧
      w 8 = Cursor.position table selector ∧ w 10 = pool ∧ w 12 = rv.signed 32 n ∧ w 13 = bank ∧
      w 14 = age ∧ w 15 = id ∧
      Link.AtPC text domain s (fuel+12)
        (if selector%2 = 1 then start+29 else start+24) w (saved v a) := by
  obtain ⟨frame, push⟩ := code.layout.enter image hit stack
  have bound := data.keep (z := saved v a) fun i away => saved.keep stack.room (by omega)
  have out := data.space.outputs
  have room := data.space.room
  have fits := data.space.fits
  have pointer : readLE (saved v a) 8 (pool+1568) = table :=
    (read_same _ _ (fun i lo hi => bound.same i (by unfold Outside; omega))).trans ptr
  let t := put v 2 (base v)
  let w := positionRegs rv t table
  have dest : w 8 = Cursor.position table selector := by
    change rv.plus table (rv.left (v 16) 2) = _
    rw [index]
    unfold Cursor.position at *
    simp only [rv, slli, Nat.shiftLeft_eq, add]
    omega
  have mode : w 11 = selector%2 := by
    change v 11 &&& 1 = _
    rw [sel, Nat.and_one_is_mod]
  refine ⟨w, ?_, bound, dest, poolEq, arg, bankEq, ageEq, byte, ?_⟩
  · unfold w positionRegs
    dsimp only
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact frame
  apply push.then_segment image (k := 5) (by decide)
  rw [code.position, show put v 2 (base v) 10 = pool from poolEq,
    show rv.plus pool 1568 = pool+1568 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun j lo hi => data.space.mapped j (by omega) (by omega)) pointer ?_
  dsimp only
  by_cases relative : selector%2 = 1
  · rw [if_pos relative, if_pos (show w 11 ≠ 0 by omega)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg relative, if_neg (show ¬w 11 ≠ 0 by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
