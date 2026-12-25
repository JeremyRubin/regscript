import ExecSegmentPluralMemory

/-! The loop carries an unwrapped bank position. Each iteration performs
  at most one subtraction before following the physical slot. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w t u : Registers} {m a z : RAM} {text : List Nat}
  {start pc fuel p pool lengths arena i n k f j first : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {sel : UInt8} {xs : Bytes} {values : List Bytes}

private theorem indexEq (row : SourceOp.Row domain m pool arena b first n) (live : f < n) :
    ringIndex rv (first+f) b.capacity = Deque.index first f b.capacity := by
  have := row.small
  have := row.cursor
  have := row.live
  have add : rv.addWord f first = first+f := by
    change sx 32 ((f+first)%2^32) = _
    rw [Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega), Nat.add_comm]
  have h := SourceOp.wrapped.index row.cursor (Nat.le_trans (Nat.le_of_lt live) row.live) row.small
  rw [SourceOp.wrapped, show rv.signed 32 first = first from if_pos (by omega),
    show rv.signed 32 b.capacity = b.capacity from if_pos (by omega), add] at h
  exact h

private theorem ringFields (op : Alu) (w : Registers) (arena : Nat) :
    let t := ringRegs op w arena
    t 6 = ringIndex op (w 11) (w 13) ∧
    t 5 = op.plus (op.plus arena (w 12)) (op.right (op.left (op.mul (t 6) (w 14)) 32) 32) :=
  ⟨rfl, rfl⟩

private theorem Cursor.ring (c : Cursor domain v w pc a i n pool lengths b first f j)
    (op : Alu) (arena : Nat) :
    Cursor domain v (ringRegs op w arena) pc a i n pool lengths b first f j := by
  unfold ringRegs
  iterate 10 refine Cursor.temp ?_ _ _ (by decide)
  exact c

theorem PluralCode.locate (code : PluralCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+111) w a)
    (c : Cursor domain v w pc a i n pool lengths b first f j)
    (input : PluralInput domain v m pool lengths arena banks valid)
    (writes : PluralWrites v pool 0 64 a m)
    (row : SourceOp.Row domain m pool arena b first bank.values.length)
    (live : f < bank.values.length) :
    let idx := Deque.index first f b.capacity
    ∃ t, Cursor domain v t pc a i n pool lengths b first f j ∧
      t 6 = idx ∧ t 5 = SourceOp.slotPtr arena b idx ∧
      Link.AtPC text domain s (fuel+11)
        (if lengths = 0 then start+122 else start+102) t a := by
  have pos := SourceOp.wrapped.small row.cursor (Nat.lt_of_lt_of_le live row.live)
  obtain ⟨small, bound⟩ := row.slot pos
  obtain ⟨idx, ptr⟩ := ringFields rv w arena
  rw [c.pos, c.capacity, indexEq row live] at idx
  rw [idx, c.offset, c.stride, SourceOp.slotOffset _ _ small,
    show rv.plus arena b.offset = arena+b.offset from Nat.mod_eq_of_lt row.base] at ptr
  refine ⟨_, c.ring rv arena, idx, ptr.trans (Nat.mod_eq_of_lt bound), ?_⟩
  have := input.view.room
  apply hit.then_segment image (by decide)
  rw [code.slot, c.row, show rv.plus pool 1584 = pool+1584 from Nat.mod_eq_of_lt (by omega)]
  have ptrEq : readLE a 8 (pool+1584) = arena :=
    (input.readAgain writes (by omega)).trans input.view.base
  refine Link.Reaches.load (fun r lo hi => input.view.mapped r (by omega) (by omega)) ptrEq ?_
  dsimp only
  rw [c.table]
  by_cases zero : lengths = 0
  · rw [if_pos zero, if_neg (show ¬ lengths ≠ 0 from fun h => h zero)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg zero, if_pos zero]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
