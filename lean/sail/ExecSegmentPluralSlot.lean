import ExecSegmentPluralMemory

/-! The loop carries an unwrapped bank position. Each iteration performs
  at most one subtraction before following the physical slot. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {route : Route} {ret : Nat} {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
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

private theorem ringFields (op : Alu) (w : Registers) (j arena : Nat) :
    let t := ringRegs op w j arena
    t 29 = ringIndex op (w 5) (w 15) ∧
    t 28 = op.plus (op.plus arena (w 14)) (op.right (op.left (op.mul (t 29) (w 16)) 32) 32) :=
  ⟨rfl, rfl⟩

theorem increment.same {r : Nat} (away : r < route.form.base v+route.form.delta ∨ route.form.base v+route.form.delta+8 ≤ r) :
    increment route v a j r = a r :=
  store_outside _ _ _ _ _ (by omega)

theorem increment.outside {r : Nat} (room : 96 ≤ v 2) (away : r < bottom v ∨ v 2 ≤ r) :
    increment route v a j r = a r := by
  have := route.form.bounds
  apply increment.same
  unfold Form.base bottom at *
  omega

theorem increment.stable (room : 96 ≤ v 2) (writes : PluralWrites v pool 0 64 a m) :
    PluralWrites v pool 0 64 (increment route v a j) m :=
  fun r out row away => (increment.outside room away).trans (writes r out row away)

private theorem Cursor.ring
    (c : Cursor route domain v w pc ret a i n pool lengths b first f j false)
    (op : Alu) (arena : Nat) (bound : j < 64) :
    Cursor route domain v (ringRegs op w j arena) pc ret (increment route v a j) i n pool lengths b
      first f j true := by
  have regs : Preserved w (ringRegs op w j arena) := by
    unfold ringRegs
    iterate 11 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  exact ⟨c.toNested.update (fun k q _ _ => regs k q) (regs 2 rfl)
      (fun _ _ _ away => increment.same away) (read_store _ _ _ _ (by change j+1 < 2^64; omega)),
    c.row, c.left, c.parts, c.ptr, c.offset, c.capacity, c.stride, c.table, c.pos,
    c.wordStride, fun _ => rfl⟩

theorem PluralCode.locate (code : PluralCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+38) w a)
    (c : Cursor route domain v w pc ret a i n pool lengths b first f j false)
    (input : PluralInput domain v m pool lengths arena banks valid)
    (writes : PluralWrites v pool 0 64 a m)
    (row : SourceOp.Row domain m pool arena b first bank.values.length)
    (live : f < bank.values.length) (bound : j < 64) :
    let idx := Deque.index first f b.capacity
    ∃ t, Cursor route domain v t pc ret (increment route v a j) i n pool lengths b first f j true ∧
      t 29 = idx ∧ t 28 = SourceOp.slotPtr arena b idx ∧
      Link.AtPC text domain s (fuel+14)
        (if lengths = 0 then start+52 else start+27) t (increment route v a j) := by
  have pos := SourceOp.wrapped.small row.cursor (Nat.lt_of_lt_of_le live row.live)
  obtain ⟨small, room⟩ := row.slot pos
  obtain ⟨idx, ptr⟩ := ringFields rv w j arena
  rw [c.pos, c.capacity, indexEq row live] at idx
  rw [idx, c.offset, c.stride, SourceOp.slotOffset _ _ small,
    show rv.plus arena b.offset = arena+b.offset from Nat.mod_eq_of_lt row.base] at ptr
  refine ⟨_, c.ring rv arena bound, idx, ptr.trans (Nat.mod_eq_of_lt room), ?_⟩
  have := input.view.room
  apply hit.then_segment image (by decide)
  have := c.stack.room
  have := c.stack.top route.form
  have := route.form.bounds
  have := c.stack.fits 2
  rw [code.slot, c.row, c.ptr,
    show rv.plus (route.form.base v+route.form.delta) 0 = route.form.base v+route.form.delta from Nat.mod_eq_of_lt (by omega), show rv.plus pool 1584 = pool+1584 from Nat.mod_eq_of_lt (by omega)]
  have total : readLE a 8 (route.form.base v+route.form.delta) = j := c.total
  refine Link.Reaches.load (fun r lo hi => c.stack.mapped r (by omega) (by omega)) total ?_
  have ptrEq : readLE a 8 (pool+1584) = arena :=
    (input.readAgain writes (by omega)).trans input.view.base
  refine Link.Reaches.load (fun r lo hi => input.view.mapped r (by omega) (by omega)) ptrEq ?_
  dsimp only
  refine Link.Reaches.store (show rv.plus j 1 = j+1 from Nat.mod_eq_of_lt (by omega)) ?_
  rw [c.table]
  by_cases zero : lengths = 0
  · rw [if_pos zero, if_neg (show ¬ lengths ≠ 0 from fun h => h zero)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg zero, if_pos zero]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
