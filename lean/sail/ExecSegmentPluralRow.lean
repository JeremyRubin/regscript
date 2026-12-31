import ExecSegmentPluralMemory

/-! Read the ring metadata, then shorten the logical row in place.
  The original count and the first slot remain in registers. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {route : Route} {ret : Nat} {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w t u : Registers} {m a z : RAM} {text : List Nat}
  {start pc fuel p pool lengths arena i n k f j first : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {sel : UInt8} {xs : Bytes} {values : List Bytes}

structure Prepared (route : Route) (domain : Nat → Prop) (v w : Registers) (pc ret : Nat) (a : RAM)
    (i n pool lengths : Nat) (b : ReleaseDirectory.Bank) (front countBefore k : Nat) :
    Prop extends Nested route domain v w pc ret a i n where
  row : w 10 = pool
  amt : w 11 = k
  parts : w 12 = v 12
  ptr : w 13 = route.form.base v+route.form.delta
  offset : w 14 = b.offset
  capacity : w 15 = b.capacity
  stride : w 16 = b.stride
  table : w 17 = lengths
  left : w 5 = countBefore-k
  frontEq : w 6 = front

private theorem rowFields (op : Alu) (w : Registers) (b : ReleaseDirectory.Bank)
    (first lengths : Nat) :
    let t := rowRegs op w b.offset b.capacity first b.stride lengths
    t 10 = w 10 ∧ t 11 = w 11 ∧ t 12 = w 12 ∧ t 13 = w 13 ∧ t 14 = b.offset ∧
    t 15 = op.signed 32 b.capacity ∧ t 16 = b.stride ∧ t 17 = lengths ∧
    t 5 = op.subWord (w 14) (w 11) ∧ t 6 = op.signed 32 first :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem rowSaved (op : Alu) (w : Registers) (b : ReleaseDirectory.Bank)
    (first lengths : Nat) :
    Preserved w (rowRegs op w b.offset b.capacity first b.stride lengths) := by
  unfold rowRegs
  iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem countWord (ok : k ≤ n) (small : n ≤ 520000) :
    rv.subWord n k = n-k := by
  simp only [rv, subw, sx]
  split <;> omega

private theorem subCount (ok : k ≤ n) (small : n ≤ 520000) :
    rv.low (rv.subWord n k) = n-k := by
  simp only [rv, subw, sx]
  split <;> omega

theorem PluralCode.readRow (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+17) w m)
    (live : Nested route domain v w pc ret m i n)
    (input : PluralInput domain v m pool lengths arena banks valid)
    (row : SourceOp.Row domain m pool arena b first f)
    (ptr : w 10 = pool) (amt : w 11 = k) (parts : w 12 = v 12)
    (cursor : w 13 = route.form.base v+route.form.delta) (size : w 14 = f) (enough : k ≤ f) :
    let a := storeLE m 4 (pool+12) (f-k)
    ∃ t, Prepared route domain v t pc ret a i n pool lengths b first f k ∧
      Link.AtPC text domain s (fuel+7) (start+24) t a := by
  intro a
  let t := rowRegs rv w b.offset b.capacity first b.stride lengths
  have := input.view.room
  have := input.before
  have := input.above
  have := row.small
  have := row.cursor
  have := row.countBound
  have keep : Nested route domain v t pc ret a i n :=
    live.keep (rowSaved rv w b first lengths)
      (fun r lo hi => store_outside _ _ _ _ _ (by omega))
  obtain ⟨poolEq, amtEq, bufEq, cursorEq, offset, cap, stride, table, amount, headEq⟩ :=
    rowFields rv w b first lengths
  rw [show rv.signed 32 first = first from if_pos (by omega)] at headEq
  rw [show rv.signed 32 b.capacity = b.capacity from if_pos (by omega)] at cap
  rw [size, amt] at amount
  refine ⟨t, ⟨keep, poolEq.trans ptr, amtEq.trans amt, bufEq.trans parts, cursorEq.trans cursor,
    offset, cap, stride, table, amount.trans (countWord enough row.countBound), headEq⟩, ?_⟩
  have addAt (d : Nat) (bound : d ≤ 1560) : rv.plus pool d = pool+d :=
    Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.shorten, ptr, addAt 0 (by decide), addAt 4 (by decide), addAt 8 (by decide),
    addAt 20 (by decide), addAt 1560 (by decide), addAt 12 (by decide)]
  refine Link.Reaches.load (fun r lo hi => row.mapped r lo (by omega)) row.offset ?_
  refine Link.Reaches.load (fun r lo hi => row.mapped r (by omega) (by omega)) row.capacity ?_
  refine Link.Reaches.load (fun r lo hi => row.mapped r (by omega) (by omega)) row.start ?_
  refine Link.Reaches.load (fun r lo hi => row.mapped r (by omega) (by omega)) row.stride ?_
  refine Link.Reaches.load (fun r lo hi => input.view.mapped r (by omega) (by omega))
    input.view.table ?_
  exact Link.Reaches.store ((congrArg rv.low amount).trans (subCount enough row.countBound))
    (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
