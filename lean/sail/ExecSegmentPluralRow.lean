import ExecSegmentPluralMemory

/-! Read the ring metadata, then shorten the logical row in place.
  The original count and the first slot remain in registers. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w t u : Registers} {m a z : RAM} {text : List Nat}
  {start pc fuel p pool lengths arena i n k f j first : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {sel : UInt8} {xs : Bytes} {values : List Bytes}

structure Prepared (domain : Nat → Prop) (v w : Registers) (pc : Nat) (a : RAM)
    (i n pool lengths : Nat) (b : ReleaseDirectory.Bank) (front countBefore k : Nat) :
    Prop extends Live domain v w pc a i n where
  row : w 10 = pool
  tag : w 11 = 127+k
  offset : w 12 = b.offset
  capacity : w 13 = b.capacity
  stride : w 14 = b.stride
  table : w 15 = lengths
  original : w 16 = countBefore
  beginAt : w 5 = front
  added : w 6 = k-1

private theorem rowFields (op : Alu) (w : Registers) (b : ReleaseDirectory.Bank)
    (first lengths : Nat) :
    let t := rowRegs op w b.offset b.capacity first b.stride lengths
    t 10 = w 10 ∧ t 11 = w 11 ∧ t 12 = b.offset ∧ t 13 = op.signed 32 b.capacity ∧
    t 14 = b.stride ∧ t 15 = lengths ∧ t 16 = w 16 ∧ t 5 = op.signed 32 first ∧
    t 6 = op.plus (w 11) (2^64-128) ∧ t 17 = op.subWord (w 16) (w 24) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem rowSaved (op : Alu) (w : Registers) (b : ReleaseDirectory.Bank)
    (first lengths : Nat) :
    Preserved w (rowRegs op w b.offset b.capacity first b.stride lengths) := by
  unfold rowRegs
  iterate 6 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem subCount (ok : k ≤ n) (small : n ≤ 520000) :
    rv.low (rv.subWord n k) = n-k := by
  simp only [rv, subw, sx]
  split <;> omega

theorem PluralCode.readRow (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+81) w m)
    (live : Live domain v w pc m i n)
    (input : PluralInput domain v m pool lengths arena banks valid)
    (row : SourceOp.Row domain m pool arena b first f)
    (ptr : w 10 = pool) (tag : w 11 = 127+k) (amt : w 24 = k) (size : w 16 = f)
    (positive : 0 < k) (enough : k ≤ f) :
    let a := storeLE m 4 (pool+12) (f-k)
    ∃ t, Prepared domain v t pc a i n pool lengths b first f k ∧
      Link.AtPC text domain s (fuel+8) (start+89) t a := by
  intro a
  let t := rowRegs rv w b.offset b.capacity first b.stride lengths
  have := input.view.room
  have := input.before
  have := input.above
  have := row.small
  have := row.cursor
  have := row.countBound
  have keep : Live domain v t pc a i n :=
    live.keep (rowSaved _ _ _ _ _)
      (fun r lo hi => store_outside _ _ _ _ _ (by omega))
  obtain ⟨poolEq, selEq, off, cap, stride, table, orig, headEq, extra, amount⟩ :=
    rowFields rv w b first lengths
  rw [show rv.signed 32 first = first from if_pos (by omega)] at headEq
  rw [show rv.signed 32 b.capacity = b.capacity from if_pos (by omega)] at cap
  rw [tag, show rv.plus (127+k) (2^64-128) = k-1 by simp only [rv, add]; omega] at extra
  rw [size, amt] at amount
  refine ⟨t, ⟨keep, poolEq.trans ptr, selEq.trans tag, off, cap, stride, table,
    orig.trans size, headEq, extra⟩, ?_⟩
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
