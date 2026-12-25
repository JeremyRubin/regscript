import ExecSegmentPluralRow

/-! The first position is first + (original count − k). The two word
  operations can underflow transiently when fewer than 127 entries remain. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w t u : Registers} {m a z : RAM} {text : List Nat}
  {start pc fuel p pool lengths arena i n k f j first : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {sel : UInt8} {xs : Bytes} {values : List Bytes}

private theorem suffixStart (count first k : Nat) (front : first < 520000)
    (bound : count ≤ 520000) (enough : k ≤ count) :
    rv.addWord (rv.subWord (rv.plus count first) (127+k)) 127 = first+(count-k) := by
  have sum : rv.plus count first = count+first := Nat.mod_eq_of_lt (by omega)
  rw [sum]
  simp only [rv, addw, subw, sx]
  split <;> split <;> omega

private theorem suffixSize (n k : Nat) (pos : 0 < k) (small : n+k ≤ 64) :
    let x := rv.left (k-1) 32
    rv.plus (rv.plus n (rv.right x 32)) 1 = n+k ∧
    rv.left n 4 = 16*n ∧ rv.right x 28 = 16*(k-1) := by
  simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, add]
  refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem suffixFields (op : Alu) (w : Registers) :
    let t := suffixRegs op w
    let x := op.left (w 6) 32
    let out := op.left (w 25) 4
    t 10 = w 10 ∧ t 11 = op.addWord (op.subWord (op.plus (w 16) (w 5)) (w 11)) 127 ∧
    t 12 = w 12 ∧ t 13 = w 13 ∧ t 14 = w 14 ∧ t 15 = w 15 ∧
    t 16 = op.plus (w 21) out ∧ t 17 = op.plus (op.plus (w 22) out) (op.right x 28) ∧
    t 25 = op.plus (op.plus (w 25) (op.right x 32)) 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem suffixLive (live : Live domain v w pc a i n) (op : Alu) :
    Live domain v (suffixRegs op w) pc a i (suffixRegs op w 25) := by
  refine ⟨?_, live.machine, live.dest, live.count, live.parts, live.reader, live.first, live.next,
    live.index, rfl, live.cutoff, live.limit, live.scratch⟩
  unfold suffixRegs
  iterate 12 refine Frame.put ?_ _ _ (by decide)
  exact live.toFrame

theorem Prepared.cursor (prep : Prepared domain v w pc a i n pool lengths b first f k)
    (input : PluralInput domain v m pool lengths arena banks valid)
    (row : SourceOp.Row domain m pool arena b first f) (positive : 0 < k)
    (enough : k ≤ f) (limit : n+k ≤ 64) :
    Cursor domain v (suffixRegs rv w) pc a i (n+k) pool lengths b first (f-k) n := by
  have := input.space
  obtain ⟨size, out, extra⟩ := suffixSize n k positive limit
  obtain ⟨ptr, pos, off, cap, stride, table, cur, stop, total⟩ := suffixFields rv w
  rw [prep.original, prep.beginAt, prep.tag,
    suffixStart _ _ _ (Nat.lt_of_lt_of_le row.cursor row.small) row.countBound enough] at pos
  rw [prep.first, prep.total, out] at cur
  rw [prep.next, prep.total, prep.added, out, extra] at stop
  rw [prep.total, prep.added, size] at total
  have live := suffixLive prep.toLive rv
  rw [total] at live
  refine ⟨live, ptr.trans prep.row, pos, off.trans prep.offset, cap.trans prep.capacity,
    stride.trans prep.stride, table.trans prep.table, cur.trans ?_, stop.trans ?_⟩
  · simp only [rv, add]; omega
  simp only [rv, add]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
