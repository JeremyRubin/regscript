import ExecSegmentPluralRow

/-! After removing the suffix, start at the first unwrapped
  position. The loop keeps the stride in both unsigned and signed form. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {route : Route} {ret : Nat} {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w t u : Registers} {m a z : RAM} {text : List Nat}
  {start pc fuel p pool lengths arena i n k f j first : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {sel : UInt8} {xs : Bytes} {values : List Bytes}

theorem Prepared.cursor
    (h : Prepared route domain v w pc ret a i n pool lengths b first f k)
    (row : SourceOp.Row domain m pool arena b first f) (enough : k ≤ f) :
    Cursor route domain v (suffixRegs rv w) pc ret a i (n+k) pool lengths b first (f-k) n false := by
  have := row.small
  have := row.cursor
  have := row.countBound
  have := row.limit
  have := Nat.mul_le_mul_right b.stride (show 1 ≤ b.capacity by omega)
  have pos : rv.addWord (w 5) (w 6) = first+(f-k) := by
    rw [h.left, h.frontEq]
    change sx 32 (((f-k)+first)%2^32) = _
    rw [Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega), Nat.add_comm]
  have stride : rv.addWord (w 16) 0 = b.stride := by
    rw [h.stride]
    change sx 32 ((b.stride+0)%2^32) = _
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]
  have left : w 11 = (n+k)-n := by rw [h.amt]; omega
  exact ⟨(h.toNested.pluralPut 5 _ rfl).pluralPut 6 _ rfl, h.row, left, h.parts, h.ptr,
    h.offset, h.capacity, h.stride, h.table, pos, stride, by simp⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
