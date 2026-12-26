import ExecBankPopEntry

/-! Resolve the logical end, apply the single-wrap ring index and
  scale by the declared stride. The physical payload stays in place. -/
namespace RegScript.RV64.SailProof.BankOp.Pop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel op lengths arena first count row capacity f : Nat}
  {b : ReleaseDirectory.Bank}

def logical (op count : Nat) := if op = 4 then 0 else count-1

private theorem chosen (mode : op = 3 ∨ op = 4) (small : count ≤ 520000) :
    forward rv (rv.plus op (2^64-4)) (count-1) = logical op count := by
  rcases mode with rfl | rfl
  · have mask : rv.plus (rv.ltU (rv.plus 3 (2^64-4)) 1) (2^64-1) = 2^64-1 := by decide +kernel
    rw [forward, mask, logical, if_neg (by decide)]
    change (2^64-1) &&& (count-1) = count-1
    rw [Nat.and_comm]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
  have mask : rv.plus (rv.ltU (rv.plus 4 (2^64-4)) 1) (2^64-1) = 0 := by decide +kernel
  rw [forward, mask, logical, if_pos rfl]
  change 0 &&& (count-1) = 0
  exact Nat.zero_and _

private theorem chosenFields (alu : Alu) (w : Registers) :
    selected alu w 17 = forward alu (w 17) (w 12) ∧
    selected alu w 7 = alu.plus (w 6) (w 7) := ⟨rfl,rfl⟩

theorem Code.choose (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+112) w m)
    (current : Current domain v w pc m op row first b.capacity count)
    (data : SourceOp.Row domain m row arena b first count) (mode : op = 3 ∨ op = 4)
    (flag : w 17 = rv.plus op (2^64-4)) (table : w 5 = lengths) (base : w 6 = arena)
    (offset : w 7 = b.offset) (stride : w 14 = b.stride) :
    ∃ t, Current domain v t pc m op row first b.capacity count ∧
      t 5 = lengths ∧ t 7 = arena+b.offset ∧ t 14 = b.stride ∧ t 17 = logical op count ∧
      Link.AtPC text domain s (fuel+4) (start+116) t m := by
  have live (alu : Alu) : Current domain v (selected alu w) pc m op row first b.capacity count := by
    unfold selected
    iterate 4 refine Current.temp ?_ _ _ (by decide)
    exact current
  obtain ⟨idx, addr⟩ := chosenFields rv w
  rw [flag, current.left, chosen mode data.countBound] at idx
  rw [base, offset] at addr
  exact ⟨_, live rv, table, addr.trans (Nat.mod_eq_of_lt data.base), stride, idx,
    hit.then_tail image (by decide) (code.select rv w)⟩

theorem ring_eq (head : first < capacity) (valid : f ≤ capacity) (small : capacity ≤ 520000) :
    ring rv (rv.addWord first f) capacity = Deque.index first f capacity := by
  have rev : rv.addWord f first = rv.addWord first f := by
    simp only [rv, addw, Nat.add_comm f first]
  have step := SourceOp.wrapped.index head valid small
  rw [SourceOp.wrapped, show rv.signed 32 first = first from if_pos (by omega),
    show rv.signed 32 capacity = capacity from if_pos (by omega), rev] at step
  exact step

private theorem locationFields (alu : Alu) (w : Registers) :
    let t := located alu w
    t 6 = ring alu (alu.addWord (w 16) (w 17)) (w 15) ∧
    t 17 = alu.plus (w 7) (alu.right (alu.left (alu.mul (t 6) (w 14)) 32) 32) :=
  ⟨rfl,rfl⟩

theorem Code.slot (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+116) w m)
    (current : Current domain v w pc m op row first b.capacity count)
    (data : SourceOp.Row domain m row arena b first count)
    (table : w 5 = lengths) (base : w 7 = arena+b.offset) (stride : w 14 = b.stride)
    (index : w 17 = f) (inside : f < count) :
    let j := Deque.index first f b.capacity
    ∃ t, Current domain v t pc m op row first b.capacity count ∧ t 5 = lengths ∧ t 6 = j ∧
      t 14 = b.stride ∧ t 17 = SourceOp.slotPtr arena b j ∧
      Link.AtPC text domain s (fuel+10) (if lengths = 0 then start+260 else start+126) t m := by
  have live (alu : Alu) : Current domain v (located alu w) pc m op row first b.capacity count := by
    unfold located
    iterate 9 refine Current.temp ?_ _ _ (by decide)
    exact current
  have valid := Nat.lt_of_lt_of_le inside data.live
  obtain ⟨small, limit⟩ := data.slot (SourceOp.wrapped.small data.cursor valid)
  obtain ⟨idx, addr⟩ := locationFields rv w
  rw [current.head, index, current.cap, ring_eq data.cursor (Nat.le_of_lt valid) data.small] at idx
  rw [idx, base, stride, SourceOp.slotOffset _ _ small] at addr
  refine ⟨_, live rv, table, idx, stride, addr.trans (Nat.mod_eq_of_lt limit), ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.locate, table]
  dsimp only
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Pop
