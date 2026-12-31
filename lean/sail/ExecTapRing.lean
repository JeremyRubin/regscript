import ExecTapHash

/-! Only the cursor wraps. Sibling reads use fixed 32-byte slots of the arena, and the row is committed once after the last iteration. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}
  {first : Bool} {post : Cpu → Prop} {raw : RAM} {len depth cap count : Nat}
  {siblings : List Bytes}
  {row storage offset : Nat}

def successor (idx cap : Nat) := if idx+1 = cap then 0 else idx+1

theorem shift {idx : Nat} (small : i+1 ≤ cap) :
    Deque.index (successor idx cap) i cap = Deque.index idx (i+1) cap := by
  unfold Deque.index successor
  split <;> split <;> split <;> omega

theorem select {x y z : Nat} (small : z < 2^64) :
    rv.mask (rv.plus (rv.ltU (rv.xor x y) 1) (2^64-1)) z = if x = y then 0 else z := by
  have same : x ^^^ y = 0 ↔ x = y := by
    constructor
    · intro h
      have eq := congrArg (fun k => k ^^^ y) h
      simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using eq
    rintro rfl; exact Nat.xor_self _
  change (add (if (x ^^^ y) < 1 then 1 else 0) (2^64-1) &&& z) = _
  simp only [Nat.lt_one_iff,same]
  split
  · rw [show add 1 (2^64-1) = 0 from rfl,Nat.zero_and]
  rw [show add 0 (2^64-1) = 2^64-1 from rfl,Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt small]

theorem advance (inside : idx < cap) (small : cap ≤ 520000) :
    let next := rv.addWord idx 1
    let different := rv.ltU (rv.xor next (rv.signed 32 cap)) 1
    rv.mask (rv.plus different (2^64-1)) next = successor idx cap := by
  have inc : rv.addWord idx 1 = idx+1 := by
    simp only [rv,addw,sx]
    split <;> omega
  have bound : rv.signed 32 cap = cap := if_pos (by omega)
  dsimp only
  rw [inc,bound,select (by omega)]
  rfl

structure Ring where
  row : Nat
  pool : Nat
  storage : Nat
  offset : Nat
  cap : Nat

variable {d : Ring}

def Ring.ptr (d : Ring) (idx : Nat) := d.storage+d.offset + idx*32

structure Table (domain : Nat → Prop) (sp : Nat) (m : RAM) (machine : Nat) (d : Ring) : Prop where
  small : d.cap ≤ 520000
  rowHigh : sp+168 ≤ d.row
  rowFits : d.row+24 ≤ 2^64
  rowSpan : Mapped domain 24 d.row
  offset : readLE m 4 d.row = d.offset
  capacity : readLE m 4 (d.row+4) = d.cap
  stateHigh : sp+168 ≤ machine
  stateFits : machine+352 ≤ 2^64
  stateSpan : Mapped domain 8 (machine+344)
  pool : readLE m 8 (machine+344) = d.pool
  poolHigh : sp+168 ≤ d.pool
  poolFits : d.pool+1592 ≤ 2^64
  poolSpan : Mapped domain 8 (d.pool+1584)
  storage : readLE m 8 (d.pool+1584) = d.storage
  area : ∀ idx, idx < d.cap → d.ptr idx + 32 ≤ sp-720 ∨ sp+168 ≤ d.ptr idx

theorem Table.keep (h : Table domain sp m machine d) (same : Scratch sp a m) :
    Table domain sp a machine d := by
  have := h.rowHigh
  have := h.stateHigh
  have := h.poolHigh
  refine { h with offset := ?_, capacity := ?_, pool := ?_, storage := ?_ }
  all_goals refine (read_same _ _ (fun j lo hi => same j (by omega))).trans ?_
  exact h.offset
  exact h.capacity
  exact h.pool
  exact h.storage

structure Siblings (domain : Nat → Prop) (sp : Nat) (m : RAM) (machine : Nat) (d : Ring)
    (idx : Nat) (siblings : List Bytes) : Prop extends Table domain sp m machine d where
  inside : idx < d.cap
  enough : siblings.length ≤ d.cap
  levels : ∀ j ys, siblings[j]? = some ys →
    Span domain sp m (d.ptr (Deque.index idx j d.cap)) ys

theorem Siblings.head (h : Siblings domain sp m machine d idx (ys::siblings)) :
    Span domain sp m (d.ptr idx) ys := by
  have src := h.levels 0 ys rfl
  simpa only [Deque.index,Nat.add_zero,if_pos h.inside] using src

theorem Siblings.tail (h : Siblings domain sp m machine d idx (ys::siblings)) (same : Scratch sp a m) :
    Siblings domain sp a machine d (successor idx d.cap) siblings := by
  have := h.inside
  have size := h.enough
  rw [List.length_cons] at size
  refine ⟨h.toTable.keep same,by unfold successor; split <;> omega,by omega,?_⟩
  intro j bs item
  have := (List.getElem?_eq_some_iff.mp item).choose
  rw [shift (idx := idx) (by omega)]
  obtain ⟨size,src,away⟩ := h.levels (j+1) bs item
  have := h.area (Deque.index idx (j+1) d.cap) (Deque.index_lt h.inside (by omega))
  refine ⟨size,src.keep ?_,away⟩
  intro k lo hi
  exact same _ (by omega)

theorem Siblings.address (h : Siblings domain sp m machine d idx (ys::siblings)) :
    let scaled := rv.right (rv.left idx 37) 32
    rv.plus (rv.plus d.storage d.offset) scaled = d.ptr idx ∧
    rv.plus d.storage (rv.plus d.offset scaled) = d.ptr idx ∧
    rv.plus (d.ptr idx) 0 = d.ptr idx := by
  have := h.inside
  have := h.small
  have scaled : rv.right (rv.left idx 37) 32 = idx*32 := by
    change ((idx <<< 37)%2^64) >>> 32 = _
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    omega
  have room := h.head.room
  dsimp only
  rw [scaled]
  unfold Ring.ptr at *
  simp only [rv,add]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
