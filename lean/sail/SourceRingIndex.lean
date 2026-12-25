import SourceSlotCode
import RegScript.Deque

/-! The compiled wrap uses an unsigned comparison and a mask.
  An offset up to and including capacity needs one subtraction. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {width : Nat}
variable {id mode count age first capacity stride lengths arena forward offset : Nat}

theorem rowOffset (small : id < 64) (room : pool+1592 ≤ 2^64) :
    rv.plus pool (rv.minus (rv.left id 5) (rv.left id 3)) = pool+24 * id := by
  simp only [rv, add, sub, slli, Nat.shiftLeft_eq]
  omega

def wrapped (op : Alu) (first forward capacity : Nat) :=
  let i := op.addWord forward (op.signed 32 first)
  let n := op.signed 32 capacity
  op.subWord i (op.mask (op.plus (op.ltU i n) (2^64-1)) n)

theorem wrapped.index (h : first < capacity) (live : forward ≤ capacity)
    (small : capacity ≤ 520000) :
    wrapped rv first forward capacity = Deque.index first forward capacity := by
  have sign : rv.signed 32 first = first := if_pos (by omega)
  have cap : rv.signed 32 capacity = capacity := if_pos (by omega)
  have sum : rv.addWord forward first = first+forward := by
    change sx 32 ((forward+first)%2^32) = _
    rw [Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega), Nat.add_comm]
  rw [wrapped, sign, cap, sum, Deque.index]
  split
  · rename_i fit
    have mask : rv.plus (rv.ltU (first+forward) capacity) (2^64-1) = 0 := by
      rw [show rv.ltU (first+forward) capacity = 1 from if_pos fit]
      rfl
    rw [mask, show rv.mask 0 capacity = 0 from Nat.zero_and _]
    simp only [rv, subw, sx]
    split <;> omega
  rename_i wrap
  have mask : rv.plus (rv.ltU (first+forward) capacity) (2^64-1) = 2^64-1 := by
    rw [show rv.ltU (first+forward) capacity = 0 from if_neg wrap]
    rfl
  have full : rv.mask (2^64-1) capacity = capacity := by
    change (2^64-1) &&& capacity = capacity
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  rw [mask, full]
  simp only [rv, subw, sx]
  split <;> omega

theorem wrapped.small (h : first < capacity) (live : forward < capacity) :
    Deque.index first forward capacity < capacity := by
  unfold Deque.index
  split <;> omega

theorem slotOffset (index stride : Nat) (bound : index * stride < 2^32) :
    rv.right (rv.left (rv.mul index stride) 32) 32 = index * stride := by
  rw [show rv.mul index stride = index * stride from Nat.mod_eq_of_lt (by omega)]
  simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
