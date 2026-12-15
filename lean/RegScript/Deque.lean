import RegScript.CSourceFrontend
import Std

namespace RegScript.Deque

/-! Addressing and overwrite semantics of the declared-bank leaf. The C caller
admits positive-capacity banks of total byte stride at most 520,000. -/

open Lean Elab Term

private def expectedIndex := "static uint32_t deque_index(const DequeBank *bank, uint32_t forward) {\n    uint32_t index = bank->first + forward;\n    return index < bank->capacity ? index : index - bank->capacity;\n}"

/-- Name the arithmetic of the C slot lookup. Refuse a different implementation
so the proof continues to require an audit whenever the return path changes. -/
elab "cDequeIndex!" : term => do
  let body ← RegScript.CSource.clangDefinition "deque_index" (← getFileName) "memory.c"
  unless body == expectedIndex do throwError "unsupported deque_index: {body}"
  elabTerm (← `(fun (first forward capacity : UInt32) =>
    let index := first + forward
    if index < capacity then index else index - capacity)) none

def index (first forward capacity : Nat) :=
  if first + forward < capacity then first + forward else first + forward - capacity

theorem physical_index (first forward capacity : UInt32) (hf : first.toNat < capacity.toNat)
    (ho : forward.toNat ≤ capacity.toNat) (hc : capacity.toNat ≤ 520000) :
    (cDequeIndex! first forward capacity).toNat = index first.toNat forward.toNat capacity.toNat := by
  have exactAdd : (first + forward).toNat = first.toNat + forward.toNat :=
    by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  dsimp
  by_cases below : first + forward < capacity
  · have := UInt32.lt_iff_toNat_lt.mp below
    simp [below, exactAdd, index, show first.toNat + forward.toNat < capacity.toNat by omega]
  · have ge := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp below)
    rw [if_neg below, UInt32.toNat_sub_of_le _ _ (UInt32.not_lt.mp below), exactAdd, index,
      if_neg (show ¬ first.toNat + forward.toNat < capacity.toNat by omega)]

theorem index_lt {first off cap : Nat} (hf : first < cap) (ho : off ≤ cap) :
    index first off cap < cap := by unfold index; split <;> omega

theorem index_ne {first i j cap : Nat} (hi : i < j) (hj : j < cap) :
    index first i cap ≠ index first j cap := by
  unfold index; split <;> split <;> omega

/-- Moving the oldest slot forward preserves the address of every retained
element. The equality also covers a capacity-one bank and a full overwrite. -/
theorem shift {first i cap : Nat} (hf : first < cap) (hi : i < cap) :
    index (index first 1 cap) i cap = index first (i+1) cap := by
  unfold index; split <;> split <;> split <;> omega

def write (slots : Nat → α) (atSlot : Nat) (value : α) (slot : Nat) :=
  if slot = atSlot then value else slots slot

theorem push_retains {first count cap : Nat} (space : count < cap)
    (slots : Nat → α) (value : α) {i : Nat} (live : i < count) :
    write slots (index first count cap) value (index first i cap) = slots (index first i cap) := by
  simp [write, index_ne live space]

theorem overwrite_order {first cap : Nat} (valid : first < cap) (slots : Nat → α) (value : α)
    {i : Nat} (live : i < cap) :
    write slots (index first cap cap) value (index (index first 1 cap) i cap) =
      if i+1 = cap then value else slots (index first (i+1) cap) := by
  rw [shift valid live]
  have start : index first cap cap = first := by unfold index; split <;> omega
  by_cases last : i+1 = cap
  · simp [last, write]
  · have neq : index first (i+1) cap ≠ first := by unfold index; split <;> omega
    simp [last, write, start, neq]

/-- The check used when admitting a bank reserves its entire byte range. All
reads of a full slot, including any variable-length field, then fit the arena. -/
theorem slot_fits {first i cap stride used : Nat} (valid : first < cap) (live : i ≤ cap)
    (layout : used + cap * stride ≤ 520000) :
    used + index first i cap * stride + stride ≤ 520000 := by
  have less := index_lt valid live
  have h := Nat.mul_le_mul_right stride (show index first i cap + 1 ≤ cap by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

end RegScript.Deque
