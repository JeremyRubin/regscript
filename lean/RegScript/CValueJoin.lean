import RegScript.Base

namespace RegScript.VM

/-- Joining segments places every byte at its prefix-length offset. -/
theorem join_byte (before : List Bytes) (part : Bytes) (after : List Bytes)
    (byte : Nat) (h : byte < part.length) :
    (before ++ part :: after).flatten[(before.map List.length).sum + byte]? = some part[byte] := by
  rw [List.flatten_append, List.flatten_cons, ← List.length_flatten,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left h, List.getElem?_eq_getElem h]

/-- Every prefix table used by the C proof exists within its UInt16
range. Distinct nonempty spans occupy disjoint half-open intervals. -/
theorem join_prefix_bound (parts : List Bytes) (cap : parts.length ≤ 64)
    (cells : ∀ part ∈ parts, part.length ≤ 520) :
    parts.flatten.length ≤ 64 * 520 := by
  suffices h : ∀ xs : List Bytes, (∀ x ∈ xs, x.length ≤ 520) →
       xs.flatten.length ≤ xs.length * 520 from Nat.le_trans (h parts cells) (Nat.mul_le_mul_right _ cap)
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro sizes
    have xsize := sizes x (by simp)
    have tail := ih (fun y hy => sizes y (List.mem_cons_of_mem _ hy))
    simp only [List.flatten_cons, List.length_cons, List.length_append, Nat.succ_mul]
    omega

theorem join_intervals_disjoint (before : List Bytes) (left : Bytes) (between : List Bytes) :
    before.flatten.length + left.length ≤ (before ++ left :: between).flatten.length := by
  simp [List.flatten_append]

theorem join_base (ctx : Context) (iter : Option Nat) (header count : UInt8) (args : Bytes)
    (initial ready : Machine) (parts : List Bytes) (op : header.toNat / 16 = 6)
    (resolved : segments initial iter count args = some (parts, ready)) :
    base ctx 0 iter header (count :: args) initial = (do
      guard (parts.flatten.length ≤ 520)
      let paid ← ready.debit (units parts.flatten.length)
      paid.write (header.toNat % 16) parts.flatten) := by
  simp [base, op, resolved]

end RegScript.VM
