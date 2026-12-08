import RegScript.Base

namespace RegScript.VM

/-- Joining segments places every byte at its prefix-length offset. -/
theorem join_byte (before : List Bytes) (part : Bytes) (after : List Bytes)
    (byte : Nat) (h : byte < part.length) :
    (before ++ part :: after).flatten[(before.map List.length).sum + byte]? = some part[byte] := by
  rw [List.flatten_append, List.flatten_cons, ← List.length_flatten,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left h, List.getElem?_eq_getElem h]

theorem join_base (ctx : Context) (iter : Option Nat) (header count : UInt8) (args : Bytes)
    (initial ready : Machine) (parts : List Bytes) (op : header.toNat / 16 = 6)
    (resolved : segments initial iter count args = some (parts, ready)) :
    base ctx iter header (count :: args) initial = (do
      guard (parts.flatten.length ≤ 520)
      let paid ← ready.debit (units parts.flatten.length)
      paid.write (header.toNat % 16) parts.flatten) := by
  simp [base, op, resolved]

end RegScript.VM
