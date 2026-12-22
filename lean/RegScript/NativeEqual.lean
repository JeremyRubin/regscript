import RegScript.NativeMachine
import RegScript.COperand
import RegScript.CValueEqual

namespace RegScript.Native.Resident
open VM

private def sources (st : Machine) (it : Option Nat) :=
  operandValue st it.isSome (UInt8.ofNat (it.getD 0))

private theorem sources_eq {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (it : Option Nat) : sources s.view it = s.view.source it := by
  obtain ⟨_, owns⟩ := h.ownership
  funext sel
  rw [sources, operandValue_eq _ _ _ _ owns.named]
  cases it with
  | none => rfl
  | some i =>
    have wrap : UInt8.ofNat (i % 256) = UInt8.ofNat i := by apply UInt8.toNat.inj; simp
    simp [Machine.source, wrap]

private def compareBytes (s : Resident) (left right : Bytes) : Option Resident := do
  let charge := equalCharge (UInt16.ofNat left.length) (UInt16.ofNat right.length)
  let paid ← s.debit charge.toNat
  guard (left.length = right.length ∧ left = right)
  return paid

/-- The decoded operand slice must end immediately after the selector or
the length-prefixed literal. The physical byte walker supplies that slice. -/
def verifyEqual (s : Resident) (it : Option Nat) (header : UInt8) (args : Bytes) : Option Resident := do
  let sel :: rest := args | none
  let left ← sources s.view it (UInt8.ofNat (header.toNat % 16))
  if sel = 255 then
    let len :: literal := rest | none
    guard (literal.length = len.toNat)
    compareBytes s left literal
  else
    guard rest.isEmpty
    compareBytes s left (← sources s.view it sel)

private theorem compare_eq {ctx : Context} {budget : UInt32} {s : Resident} (h : s.Valid ctx budget)
    (left right : Bytes) (size : left.length ≤ 520) :
    Option.Rel (fun n m => n.Valid ctx budget ∧ n.view = m) (compareBytes s left right)
      (do let m ← s.view.debit (units (max left.length right.length)); guard (left == right); return m) := by
  by_cases same : left = right
  · subst right
    let n := UInt16.ofNat left.length
    have width : n.toNat = left.length := UInt16.toNat_ofNat_of_lt' (by change _ < 65536; omega)
    have charge : (equalCharge n n).toNat = units left.length := by
      rw [equalCharge_correct n n (width ▸ size) (width ▸ size), width, Nat.max_self]
    simp only [compareBytes, show UInt16.ofNat left.length = n from rfl, charge, Nat.max_self,
      ← debit_view, BEq.rfl, true_and, guard, if_true, pure, bind]
    cases paid : s.debit (units left.length) with
    | none => exact .none
    | some next => exact .some ⟨debit_valid h paid, rfl⟩
  · simp [compareBytes, same, guard, failure]

theorem verifyEqual_body {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget) (pc : Nat)
    (it : Option Nat) (header : UInt8) (args : Bytes) (family : header.toNat / 16 = 12) :
    Option.Rel (fun n m => n.Valid ctx budget ∧ n.view = m)
      (s.verifyEqual it header args) (base ctx pc it header args s.view) := by
  cases args with
  | nil => simp [verifyEqual, base, family]
  | cons sel rest =>
    simp only [verifyEqual, base, family, sources_eq h]
    cases lhs : s.view.source it (UInt8.ofNat (header.toNat % 16)) with
    | none => exact .none
    | some left =>
      have dst : (UInt8.ofNat (header.toNat % 16)).toNat = header.toNat % 16 :=
        UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
      have size : left.length ≤ 520 := by
        obtain ⟨_, owns⟩ := h.ownership
        simp only [Machine.source, dst] at lhs
        split at lhs
        · cases lhs; apply owns.named
        · have last : header.toNat % 16 = 15 := by omega
          simp [last] at lhs
      by_cases lit : sel = 255
      · subst sel
        cases rest with
        | nil => exact .none
        | cons len literal =>
          by_cases width : literal.length = len.toNat
          · simpa [guard, width] using compare_eq h left literal size
          · simp [guard, width, failure]
      · cases rest with
        | nil =>
          cases rhs : s.view.source it sel with
          | none => simp [lit, guard]
          | some right => simpa [lit, guard, rhs] using compare_eq h left right size
        | cons x xs => simp [lit, guard, failure]

theorem verifyEqual_step {s : Resident} {ctx : Context} {budget : UInt32} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc : Nat) (header : UInt8) (args : Bytes) (family : header.toNat / 16 = 12) :
    Option.Rel (fun n m => n.Valid ctx budget ∧ n.view = m)
      ((s.debit 1).bind fun paid => paid.verifyEqual frame.ordinals.head? header args)
      (execInstr ctx frame (.op pc header args) s.view) := by
  simp only [execInstr, family, Nat.reduceEqDiff, if_false, ← debit_view]
  cases paid : s.debit 1 with
  | none => exact .none
  | some p => exact verifyEqual_body (debit_valid h paid) pc _ _ _ family

end RegScript.Native.Resident
