import RegScript.RV.Reserve.Header

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- A null program field denotes another spend. A non-null span with
a null data pointer is malformed even if its length is zero. -/
structure Item where
  physical : Nat
  program : Option (Nat × List Byte)

def resolve (item : Item) : Option Input :=
  if blockLimit < item.physical then none else
    match item.program with
    | none => some (.other item.physical)
    | some (src, wire) =>
      if src = 0 ∨ blockLimit < wire.length ∨ 16*item.physical < wire.length then none
      else (amount wire).map (Input.register item.physical)

def addCharge (acc cost : Nat) := if acc ≤ blockLimit then acc+cost else acc

def debit (balance acc : Nat) (seen : Bool) : Option (Nat × Nat) :=
  let total := if seen then acc else 0
  if total ≤ balance then some (balance-total, 4*total) else none

def evaluate (balance acc : Nat) (seen : Bool) (items : List Item) := do
  let inputs ← items.mapM resolve
  debit balance (Admission.collect blockLimit acc (inputs.map Input.contribution))
    (seen || inputs.any Input.participates)

theorem evaluate_cons (balance acc : Nat) (seen : Bool) (item : Item) (items : List Item) :
    evaluate balance acc seen (item::items) = (resolve item).bind fun i =>
      evaluate balance (addCharge acc i.contribution) (seen || i.participates) items := by
  unfold evaluate
  rw [List.mapM_cons]
  cases resolve item <;> cases items.mapM resolve <;>
    simp [Admission.collect, addCharge, Bool.or_assoc]

theorem evaluate_eq {balance : Nat} (ok : balance ≤ blockLimit) (items : List Item) :
    evaluate balance 0 false items = (items.mapM resolve).bind (Admission.reserve balance) := by
  unfold evaluate
  cases items.mapM resolve with
  | none => rfl
  | some inputs =>
    have h := Admission.collect_exact_or_over blockLimit 0 (inputs.map Input.contribution)
    simp only [Nat.zero_add] at h
    simp only [bind, Option.bind_some, Bool.false_or, debit, Admission.reserve_eq, reservation,
      ok, true_and]
    cases inputs.any Input.participates
    · rfl
    · simp only [if_true]
      split <;> split <;> first | omega | congr 2 <;> omega

/-- The array occupies 16 bytes per record. The program span, if
present, contains the data pointer and its byte count. -/
structure Record (m : RAM) (f p : Nat) (item : Item) : Prop where
  physical : readLE m 8 p = item.physical
  span :
    let q := readLE m 8 (p+8)
    match item.program with
    | none => q = 0
    | some (src, wire) =>
        q ≠ 0 ∧ q+16 ≤ 2^64 ∧ Apart f q 16 ∧ readLE m 8 q = src ∧
        readLE m 8 (q+8) = wire.length ∧ (src ≠ 0 → Backed m f src wire)

def Records (m : RAM) (f p : Nat) : List Item → Prop
  | [] => True
  | x :: xs => Record m f p x ∧ Records m f (p+16) xs

structure Loop (r s : Registers) (f p left acc : Nat) (seen : Bool) : Prop
    extends Active r s f where
  sum : s 20 = acc
  ptr : left ≠ 0 → s 21 = p+8
  block : s 9 = r 10
  count : s 18 = left
  ticks : s 8 = r 13
  flag : s 10 = seen.toNat
  sentinel : s 23 = 2^64-1
  limit : s 25 = blockLimit
  cut : s 26 = blockLimit+1
  banks : s 22 = 63
  seven : s 24 = 7

end RegScript.RVReserve
