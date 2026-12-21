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

def Apart (f p n : Nat) : Prop := p+n ≤ f ∨ f+128 ≤ p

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

def fixed (i : Nat) : Prop := i = 0 ∨ i = 3 ∨ i = 4 ∨ 26 ≤ i

structure Active (r s : Registers) (f : Nat) : Prop where
  sp : s 2 = f
  keep : ∀ i, fixed i → volatile i = false → s i = r i

structure Loop (r s : Registers) (f p left acc : Nat) (seen : Bool) : Prop
    extends Active r s f where
  sum : s 8 = acc
  ptr : left ≠ 0 → s 9 = p+8
  block : s 10 = r 10
  count : s 12 = left
  ticks : s 13 = r 13
  flag : s 14 = seen.toNat
  sentinel : s 18 = 2^64-1
  limit : s 19 = blockLimit
  cut : s 20 = blockLimit+1
  banks : s 21 = 64

theorem Active.change {r s : Registers} {f d v : Nat} (a : Active r s f)
    (ok : d ≠ 2 ∧ ¬ fixed d) : Active r (put s d v) f := by
  refine ⟨(if_neg (Ne.symm ok.1)).trans a.sp, ?_⟩
  intro i hi hv
  exact (if_neg (show i ≠ d by rintro rfl; exact ok.2 hi)).trans (a.keep i hi hv)

theorem Active.call {r s t : Registers} {f : Nat} (a : Active r s f)
    (hold : Restores s t) : Active r t f :=
  ⟨(hold 2 (by decide) rfl).trans a.sp, fun i hi hv =>
    (hold i (by unfold fixed at hi; omega) hv).trans (a.keep i hi hv)⟩

structure Layout (r : Registers) (f : Nat) : Prop where
  room : f+128 < 2^64
  stack : r 2 = f+128
  ret : ReturnAddress code.length (r 1)
  fits : ∀ i, r i < 2^64
  budget : r 10+4 ≤ 2^64
  ticks : r 13+4 ≤ 2^64
  blockAway : Apart f (r 10) 4
  ticksAway : Apart f (r 13) 4
  separate : r 10+4 ≤ r 13 ∨ r 13+4 ≤ r 10

end RegScript.RVReserve
