import RegScript.Deque
import RegScript.Model

/-! The list specification orders a bank from its oldest to its newest value.
The ring implementation reads and writes addressed physical slots. Only live
slots have a decoding invariant; stale or never initialized slots are arbitrary. -/
namespace RegScript.BankStorage

open RegScript.Deque (index)

structure Shape where
  width : Nat
  capacity : Nat
  isVariable : Bool
  deriving DecidableEq, Repr

def Shape.accepts (s : Shape) (v : Bytes) : Bool :=
  v.length ≤ s.width && (s.isVariable || v.length == s.width)

def Shape.stride (s : Shape) := s.width + if s.isVariable then 2 else 0

/-- Each physical slot supplies bytes at offsets in its stride. -/
abbrev Slot := Nat → UInt8

def storedSize (slot : Slot) : Nat :=
  (slot 0).toNat + 256 * (slot 1).toNat

def readValue (s : Shape) (slot : Slot) : Bytes :=
  let start := if s.isVariable then 2 else 0
  let size := if s.isVariable then storedSize slot else s.width
  List.ofFn fun i : Fin size => slot (start + i.val)

/-- The source byte list is a snapshot of the source span. The header is outside
the payload; unwritten bytes in the destination retain their old contents. -/
def writeValue (s : Shape) (slot : Slot) (v : Bytes) (i : Nat) : UInt8 :=
  if s.isVariable && i == 0 then v.length.toUInt8
  else if s.isVariable && i == 1 then (v.length / 256).toUInt8
  else
    let j := i - (if s.isVariable then 2 else 0)
    v[j]?.getD (slot i)

theorem serializedSize {s : Shape} {v : Bytes} (variableWidth : s.isVariable = true)
    (bounded : v.length ≤ 520) (slot : Slot) :
    storedSize (writeValue s slot v) = v.length := by
  simp [storedSize, writeValue, variableWidth, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show v.length / 256 < 256 by omega)]
  omega

theorem read_write {s : Shape} {v : Bytes} (width : s.width ≤ 520)
    (fits : s.accepts v = true) (slot : Slot) :
    readValue s (writeValue s slot v) = v := by
  cases variableWidth : s.isVariable with
  | false =>
    have same : v.length = s.width := by simp [Shape.accepts, variableWidth] at fits; exact fits.2
    apply List.ext_getElem
    · simp [readValue, variableWidth, same]
    · intro i _ hi
      simp [readValue, writeValue, variableWidth, List.getElem?_eq_getElem hi]
  | true =>
    have len : v.length ≤ s.width := by simpa [Shape.accepts, variableWidth] using fits
    have size := serializedSize variableWidth (show v.length ≤ 520 by omega) slot
    apply List.ext_getElem
    · simp [readValue, variableWidth, size]
    · intro i _ hi
      simp [readValue, writeValue, variableWidth, List.getElem?_eq_getElem hi,
        show ¬2+i = 1 by omega]

structure Ring where
  first : Nat
  count : Nat
  slots : Nat → Slot

def Ring.valid (r : Ring) (s : Shape) : Prop :=
  r.first < s.capacity ∧ r.count ≤ s.capacity ∧ s.width ≤ 520

def Ring.atForward (r : Ring) (s : Shape) (i : Nat) : Bytes :=
  readValue s (r.slots (index r.first i s.capacity))

def Ring.view (r : Ring) (s : Shape) : List Bytes :=
  List.ofFn fun i : Fin r.count => r.atForward s i.val

def Ring.push (r : Ring) (s : Shape) (overwrite : Bool) (v : Bytes) : Option Ring := do
  guard (s.accepts v && (overwrite || r.count != s.capacity))
  let atSlot := index r.first r.count s.capacity
  let slots := Deque.write r.slots atSlot (writeValue s (r.slots atSlot) v)
  if r.count < s.capacity then
    return {r with slots, count := r.count+1}
  else return {r with slots, first := index r.first 1 s.capacity}

def push (s : Shape) (overwrite : Bool) (v : Bytes) (xs : List Bytes) : Option (List Bytes) := do
  guard (s.accepts v && (overwrite || xs.length < s.capacity))
  return (if xs.length < s.capacity then xs else xs.drop 1) ++ [v]


@[simp] theorem length_view (r : Ring) (s : Shape) : (r.view s).length = r.count := by
  simp [Ring.view]

@[simp] theorem get_view (r : Ring) (s : Shape) (i : Nat) (h : i < (r.view s).length) :
    (r.view s)[i] = r.atForward s i := by simp [Ring.view]

private def Ring.put (r : Ring) (s : Shape) (v : Bytes) :=
  let dest := index r.first r.count s.capacity
  Deque.write r.slots dest (writeValue s (r.slots dest) v)

private theorem append_view (r : Ring) (s : Shape) (v : Bytes) (space : r.count < s.capacity)
    (width : s.width ≤ 520) (fits : s.accepts v = true) :
    ({r with slots := r.put s v, count := r.count+1} : Ring).view s = r.view s ++ [v] := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_append, get_view, length_view]
    by_cases live : i < r.count
    · simp [live, Ring.atForward, Ring.put, Deque.push_retains space _ _ live]
    · simp only [length_view] at hi
      have last : i = r.count := by omega
      subst i
      simp [Ring.atForward, Ring.put, Deque.write, read_write width fits]

private theorem overwrite_view (r : Ring) (s : Shape) (v : Bytes) (valid : r.valid s)
    (full : r.count = s.capacity) (fits : s.accepts v = true) :
    ({r with slots := r.put s v, first := index r.first 1 s.capacity} : Ring).view s =
      (r.view s).drop 1 ++ [v] := by
  obtain ⟨first, _, width⟩ := valid
  apply List.ext_getElem
  · simp; omega
  · intro i hi _
    have live : i < s.capacity := by simpa [full] using hi
    simp only [List.getElem_append, get_view, length_view, List.length_drop]
    simp only [Ring.atForward, Ring.put, full, Deque.overwrite_order first _ _ live]
    by_cases last : i+1 = s.capacity
    · have nd : ¬i < s.capacity-1 := by omega
      rw [if_pos last, dif_neg nd]
      simp [show i - (s.capacity-1) = 0 by omega, read_write width fits]
    · have younger : i < s.capacity - 1 := by omega
      simp [last, younger, Ring.atForward]

theorem push_eq (r : Ring) (s : Shape) (v : Bytes) (ow : Bool) (valid : r.valid s) :
    (r.push s ow v).map (·.view s) = push s ow v (r.view s) := by
  have cap := valid.2.1
  by_cases space : r.count < s.capacity
  · have neq : r.count ≠ s.capacity := by omega
    by_cases fits : s.accepts v = true
    · simpa [Ring.push, push, guard, fits, space, neq, Ring.put] using append_view r s v space valid.2.2 fits
    · simp [Ring.push, push, guard, failure, fits]
  · have full : r.count = s.capacity := by omega
    by_cases fits : s.accepts v = true
    · cases ow <;> simp [Ring.push, push, guard, failure, full, fits]
      simpa [Ring.put, full] using overwrite_view r s v valid full fits
    · simp [Ring.push, push, guard, failure, fits]

theorem push_valid {r next : Ring} {s : Shape} {v : Bytes} {ow : Bool} (valid : r.valid s)
    (ok : r.push s ow v = some next) : next.valid s := by
  obtain ⟨first, count, width⟩ := valid
  by_cases allowed : (s.accepts v && (ow || r.count != s.capacity)) = true
  · by_cases space : r.count < s.capacity
    · simp [Ring.push, guard, allowed, space] at ok
      subst next
      exact ⟨first, by dsimp; omega, width⟩
    · simp [Ring.push, guard, allowed, space] at ok
      subst next
      exact ⟨Deque.index_lt first (by omega), count, width⟩
  · simp [Ring.push, guard, failure, allowed] at ok

def Ring.peek (r : Ring) (s : Shape) (age : Nat) : Option Bytes :=
  if age < r.count then some (r.atForward s (r.count-1-age)) else none

def peek (xs : List Bytes) (age : Nat) : Option Bytes := xs.reverse[age]?

theorem peek_eq (r : Ring) (s : Shape) (age : Nat) :
    r.peek s age = peek (r.view s) age := by
  by_cases h : age < r.count
  · simp [Ring.peek, peek, h, List.getElem_reverse]
  · simp [Ring.peek, peek, h]

def Ring.pop (r : Ring) (s : Shape) (front : Bool) : Option (Bytes × Ring) := do
  guard (r.count > 0)
  let value := r.atForward s (if front then 0 else r.count-1)
  let first := if front then index r.first 1 s.capacity else r.first
  return (value, {r with first, count := r.count-1})

def pop (xs : List Bytes) (front : Bool) : Option (Bytes × List Bytes) :=
  if front then xs.head?.map (·, xs.drop 1) else xs.getLast?.map (·, xs.dropLast)

theorem pop_eq (r : Ring) (s : Shape) (front : Bool) (valid : r.valid s) :
    (r.pop s front).map (fun (v, next) => (v, next.view s)) = pop (r.view s) front := by
  by_cases live : 0 < r.count
  · have head : 0 < (r.view s).length := by simpa using live
    have ne : r.view s ≠ [] := List.ne_nil_of_length_pos head
    cases front
    · have order : ({r with count := r.count-1} : Ring).view s = (r.view s).dropLast := by
        apply List.ext_getElem <;> simp [Ring.atForward]
      simp [Ring.pop, pop, guard, live, List.getLast?_eq_some_getLast ne,
        List.getLast_eq_getElem, order]
    · have order : ({r with first := index r.first 1 s.capacity, count := r.count-1} : Ring).view s =
          (r.view s).drop 1 := by
        apply List.ext_getElem
        · simp
        · intro i hi _
          have bound : i < s.capacity := by have := valid.2.1; simp at hi; omega
          simp [Ring.atForward, Deque.shift valid.1 bound]
      simp [Ring.pop, pop, guard, live, List.head?_eq_some_head ne, List.head_eq_getElem, order]
  · have zero : r.count = 0 := by omega
    have nilView : r.view s = [] := List.length_eq_zero_iff.mp (by simpa using zero)
    cases front <;> simp [Ring.pop, pop, guard, failure, zero, nilView]

end RegScript.BankStorage
