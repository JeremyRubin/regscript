import RegScript.ReleaseMachine

/-! Proposed TRIM operands after the unassigned instruction header.
Only the exact pair of b0 selectors encodes ALL. -/
namespace RegScript.Extensions.Trim

open ReleaseMachine

/-- Match the encoded selectors separately from their numeric values. -/
def trimmed (xs : List Bytes) (a b : UInt8) (front back : Nat) : Option (List Bytes) := do
  if a = 0x10 ∧ b = 0x10 then return []
  guard (front ≤ xs.length ∧ back ≤ xs.length - front)
  return (xs.drop front).take (xs.length - front - back)

theorem zero_counts (xs : List Bytes) (a b : UInt8) :
    trimmed xs a b 0 0 = some (if a = 0x10 ∧ b = 0x10 then [] else xs) := by
  by_cases h : a = 0x10 ∧ b = 0x10 <;> simp [trimmed, h, guard]

theorem keep_middle (left middle right : List Bytes) {a b : UInt8}
    (counts : ¬(a = 0x10 ∧ b = 0x10)) :
    trimmed (left ++ middle ++ right) a b left.length right.length = some middle := by
  have fits : left.length ≤ left.length + middle.length + right.length ∧
      right.length ≤ left.length + middle.length + right.length - left.length := by omega
  have len : left.length + middle.length + right.length - left.length - right.length =
      middle.length := by omega
  simp [trimmed, counts, List.append_assoc, ← Nat.add_assoc, fits, len, guard]

private def count (ord : Option Nat) (sel : UInt8) : Op Nat := do
  let n ← liftM (ReleaseWords.numeric sel (← source ord sel))
  return n.toNat

def trim (ord : Option Nat) : Op Unit := do
  debit 1
  let id := (← codeByte).toNat
  guard (id < 64)
  let bank ← bank id
  let a ← codeByte
  let b ← codeByte
  let front ← count ord a
  let back ← count ord b
  let values ← liftM (trimmed bank.values a b front back)
  setBank id {bank with values}
  modify fun s => {s with dispatched := s.dispatched + 1}

private def cells := [ReleaseWords.word 1, ReleaseWords.word 2, ReleaseWords.word 0]

private def run (code : Bytes) (ticks := 1) (ord : Option Nat := none) :
    Option (List Bytes) := do
  let (_, s) ← trim ord {
    code, remaining := ticks, registers := fun _ => ReleaseWords.word 0
    banks := [⟨⟨8, 3, false⟩, cells⟩], ages := [2]}
  guard (s.code.isEmpty ∧ s.remaining = 0 ∧ s.dispatched = 1 ∧ s.ages = [2])
  return (← s.banks[0]?).values

#guard run [0, 0x10, 0x10] == some []
#guard run [0, 0, 1] == some cells
#guard run [0, 0x10, 0] == some cells
#guard run [0, 0x20, 0x28] == some cells
#guard run [0, 0x30, 0x10] 1 (some 0) == some cells
#guard run [0, 0x11, 0x10] == some (cells.drop 1)
#guard run [0, 0x10, 0x11] == some (cells.take 2)
#guard run [0, 0x11, 0x11] == some [ReleaseWords.word 2]
#guard run [0, 0x11, 0x42] == some [ReleaseWords.word 2]
#guard run [0, 0x10, 0x13] == some []
#guard run [0, 0x12, 0x12] == none
#guard run [0, 0x10, 0x10] 0 == none
#guard run [1, 0x10, 0x10] == none
#guard run [0, 0x10] == none

end RegScript.Extensions.Trim
