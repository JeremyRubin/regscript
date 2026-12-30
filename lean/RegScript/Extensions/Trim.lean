import RegScript.ReleaseMachine

/-! Proposed TRIM operands after the unassigned instruction header.
Bit 7 of the region byte selects ALL and bit 6 is reserved. -/
namespace RegScript.Extensions.Trim

open ReleaseMachine

def trimmed (xs : List Bytes) (front back : Nat) : Option (List Bytes) := do
  guard (front ≤ xs.length ∧ back ≤ xs.length - front)
  return (xs.drop front).take (xs.length - front - back)

theorem zero_counts (xs : List Bytes) : trimmed xs 0 0 = some xs := by
  simp [trimmed, guard]

theorem keep_middle (left middle right : List Bytes) :
    trimmed (left ++ middle ++ right) left.length right.length = some middle := by
  have fits : left.length ≤ left.length + middle.length + right.length ∧
      right.length ≤ left.length + middle.length + right.length - left.length := by omega
  have len : left.length + middle.length + right.length - left.length - right.length =
      middle.length := by omega
  simp [trimmed, List.append_assoc, ← Nat.add_assoc, fits, len, guard]

def trim (ord : Option Nat) : Op Unit := do
  debit 1
  let region ← codeByte
  guard (region &&& 0x40 = 0)
  let id := (region &&& 0x3f).toNat
  let target ← bank id
  let values ← if region &&& 0x80 != 0 then pure [] else do
    let front ← ReleaseWords.readNumber (effects ord)
    let back ← ReleaseWords.readNumber (effects ord)
    liftM (trimmed target.values front.toNat back.toNat)
  setBank id {target with values}
  modify fun s => {s with dispatched := s.dispatched + 1}

/-- ALL consumes only the region byte, preserving the next instruction. -/
theorem clear (s : State) (ord : Option Nat) (region : UInt8) (tail : Bytes)
    (b : Bank) (code : s.code = region :: tail) (funded : 1 ≤ s.remaining)
    (valid : region &&& 0x40 = 0) (all : region &&& 0x80 ≠ 0)
    (target : s.banks[(region &&& 0x3f).toNat]? = some b) :
    trim ord s = some ((), {s with
      code := tail
      banks := s.banks.set (region &&& 0x3f).toNat {b with values := []}
      remaining := s.remaining - 1
      dispatched := s.dispatched + 1}) := by
  simp at target
  simp [trim, debit, codeByte, bank, setBank, code, funded, valid, all, target,
    bind, StateT.bind, pure, guard, StateT.pure]
  rfl

private def cells := [ReleaseWords.word 1, ReleaseWords.word 2, ReleaseWords.word 0]

private def run (code : Bytes) (ticks := 1) (ord : Option Nat := none) :
    Option (List Bytes) := do
  let (_, s) ← trim ord {
    code, remaining := ticks, registers := fun _ => ReleaseWords.word 0
    banks := [⟨⟨8, 3, false⟩, cells⟩], ages := [2]}
  guard (s.code.isEmpty ∧ s.remaining = 0 ∧ s.dispatched = 1 ∧ s.ages = [2])
  return (← s.banks[0]?).values

#guard run [0x80] == some []
#guard run [0x80] 0 == none
#guard run [0x81] == none
#guard run [0x40, 0x10, 0x10] == none
#guard run [0xc0] == none
#guard run [0, 0x10, 0x10] == some cells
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
