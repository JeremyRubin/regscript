import RegScript.CSourceMemoryServices

namespace RegScript.CSource.MemoryServices
open VM ReleaseMachine
open RestrictedC (segmentProgram SegmentProgram)

/-- The C plural loop indexes the old live payload starting at the count
left after the pop. The captured spans retain their order and contents. -/
def capture (xs : List Bytes) (k : Nat) : List Bytes :=
  List.ofFn fun j : Fin k => xs[xs.length - k + j.val]?.getD []

theorem capture_eq (xs : List Bytes) (k : Nat) (enough : k ≤ xs.length) :
    capture xs k = xs.drop (xs.length-k) := by
  apply List.ext_getElem
  · simp [capture]; omega
  · intro j left _
    have small : j < k := by simpa [capture] using left
    simp [capture, List.getElem?_eq_getElem (by omega : xs.length - k + j < xs.length)]

/-- An index into the C parts[64] output must denote an allocated slot.
Testing used == 64 rejects the first exhausted count. A count greater than
64 has no valid address in the array either. -/
private def nextSlot (used : Nat) : Option (Fin segmentProgram.limit) :=
  if used = segmentProgram.limit then none
  else if h : used < segmentProgram.limit then some ⟨used,h⟩ else none

private def addGroup (parts : List Bytes) (k : Nat) (b : Bank) : Option (List Bytes × List Bytes) := do
  guard (parts.length+k ≤ segmentProgram.limit)
  guard (k ≤ b.values.length)
  return (b.values.take (b.values.length-k), parts ++ capture b.values k)

private theorem addGroup_eq (parts : List Bytes) (k : Nat) (b : Bank) :
    addGroup parts k b = (do
      guard (k ≤ b.values.length ∧ parts.length+k ≤ 64)
      return (b.values.take (b.values.length-k), parts ++ b.values.drop (b.values.length-k))) := by
  by_cases one : parts.length+k ≤ 64 <;> by_cases two : k ≤ b.values.length <;>
    simp [addGroup, segmentProgram, one, two, guard, failure, capture_eq]

def append (ord : Option Nat) (parts : List Bytes) (sel : UInt8) : Op (List Bytes) :=
  segmentProgram.append sel (fun id k => do
    let b ← bank id
    let (rest, out) ← liftM (addGroup parts k b)
    setBank id {b with values := rest}
    return out) (do
    let _ ← liftM (nextSlot parts.length)
    return parts ++ [← source ord sel])

private theorem addGroupStates (parts : List Bytes) (k : Nat) (b : Bank) :
    (do
      let (rest, out) ← liftM (addGroup parts k b)
      setBank 0 {b with values := rest}
      pure out : Op (List Bytes)) = (do
      guard (k ≤ b.values.length ∧ parts.length+k ≤ 64)
      setBank 0 {b with values := b.values.take (b.values.length-k)}
      return parts ++ b.values.drop (b.values.length-k)) := by
  rw [addGroup_eq]
  by_cases ok : k ≤ b.values.length ∧ parts.length+k ≤ 64 <;> simp [guard, ok, failure] <;> rfl

theorem append_eq (ord : Option Nat) (parts : List Bytes) (sel : UInt8) :
    append ord parts sel = appendSegment ord parts sel := by
  unfold append SegmentProgram.append appendSegment
  by_cases group : 128 ≤ sel.toNat ∧ sel.toNat < 192
  · have cGroup : segmentProgram.groupLo ≤ sel.toNat ∧ sel.toNat ≤ segmentProgram.groupHi := by
      change 128 ≤ sel.toNat ∧ sel.toNat ≤ 191; omega
    have k : sel.toNat - segmentProgram.groupLo + 1 = sel.toNat-127 := by change sel.toNat-128+1 = _; omega
    rw [if_pos cGroup, if_pos group, k]
    simp only [show segmentProgram.bank = 0 from rfl, addGroupStates]
  · have cGroup : ¬(segmentProgram.groupLo ≤ sel.toNat ∧ sel.toNat ≤ segmentProgram.groupHi) := by
      change ¬(128 ≤ sel.toNat ∧ sel.toNat ≤ 191); omega
    rw [if_neg cGroup, if_neg group]
    simp only [source_eq]
    by_cases room : parts.length < 64
    · have ne : parts.length ≠ 64 := by omega
      simp [nextSlot, segmentProgram, ne, room, guard]
      rfl
    · by_cases full : parts.length = 64 <;>
        simp [nextSlot, segmentProgram, full, room, guard, failure] <;> rfl

def segments (ord : Option Nat) : Op (List Bytes) :=
  segmentProgram.loop codeByte debit (append ord)

theorem segments_eq (ord : Option Nat) : segments ord = ReleaseMachine.segments ord := by
  have cost (n : Nat) : RestrictedC.unitsProgram.eval n 8 = units n := rfl
  simp only [segments, SegmentProgram.loop, segmentProgram, ReleaseMachine.segments, append_eq, cost]
  rfl

end RegScript.CSource.MemoryServices
