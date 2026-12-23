import RegScript.CSourceMemoryServices
import RegScript.CSourceReleaseReaders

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
private def nextSlot (used : Nat) : Option (Fin 64) :=
  if used = segmentCode.limit then none
  else if h : used < segmentCode.limit then
    some ⟨used,by rw [segment_code] at h; exact h⟩
  else none

private def addGroup (parts : List Bytes) (k : Nat) (b : Bank) : Option (List Bytes × List Bytes) := do
  guard (parts.length+k ≤ segmentCode.limit)
  guard (k ≤ b.values.length)
  return (b.values.take (b.values.length-k), parts ++ capture b.values k)

private theorem addGroup_eq (parts : List Bytes) (k : Nat) (b : Bank) :
    addGroup parts k b = (do
      guard (k ≤ b.values.length ∧ parts.length+k ≤ 64)
      return (b.values.take (b.values.length-k), parts ++ b.values.drop (b.values.length-k))) := by
  by_cases one : parts.length+k ≤ 64 <;> by_cases two : k ≤ b.values.length <;>
    simp [addGroup, segment_code, segmentProgram, one, two, guard, failure, capture_eq]

def append (ord : Option Nat) (parts : List Bytes) (sel : UInt8) : Op (List Bytes) :=
  segmentCode.append sel (fun id k => do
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
  rw [append, segment_code]
  unfold SegmentProgram.append appendSegment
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
      simp [nextSlot, segment_code, segmentProgram, ne, room, guard]
      rfl
    · by_cases full : parts.length = 64 <;>
        simp [nextSlot, segment_code, segmentProgram, full, room, guard, failure] <;> rfl

def segmentList (ord : Option Nat) (count : Nat) : Op (List Bytes) :=
  segmentCode.list count ReleaseReaders.codeByte debit (append ord)

theorem segmentList_eq (ord : Option Nat) (count : Nat) :
    segmentList ord count = ReleaseMachine.segmentList ord count := by
  have cost (n : Nat) : RestrictedC.unitsProgram.eval n 8 = units n := rfl
  simp only [segmentList, segment_code, SegmentProgram.list, segmentProgram, ReleaseReaders.codeByte_eq,
    ReleaseMachine.segmentList, append_eq, cost]

def segments (ord : Option Nat) : Op (List Bytes) :=
  segmentCode.loop ReleaseReaders.codeByte debit (append ord)

theorem segments_eq (ord : Option Nat) : segments ord = ReleaseMachine.segments ord := by
  change (do segmentList ord (← ReleaseReaders.codeByte).toNat) = _
  simp only [ReleaseReaders.codeByte_eq,segmentList_eq,ReleaseMachine.segments]

end RegScript.CSource.MemoryServices
