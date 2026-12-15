import RegScript.CSourcePolicyRead
import RegScript.ReleaseMachine

namespace RegScript.CSource.ReleaseReaders
open VM ReleaseMachine

/-- Projecting the unread suffix permits each opcode to begin its model
reader at zero. The source lemmas below also hold for a nonzero live C cursor. -/
private def start (xs : Bytes) : Reader := ⟨⟨some 0,xs.length⟩,0⟩

private theorem live (xs : Bytes) : (start xs).Live xs xs.length := by
  constructor <;> simp [start]

private theorem unread (xs : Bytes) : (start xs).unread xs = xs := by simp [Reader.unread, start]

def payload (n : Nat) (xs : Bytes) : Option (Bytes × Bytes) :=
  (PolicyRead.payload (start xs) xs n).map fun (bs,r) => (bs,r.unread xs)

theorem payload_eq (n : Nat) (xs : Bytes) : payload n xs = Wire.span n xs := by
  rw [payload, PolicyRead.payload_step (live xs), unread]
  by_cases enough : n ≤ xs.length
  · simp [enough, Wire.span, List.length_take, Nat.min_eq_left enough, Reader.unread_skip, unread]
  · simp [enough, Wire.span, List.length_take, Nat.min_eq_right (by omega : xs.length ≤ n), show xs.length ≠ n by omega]

def byte (xs : Bytes) : Option (UInt8 × Bytes) :=
  (Reader.byte? xs (start xs)).map fun (v,r) => (v,r.unread xs)

theorem byte_eq (xs : Bytes) : byte xs = (match xs with | [] => none | v::r => some (v,r)) := by
  rw [byte, PolicyRead.byte_step (live xs), unread]
  cases xs <;> simp [Reader.unread_skip, unread]

def compact (xs : Bytes) : Option (Nat × Bytes) :=
  (PolicyRead.compact? xs (start xs)).map fun (n,r) => (n,r.unread xs)

theorem compact_eq (xs : Bytes) : compact xs = readCompact xs := by
  rw [compact, PolicyRead.compact_step (live xs), unread]
  cases xs with
  | nil => rfl
  | cons tag rest =>
    cases read : readCompact (tag::rest) with
    | none => rfl
    | some pair =>
      obtain ⟨n,tail⟩ := pair
      obtain ⟨len,suffix⟩ := Wire.CPolicyFrame.prefix_width tag rest tail n read
      simp [Reader.unread_skip, unread, len, suffix, Nat.add_comm 1]

def codeByte : Op UInt8 := fun s => do
  let (b,r) ← byte s.code
  return (b,{s with code := r})

def takeCode (n : Nat) : Op Bytes := fun s => do
  let (bs,r) ← payload n s.code
  return (bs,{s with code := r})

def compactCode : Op UInt64 := fun s => do
  let (n,r) ← compact s.code
  return (n.toUInt64,{s with code := r})

def takeStream (n : Nat) : Op Bytes := fun s => do
  let (bs,r) ← payload n s.stream
  return (bs,{s with stream := r})

def compactStream : Op UInt64 := fun s => do
  let (n,r) ← compact s.stream
  return (n.toUInt64,{s with stream := r})

theorem codeByte_eq : codeByte = ReleaseMachine.codeByte := by
  funext s
  cases h : s.code <;> simp [codeByte, ReleaseMachine.codeByte, byte_eq, h]

theorem takeCode_eq (n : Nat) : takeCode n = ReleaseMachine.takeCode n := by
  funext s
  simp [takeCode, ReleaseMachine.takeCode, payload_eq]

theorem compactCode_eq : compactCode = ReleaseMachine.compactCode := by
  funext s
  simp [compactCode, ReleaseMachine.compactCode, compact_eq]

theorem takeStream_eq (n : Nat) : takeStream n = ReleaseMachine.takeStream n := by
  funext s
  simp [takeStream, ReleaseMachine.takeStream, payload_eq]

theorem compactStream_eq : compactStream = ReleaseMachine.compactStream := by
  funext s
  simp [compactStream, ReleaseMachine.compactStream, compact_eq]

end RegScript.CSource.ReleaseReaders
