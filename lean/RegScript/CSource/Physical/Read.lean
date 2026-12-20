import RegScript.CSource.Physical.Slot

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks

def File.peekSpan (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id age : Nat) : Option CellWrite.Span := do
  let d ← t.banks[id]?
  guard (age < d.count)
  return bankSpan b (slot (f.shared b bankBytes t.arena) b d (ring.peek.eval d.count age))

def File.peek (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id age : Nat) : Option Bytes :=
  (f.peekSpan b bankBytes t id age).map (·.bytes (f.shared b bankBytes t.arena))

def File.popSpan (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id : Nat) (front : Bool) : Option (CellWrite.Span × Table) :=
  t.update id fun d r => do
    guard (0 < r.count)
    let v := bankSpan b (slot (f.shared b bankBytes r.arena) b d (ring.popAt r.count front))
    let first := if front then ring.advance Deque.index r.first d.shape.capacity else r.first
    return (v, {r with first, count := r.count-1})

variable {bankBytes : Nat} {t : Table}

private theorem peek_live {age count : Nat} (live : age < count) :
    ring.peek.eval count age < count := by
  rw [ring_eq]
  simp only [RestrictedC.ringProgram,RestrictedC.RingPosition.eval]
  omega

theorem File.peek_eq (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000) (id age : Nat) :
    f.peek b bankBytes t id age = t.peek id age := by
  unfold File.peek File.peekSpan Table.peek
  cases selected : t.banks[id]? with
  | none => rfl
  | some d =>
    simp only [bind,Option.bind_some,DeclaredBanks.peek]
    by_cases live : age < d.count
    · have member := List.mem_iff_getElem?.mpr ⟨id,selected⟩
      have read := (slot_span (b := b) f valid fits bound member (peek_live live)).2.2
      simp only [Descriptor.resident,guard,live,if_true,pure,Option.bind_some,Option.map_some] at read ⊢
      exact congrArg some read
    · simp [live,Descriptor.resident,guard,failure]

private theorem pop_live {count : Nat} (front : Bool) (nonempty : 0 < count) :
    ring.popAt count front < count := by
  cases front <;> simp [ring_eq,RestrictedC.RingProgram.popAt,
    RestrictedC.ringProgram,RestrictedC.RingPosition.eval] <;> omega

/-- The descriptor changes before the caller debits and writes. Read
the saved pointer from the post-pop table to check its lifetime. -/
theorem File.pop_eq (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000) (id : Nat) (front : Bool) :
    (f.popSpan b bankBytes t id front).map
        (fun (span,next) => (span.bytes (f.shared b bankBytes next.arena),next)) = t.pop id front := by
  unfold File.popSpan Table.pop Table.update
  cases selected : t.banks[id]? with
  | none => rfl
  | some d =>
    by_cases nonempty : 0 < d.count
    · have member := List.mem_iff_getElem?.mpr ⟨id,selected⟩
      have read := (slot_span (b := b) f valid fits bound member (pop_live front nonempty)).2.2
      simp only [bind,Option.bind_some,DeclaredBanks.pop,Descriptor.resident,guard,nonempty,if_true,
        pure,Option.map_some,Table.publish] at read ⊢
      rw [read]
    · simp [DeclaredBanks.pop,Descriptor.resident,guard,nonempty,failure]

theorem File.popSpan_valid (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000)
    {id : Nat} {front : Bool} {span : CellWrite.Span} {next : Table}
    (hit : f.popSpan b bankBytes t id front = some (span,next)) :
    span.len ≤ 520 ∧ span.valid (f.shared b bankBytes next.arena) := by
  cases selected : t.banks[id]? with
  | none => simp [File.popSpan,Table.update,selected] at hit
  | some d =>
    by_cases nonempty : 0 < d.count
    · have member := List.mem_iff_getElem?.mpr ⟨id,selected⟩
      have read := slot_span (b := b) f valid fits bound member (pop_live front nonempty)
      simp only [File.popSpan,Table.update,selected,Descriptor.resident,guard,nonempty,if_true,
        bind,pure,Option.bind_some] at hit
      cases hit
      exact ⟨read.1,read.2.1⟩
    · simp [File.popSpan,Table.update,selected,Descriptor.resident,guard,nonempty,failure] at hit

/-- The same span can be passed directly to write_cell. -/
theorem peek_span (f : File) (b : BatchCursor.Storage) (bound : bankBytes ≤ 520000)
    {d : Descriptor} {id age : Nat} {v : Bytes}
    (valid : t.valid) (fits : t.fits bankBytes) (selected : t.banks[id]? = some d)
    (hit : t.peek id age = some v) :
    let m := f.shared b bankBytes t.arena
    let s := bankSpan b (slot m b d (ring.peek.eval d.count age))
    age < d.count ∧ s.len ≤ 520 ∧ s.valid m ∧ s.bytes m = v := by
  simp only [Table.peek,selected,bind,Option.bind_some,DeclaredBanks.peek] at hit
  split at hit
  · rename_i live
    change age < d.count at live
    have member := List.mem_iff_getElem?.mpr ⟨id,selected⟩
    obtain ⟨size,ok,read⟩ := slot_span (b := b) f valid fits bound member (peek_live live)
    exact ⟨live,size,ok,read.trans (Option.some.inj hit)⟩
  · contradiction

end RegScript.CSource.ResidentRegisters
