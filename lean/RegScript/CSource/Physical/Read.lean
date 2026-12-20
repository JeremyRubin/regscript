import RegScript.CSource.Physical.Slot

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks

def value (m : Memory Unit) (b : BatchCursor.Storage) (d : Descriptor) (forward : Nat) : Bytes :=
  (bankSpan b (slot m b d forward)).bytes m

def File.peek (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id age : Nat) : Option Bytes := do
  let d ← t.banks[id]?
  if age < d.count then
    return value (f.shared b bankBytes t.arena) b d (ring.peek.eval d.count age)
  else none

def File.pop (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id : Nat) (front : Bool) : Option (Bytes × Table) :=
  t.update id fun d r => do
    guard (0 < r.count)
    let v := value (f.shared b bankBytes r.arena) b d (ring.popAt r.count front)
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
  unfold File.peek Table.peek
  cases selected : t.banks[id]? with
  | none => rfl
  | some d =>
    simp only [bind,Option.bind_some,DeclaredBanks.peek]
    by_cases live : age < d.count
    · have member := List.mem_iff_getElem?.mpr ⟨id,selected⟩
      have read := (slot_span (b := b) f valid fits bound member (peek_live live)).2.2
      rw [if_pos live]
      change some _ = if age < d.count then _ else _
      rw [if_pos live]
      exact congrArg some read
    · simp [live,Descriptor.resident]

theorem File.pop_eq (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000) (id : Nat) (front : Bool) :
    f.pop b bankBytes t id front = t.pop id front := by
  unfold File.pop Table.pop Table.update
  cases selected : t.banks[id]? with
  | none => rfl
  | some d =>
    by_cases nonempty : 0 < d.count
    · have member := List.mem_iff_getElem?.mpr ⟨id,selected⟩
      have live : ring.popAt d.count front < d.count := by
        cases front <;> simp [ring_eq,RestrictedC.RingProgram.popAt,
          RestrictedC.ringProgram,RestrictedC.RingPosition.eval] <;> omega
      have read : value (f.shared b bankBytes t.arena) b d (ring.popAt d.count front) =
          (d.resident t.arena).at d.offset d.shape (ring.popAt d.count front) :=
        (slot_span f valid fits bound member live).2.2
      simp only [bind,Option.bind_some,DeclaredBanks.pop,Descriptor.resident] at read ⊢
      rw [read]
    · simp [DeclaredBanks.pop,Descriptor.resident,guard,nonempty,failure]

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
