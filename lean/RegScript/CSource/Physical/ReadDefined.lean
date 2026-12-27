import RegScript.CSource.Physical.Write

/-! Checked reads of the physical workspace. A missing pointer and a
one-past pointer are both unusable for a byte load. Empty spans need
no load. The outer option is preserved even when the caller discards
the bytes or the next instruction rejects. -/
namespace RegScript.CSource
namespace CellWrite

def Memory.load (m : Memory σ) (address : Option Pointer) : Option UInt8 := do
  let p ← address
  guard (p.offset < m.capacity p.block)
  return m.byte p

theorem ignored_load (m : Memory σ) (p : Option Pointer) :
    (m.load p).map (fun _ => ()) = some () ↔
      ∃ q, p = some q ∧ q.offset < m.capacity q.block := by
  cases p with
  | none => simp [Memory.load]
  | some q =>
    by_cases ok : q.offset < m.capacity q.block <;> simp [Memory.load,guard,ok,failure]

def Span.read (v : Span) (m : Memory σ) : Option Bytes :=
  (List.range v.len).mapM fun i => m.load (v.data.map (·.add i))

theorem Span.read_eq {v : Span} {m : Memory σ} (valid : v.valid m) :
    v.read m = some (v.bytes m) := by
  cases v with
  | mk address n =>
    cases address with
    | none =>
      change n = 0 at valid
      subst n
      rfl
    | some p =>
      change p.offset + n ≤ m.capacity p.block at valid
      suffices all : ∀ xs : List Nat, (∀ i ∈ xs, i < n) →
          xs.mapM (fun i => m.load (some (p.add i))) =
            some (xs.map (fun i => m.byte (p.add i))) from
        all (List.range n) (fun i h => List.mem_range.mp h)
      intro xs
      induction xs with
      | nil => intros; rfl
      | cons i xs ih =>
        intro inside
        obtain ⟨lt,rest⟩ := List.forall_mem_cons.mp inside
        have one : m.load (some (p.add i)) = some (m.byte (p.add i)) := by
          simp [Memory.load,guard,Pointer.add,show p.offset + i < m.capacity p.block by omega]
        rw [List.mapM_cons,one,ih rest]
        rfl

end CellWrite
namespace ResidentRegisters
open CellWrite DeclaredBanks BankStorage

/-- The physical length header is itself read through checked loads.
Checking the resulting span alone would miss those two accesses. -/
def readSlot (m : Memory Unit) (b : BatchCursor.Storage) (d : Descriptor) (forward : Nat) :
    Option DeclaredBanks.Borrow := do
  let start := slotStart d forward
  if d.shape.stride = d.shape.width then return ⟨start,d.shape.width⟩
  let p := b.origin.add start
  let lo ← m.load (some (p.add codec.lo))
  let hi ← m.load (some (p.add codec.hi))
  return ⟨start + codec.header,(lo.toUInt32 ||| (hi.toUInt32 <<< codec.bits.toUInt32)).toNat⟩

variable {ctx : Physical.Invocation}

theorem readSlot_defined (s : Physical.Machine ctx) {d : Descriptor} (member : d ∈ s.table.banks)
    {i : Nat} (live : i < d.count) :
    let m := s.cells.shared ctx.backing ctx.bankBytes s.table.arena
    readSlot m ctx.backing d i = some (slot m ctx.backing d i) := by
  intro m
  obtain ⟨_,_,_,endSlot⟩ := slot_backed s.valid s.fits s.bound member
    (Nat.le_trans (Nat.le_of_lt live) (s.valid.1 d member).1.2.1)
  change slotStart d i + d.shape.stride ≤ ctx.bankBytes at endSlot
  by_cases fixed : d.shape.stride = d.shape.width
  · simp [readSlot,slot,fixed]
  have stride : d.shape.stride = d.shape.width + 2 := by
    cases v : d.shape.isVariable <;> simp [Shape.stride,v] at fixed ⊢
  have byte (j : Nat) (small : j < 2) :
      let p := (ctx.backing.origin.add (slotStart d i)).add j
      m.load (some p) = some (m.byte p) := by
    intro p
    have ok : p.offset < m.capacity p.block := by
      simp only [p,m,Pointer.add,File.shared,if_true]
      omega
    simp [Memory.load,guard,ok]
  simp only [readSlot,slot,fixed,↓reduceIte,codec_eq]
  rw [byte _ (by decide),byte _ (by decide)]
  rfl

/-- A bad id or age rejects before touching the arena. -/
def checkedPeek (s : Physical.Machine ctx) (id age : Nat) : Option (Option Bytes) := do
  let some d := s.table.banks[id]? | return none
  if age ≥ d.count then return none
  let m := s.cells.shared ctx.backing ctx.bankBytes s.table.arena
  let part ← readSlot m ctx.backing d (ring.peek.eval d.count age)
  return some (← (bankSpan ctx.backing part).read m)

theorem peek_defined (s : Physical.Machine ctx) (id age : Nat) :
    checkedPeek s id age = some (((Physical.peek id age).run s).map Prod.fst) := by
  simp only [Physical.peek,File.peek,File.peekSpan,checkedPeek]
  cases selected : s.table.banks[id]? with
  | none => rfl
  | some d =>
    by_cases live : age < d.count
    · have member := List.mem_of_getElem? selected
      have ok := (slot_span (b := ctx.backing) s.cells s.valid s.fits s.bound member (peek_live live)).2.1
      simp only [Nat.not_le_of_gt live,↓reduceIte,readSlot_defined s member (peek_live live),
        guard,live,bind,Option.bind_some,pure,CellWrite.Span.read_eq ok]
      rfl
    · simp [guard,live,Nat.le_of_not_gt live,failure]

/-- Load a physical operand, including the concrete digest cache when
the operand refers to a row. Owned buffers are already values. -/
def checkedValue (s : Physical.Machine ctx) : ValueInput → Option Bytes
  | .buffer v => some v
  | .pointer p n =>
    (CellWrite.Span.mk (some p) n).read (s.cells.shared ctx.backing ctx.bankBytes s.table.arena)
  | .digest c i =>
    (digestSpan i).read ((s.cells.argument c.image).shared ctx.backing ctx.bankBytes s.table.arena)

theorem value_defined (s : Physical.Machine ctx) {x : ValueInput} (live : s.live x) :
    checkedValue s x = some (s.value x) := by
  cases x with
  | buffer v => rfl
  | pointer p n => exact CellWrite.Span.read_eq (ValueInput.pointer_valid s.fits s.bound live).1
  | digest c i =>
    obtain ⟨ok,bytes⟩ := s.cells.digest_row ctx.backing ctx.bankBytes s.table.arena c i
    exact (CellWrite.Span.read_eq ok).trans (congrArg some bytes)

theorem register_defined (s : Physical.Machine ctx) (r : Register) :
    (s.cells.input r).bind (checkedValue s) = some (s.cells.view r) := by
  rw [s.cells.input_eq,Option.bind_some,
    value_defined s (s.cells.input_names ctx.backing ctx.bankBytes s.table r (s.cells.input_eq r))]
  have read := s.cells.input_bytes ctx.backing ctx.bankBytes s.table r
  rw [s.cells.input_eq,Option.map_some] at read
  exact read

end ResidentRegisters
end RegScript.CSource
