import RegScript.CSourceFrontend
import RegScript.NativeStore

namespace RegScript.CSource.CellWrite

/-- A byte pointer identifies an allocation and an offset inside it. Length words
are a separate typed array, disjoint from all byte payloads and borrowed spans. -/
structure Pointer where
  block : Nat
  offset : Nat
  deriving DecidableEq

def Pointer.add (p : Pointer) (n : Nat) : Pointer := {p with offset := p.offset + n}

structure Span where
  data : Option Pointer
  len : Nat

structure Memory (σ : Type) where
  capacity : Nat → Nat
  byte : Pointer → UInt8
  length : Nat → UInt16
  provider : σ

def Span.valid (v : Span) (m : Memory σ) : Prop :=
  match v.data with
  | none => v.len = 0
  | some p => p.offset + v.len ≤ m.capacity p.block

def readBytes (mem : Pointer → UInt8) (p : Pointer) (n : Nat) : Bytes :=
  (List.range n).map fun i => mem (p.add i)

def Span.bytes (v : Span) (m : Memory σ) : Bytes :=
  match v.data with
  | some p => readBytes m.byte p v.len
  | none => []

/-- C memmove copies as though through a temporary array. Each source load uses
the old memory, including when the source and destination ranges intersect. -/
def memmove (mem : Pointer → UInt8) (dst src : Pointer) (len : Nat) : Pointer → UInt8 :=
  fun p => if p.block = dst.block ∧ dst.offset ≤ p.offset ∧ p.offset < dst.offset + len then
      mem (src.add (p.offset - dst.offset))
    else mem p

def Apart (a : Pointer) (n : Nat) (b : Pointer) (k : Nat) : Prop :=
  a.block ≠ b.block ∨ a.offset + n ≤ b.offset ∨ b.offset + k ≤ a.offset

theorem memmove_read (mem : Pointer → UInt8) (dst src : Pointer) (n : Nat) :
    readBytes (memmove mem dst src n) dst n = readBytes mem src n := by
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  simp [memmove, Pointer.add, lt]

theorem memmove_apart (mem : Pointer → UInt8) (dst src atPtr : Pointer) (n k : Nat)
    (away : Apart dst n atPtr k) :
    readBytes (memmove mem dst src n) atPtr k = readBytes mem atPtr k := by
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  simp only [memmove, Pointer.add]
  apply if_neg
  unfold Apart at away
  omega

structure Layout where
  payload : Pointer
  width : Nat
  residentSlots : Nat
  overflow : Nat → Pointer

private structure Resident (source : String) where
  regs : Nat
  source_eq : source = "static _Bool cell_is_resident(const RsWorkspace *w, unsigned int slot) {\n    return slot < RS_REGISTERS || slot < w->resident_slots;\n}"
  enum_eq : regs = cEnumValue! "RS_REGISTERS"

private def residentBody : Resident (cMemoryFunction! "cell_is_resident") := ⟨15, rfl, rfl⟩

def Layout.resident (l : Layout) (i : Nat) : Prop := i < residentBody.regs ∨ i < l.residentSlots

instance (l : Layout) (i : Nat) : Decidable (l.resident i) := inferInstanceAs (Decidable (_ ∨ _))

/-- slot and cell_width are unsigned int. On the supported ABI their product is
32-bit unsigned arithmetic, even though the following pointer addition is wider. -/
def Layout.inlinePtr (l : Layout) (slot : Nat) : Pointer :=
  l.payload.add ((slot * l.width) % 2^32)

def Layout.ptr (l : Layout) (i : Nat) : Pointer :=
  if l.resident i then l.inlinePtr i else l.overflow (i - l.residentSlots)

def slotCount : Nat := cEnumValue! "RS_REGISTERS" + cEnumValue! "RS_STACK_LIMIT"

/-- Distinct resident slots have disjoint byte intervals, even when adjacent.
The offset product cannot wrap at the workspace's supported widths. -/
theorem Layout.resident_apart {l : Layout} {i j : Nat} (ri : l.resident i) (rj : l.resident j)
    (bi : i < slotCount) (bj : j < slotCount) (width : l.width ≤ 520) (different : i ≠ j) :
    Apart (l.ptr i) l.width (l.ptr j) l.width := by
  have bound (k : Nat) (hk : k < slotCount) : k * l.width < 2 ^ 32 := by
    have a : k ≤ 1015 := Nat.le_of_lt hk
    have b := Nat.mul_le_mul a width
    omega
  simp only [Layout.ptr, ri, rj, ↓reduceIte, Layout.inlinePtr, Pointer.add, Apart,
    Nat.mod_eq_of_lt (bound i bi), Nat.mod_eq_of_lt (bound j bj)]
  rcases Nat.lt_or_gt_of_ne different with lt | gt
  · right; left
    have h := Nat.mul_le_mul_right l.width (show i + 1 ≤ j by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  · right; right
    have h := Nat.mul_le_mul_right l.width (show j + 1 ≤ i by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega

/-- The callbacks can allocate, write handle bytes, change backend state and
fail. The poststate on failure is observable, just as it is in C. -/
structure Providers (σ : Type) where
  overflow : Memory σ → Nat → Option Pointer × Memory σ
  store : Memory σ → Pointer → Span → Bool × Memory σ

private inductive CopyCall where | libc | fortified

private def CopyCall.render : CopyCall → String
  | .libc => "memmove(data, value.data, value.len);"
  | .fortified => "__builtin___memmove_chk(data, value.data, value.len, __builtin_object_size(data, 0));"

private inductive Op where
  | address | transfer (copy : CopyCall) | setLength | ret (success : Bool)

private def Op.render : Op → List String
  | .address => ["    if (cell_is_resident(w, slot)) {",
    "        data = w->payload + slot * w->cell_width;", "    } else {",
    "        data = rs_overflow_data(w, slot - w->resident_slots);",
    "        if (!data)", "            return 0;", "    }"]
  | .transfer copy => ["    if (value.len > w->cell_width) {",
    "        if (!w->external->store(m, data, value))", "            return 0;",
    "    } else if (value.len) {", "        " ++ copy.render, "    }"]
  | .setLength => ["    w->length[slot] = (uint16_t)value.len;"]
  | .ret success => ["    return " ++ (if success then "1;" else "0;")]

private def render (ops : List Op) :=
  String.intercalate "\n" (["static _Bool write_cell(Machine *m, unsigned int slot, RsSpan value) {",
    "    RsWorkspace *w = m->w;", "    uint8_t *data;"] ++ ops.flatMap Op.render ++ ["}"])

private structure Body (source : String) where
  ops : List Op
  source_eq : source = render ops

private def imported : Body (cMemoryFunction! "write_cell") := by
  first
  | exact ⟨[.address, .transfer .libc, .setLength, .ret true], by decide +kernel⟩
  | exact ⟨[.address, .transfer .fortified, .setLength, .ret true], by decide +kernel⟩

def Memory.setLength (m : Memory σ) (slot n : Nat) : Memory σ :=
  {m with length := fun j => if j = slot then n.toUInt16 else m.length j}

/-- Outside a live byte allocation the C copy has no defined result. Inside
it libc memmove and the fortified spelling have the same snapshot semantics. -/
private def copyInline (m : Memory σ) (dst : Pointer) (v : Span) : Option (Memory σ) :=
  if v.len = 0 then some m else do
    let src ← v.data
    guard (dst.offset + v.len ≤ m.capacity dst.block ∧ src.offset + v.len ≤ m.capacity src.block)
    return {m with byte := memmove m.byte dst src v.len}

private def run (p : Providers σ) (l : Layout) (slot : Nat) (v : Span) :
    List Op → Memory σ → Option Pointer → Option (Bool × Memory σ)
  | [], _, _ => none
  | .address :: tail, m, _ =>
    if l.resident slot then run p l slot v tail m (some (l.inlinePtr slot))
    else match p.overflow m (slot - l.residentSlots) with
      | (none, m') => some (false, m')
      | (some dst, m') => run p l slot v tail m' (some dst)
  | .transfer _ :: tail, m, addr => do
    let dst ← addr
    if v.len > l.width then
      let (ok, m') := p.store m dst v
      if ok then run p l slot v tail m' addr else some (false, m')
    else
      let m' ← copyInline m dst v
      run p l slot v tail m' addr
  | .setLength :: tail, m, addr => do
    guard (slot < slotCount)
    run p l slot v tail (m.setLength slot v.len) addr
  | .ret ok :: _, m, _ => some (ok, m)

/-- Execute the syntax checked against the complete production write_cell. -/
def call (p : Providers σ) (l : Layout) (m : Memory σ) (slot : Nat) (v : Span) :=
  run p l slot v imported.ops m none

abbrev Decoder (σ : Type) := σ → Bytes → Nat → Bytes

/-- Oversized logical values are represented by an inline handle. The ordinary
memory backend only observes the first branch for valid live cells. -/
def slotValue (decode : Decoder σ) (l : Layout) (m : Memory σ) (j : Nat) : Bytes :=
  let n := (m.length j).toNat
  if n ≤ l.width then readBytes m.byte (l.ptr j) n
  else decode m.provider (readBytes m.byte (l.ptr j) l.width) n

private theorem no_trunc {n : Nat} (h : n < 65536) : n.toUInt16.toNat = n :=
  Nat.mod_eq_of_lt h

/-- Exact byte and length state after a successful inline write. The source is
read from the input memory. A zero-length write changes only the length. -/
def inlineWrite (m : Memory σ) (dst : Pointer) (slot : Nat) (v : Span) : Memory σ :=
  let copied := match v.data with
    | some src => {m with byte := memmove m.byte dst src v.len}
    | none => m
  copied.setLength slot v.len

private theorem memmove_zero (mem : Pointer → UInt8) (dst src : Pointer) :
    memmove mem dst src 0 = mem := by
  funext p
  unfold memmove
  split <;> first | rfl | omega

private theorem copyInline_spec {l : Layout} {slot : Nat} {m : Memory σ} {v : Span}
    (valid : v.valid m) (short : v.len ≤ l.width) (word : v.len < 65536)
    (backing : (l.ptr slot).offset + v.len ≤ m.capacity (l.ptr slot).block)
    (decode : Decoder σ) :
    ∃ copied, copyInline m (l.ptr slot) v = some copied ∧
      copied.setLength slot v.len = inlineWrite m (l.ptr slot) slot v ∧
      ∀ j, (j ≠ slot → Apart (l.ptr slot) l.width (l.ptr j) l.width) →
        slotValue decode l (copied.setLength slot v.len) j =
          if j = slot then v.bytes m else slotValue decode l m j := by
  by_cases empty : v.len = 0
  · refine ⟨m, by simp [copyInline, empty], ?_, ?_⟩
    · cases ptr : v.data <;> simp [inlineWrite, ptr, empty, memmove_zero]
    intro j _
    by_cases hit : j = slot
    · subst j
      cases ptr : v.data <;> simp [slotValue, Memory.setLength, Span.bytes, readBytes, ptr, empty]
    · simp [slotValue, Memory.setLength, hit]
  · cases ptr : v.data with
    | none => simp [Span.valid, ptr, empty] at valid
    | some src =>
      have fits : src.offset + v.len ≤ m.capacity src.block := by simpa [Span.valid, ptr] using valid
      let copied := {m with byte := memmove m.byte (l.ptr slot) src v.len}
      refine ⟨copied, by simp [copyInline, copied, empty, ptr, backing, fits, guard], by simp [inlineWrite, ptr, copied], ?_⟩
      intro j apart
      by_cases hit : j = slot
      · subst j
        simpa [slotValue, Memory.setLength, no_trunc word, short, Span.bytes, ptr, copied]
          using memmove_read m.byte (l.ptr slot) src v.len
      · have stable (n : Nat) (hn : n ≤ l.width) :
            readBytes copied.byte (l.ptr j) n = readBytes m.byte (l.ptr j) n := by
          apply memmove_apart
          have h := apart hit
          unfold Apart at *
          omega
        simp only [slotValue, Memory.setLength, if_neg hit]
        split
        · exact stable _ ‹_›
        · rw [stable l.width (Nat.le_refl _)]

/-- On the ordinary resident path neither provider is consulted. The destination
holds the entire previous source span and every disjoint live slot retains its
value, including a slot holding an external handle. -/
theorem resident_replaces (p : Providers σ) (decode : Decoder σ) (l : Layout)
    (m : Memory σ) (slot : Nat) (v : Span) (resident : l.resident slot)
    (bounded : slot < slotCount) (valid : v.valid m) (short : v.len ≤ l.width)
    (word : v.len < 65536)
    (backing : (l.ptr slot).offset + v.len ≤ m.capacity (l.ptr slot).block) :
    let next := inlineWrite m (l.ptr slot) slot v
    call p l m slot v = some (true, next) ∧
      ∀ j, (j ≠ slot → Apart (l.ptr slot) l.width (l.ptr j) l.width) →
        slotValue decode l next j = if j = slot then v.bytes m else slotValue decode l m j := by
  obtain ⟨copied, copied_eq, state, values⟩ := copyInline_spec valid short word backing decode
  dsimp only
  rw [← state]
  refine ⟨?_, values⟩
  rw [Layout.ptr, if_pos resident] at copied_eq
  simp [call, imported, run, resident, Nat.not_lt_of_ge short, copied_eq, bounded, guard]

/-- Resident addresses are computed directly, overflow addresses and any state
changes made during allocation come from rs_overflow_data. -/
def locate (p : Providers σ) (l : Layout) (m : Memory σ) (slot : Nat) :
    Option Pointer × Memory σ :=
  if l.resident slot then (some (l.inlinePtr slot), m) else p.overflow m (slot - l.residentSlots)

/-- Both C failure paths retain the callback's complete poststate. The final
length assignment runs only after the transfer succeeds. -/
theorem call_eq (p : Providers σ) (l : Layout) (m : Memory σ) (slot : Nat) (v : Span)
    (bounded : slot < slotCount) :
    call p l m slot v =
      match locate p l m slot with
      | (none, m') => some (false, m')
      | (some dst, m') =>
        if v.len > l.width then
          let (ok, stored) := p.store m' dst v
          some (ok, if ok then stored.setLength slot v.len else stored)
        else (copyInline m' dst v).map fun copied => (true, copied.setLength slot v.len) := by
  by_cases res : l.resident slot
  · simp only [call, imported, run, locate, res, ↓reduceIte]
    by_cases long : v.len > l.width
    · cases st : p.store m (l.inlinePtr slot) v with
      | mk ok stored => cases ok <;> simp [st, long, bounded, guard]
    · cases cp : copyInline m (l.inlinePtr slot) v <;> simp [long, cp, bounded, guard]
  · cases ov : p.overflow m (slot - l.residentSlots) with
    | mk a resolved =>
      cases a with
      | none => simp [call, imported, run, locate, res, ov]
      | some dst =>
        simp only [call, imported, run, locate, res, ↓reduceIte, ov]
        by_cases long : v.len > l.width
        · cases st : p.store resolved dst v with
          | mk ok stored => cases ok <;> simp [st, long, bounded, guard]
        · cases cp : copyInline resolved dst v <;> simp [long, cp, bounded, guard]

/-- The allocator returns the correct backing address and preserves both the
borrowed input and every other observed slot. It can grow its bookkeeping. -/
structure Located (live : Nat → Prop) (decode : Decoder σ) (l : Layout) (p : Providers σ)
    (slot : Nat) (v : Span) (before resolved : Memory σ) : Prop where
  result : locate p l before slot = (some (l.ptr slot), resolved)
  source : v.bytes resolved = v.bytes before
  frame : ∀ j, live j → j ≠ slot → slotValue decode l resolved j = slotValue decode l before j

/-- A successful external store installs a decodable handle and preserves the
other observed cells. No condition on the old destination length is needed. -/
structure Stored (live : Nat → Prop) (decode : Decoder σ) (l : Layout) (p : Providers σ)
    (slot : Nat) (v : Span) (before stored : Memory σ) : Prop where
  result : p.store before (l.ptr slot) v = (true, stored)
  handle : decode stored.provider (readBytes stored.byte (l.ptr slot) l.width) v.len = v.bytes before
  frame : ∀ j, live j → j ≠ slot → slotValue decode l stored j = slotValue decode l before j

/-- Callback contracts compose with the source-derived transfer and word write.
Only oversized values need the external store contract. -/
theorem located_replaces {live : Nat → Prop} {decode : Decoder σ} {l : Layout} {p : Providers σ}
    {slot : Nat} {v : Span} {m resolved : Memory σ}
    (located : Located live decode l p slot v m resolved) (bounded : slot < slotCount)
    (word : v.len < 65536) (valid : v.valid resolved)
    (backing : (l.ptr slot).offset + min v.len l.width ≤ resolved.capacity (l.ptr slot).block)
    (external : v.len > l.width → ∃ stored, Stored live decode l p slot v resolved stored) :
    ∃ next, call p l m slot v = some (true, next) ∧
      (next.length slot).toNat = v.len ∧
      ∀ j, (j ≠ slot → live j ∧ Apart (l.ptr slot) l.width (l.ptr j) l.width) →
        slotValue decode l next j = if j = slot then v.bytes m else slotValue decode l m j := by
  rw [call_eq _ _ _ _ _ bounded, located.result]
  by_cases long : v.len > l.width
  · obtain ⟨stored, post⟩ := external long
    refine ⟨stored.setLength slot v.len, by simp [long, post.result], by
      simp [Memory.setLength, no_trunc word], ?_⟩
    intro j observed
    by_cases eq : j = slot
    · subst j
      simpa [slotValue, Memory.setLength, no_trunc word, Nat.not_le.mpr long]
        using post.handle.trans located.source
    · simpa [slotValue, Memory.setLength, eq] using (post.frame j (observed eq).1 eq).trans (located.frame j (observed eq).1 eq)
  · have short := Nat.le_of_not_gt long
    have fits := (Nat.min_eq_left short) ▸ backing
    obtain ⟨copied, cp, state, obs⟩ := copyInline_spec valid short word fits decode
    refine ⟨copied.setLength slot v.len, by simp [long, cp], by
      simp [Memory.setLength, no_trunc word], ?_⟩
    intro j away
    rw [obs j (fun ne => (away ne).2)]
    split
    · exact located.source
    · exact located.frame j (away ‹_›).1 ‹_›

/-- For a named register the physical slot projection gives precisely the
register file consumed by Native.Store.write and its VM refinement theorem. -/
theorem register_write (p : Providers σ) (decode : Decoder σ) (l : Layout)
    (m : Memory σ) (s : Native.Store) (r : Register) (v : Span)
    (registers : ∀ j : Register, slotValue decode l m j.val = s.registers j)
    (valid : v.valid m) (width : l.width ≤ 520) (short : v.len ≤ l.width)
    (backing : (l.ptr r.val).offset + v.len ≤ m.capacity (l.ptr r.val).block) :
    let next := inlineWrite m (l.ptr r.val) r.val v
    call p l m r.val v = some (true, next) ∧
      (s.write r.val (v.bytes m)).map Native.Store.registers =
        some (fun j : Register => slotValue decode l next j.val) := by
  have reg : r.val < 15 := r.isLt
  have res : l.resident r.val := Or.inl reg
  have slots : r.val < slotCount := by change r.val < 1015; omega
  have size := Nat.le_trans short width
  obtain ⟨callEq, obs⟩ := resident_replaces p decode l m r.val v res slots valid short (by omega) backing
  have byteCount : (v.bytes m).length = v.len := by
    cases pv : v.data with
    | none => simpa [Span.bytes, Span.valid, pv] using (show v.len = 0 by simpa [Span.valid, pv] using valid).symm
    | some ptr => simp [Span.bytes, pv, readBytes]
  refine ⟨callEq, ?_⟩
  simp [Native.Store.write, byteCount, size, guard, reg]
  funext j
  have jbound : j.val < slotCount := by change j.val < 1015; have := j.isLt; omega
  rw [obs j.val (fun ne => l.resident_apart res (Or.inl j.isLt) slots jbound width ne.symm),
    registers]

end RegScript.CSource.CellWrite
