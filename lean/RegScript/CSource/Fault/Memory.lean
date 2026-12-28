import RegScript.CSource.Physical.ReadDefined

namespace RegScript.CSource.Fault
open CellWrite (Pointer readBytes)

/-- Block numbers identify allocation lifetimes. The object supplying
the pointer fixes the array identity and its half-open byte interval. -/
structure Address where
  ptr : Pointer
  first : Nat
  limit : Nat
  arrayId : Nat := 0
  deriving DecidableEq

abbrev Ptr := Option Address

structure Memory where
  live : Nat → Bool
  capacity : Nat → Nat
  base : Nat → Nat
  byte : Pointer → UInt8
  initialized : Pointer → Bool
  writable : Pointer → Bool
  heap : Nat → Bool := fun _ => false

namespace Memory
variable (m : Memory)

/-- A pointer may be formed at the end of the array. A positive
access must fit entirely before that boundary. -/
def valid : Ptr → Bool
  | none => false
  | some a => m.live a.ptr.block && decide (a.first ≤ a.ptr.offset ∧
      a.ptr.offset ≤ a.limit ∧ a.limit ≤ m.capacity a.ptr.block)

def range (p : Ptr) (n align : Nat) : Bool :=
  match p with
  | none => false
  | some a => m.valid p && decide (a.ptr.offset + n ≤ a.limit ∧ 0 < align ∧
      (m.base a.ptr.block + a.ptr.offset) % align = 0)

private def every (f : Pointer → Bool) (p : Ptr) (n : Nat) : Bool :=
  match p with
  | none => false
  | some a => (List.range n).all fun i => f (a.ptr.add i)

def readable (p : Ptr) (n align : Nat) := m.range p n align && every m.initialized p n
def canWrite (p : Ptr) (n align : Nat) := m.range p n align && every m.writable p n

theorem range_iff (a : Address) (n align : Nat) :
    m.range (some a) n align ↔ m.live a.ptr.block ∧ a.first ≤ a.ptr.offset ∧
      a.ptr.offset + n ≤ a.limit ∧ a.limit ≤ m.capacity a.ptr.block ∧
      0 < align ∧ (m.base a.ptr.block + a.ptr.offset) % align = 0 := by
  simp [range,valid]
  grind

theorem readable_iff (a : Address) (n align : Nat) :
    m.readable (some a) n align ↔ m.range (some a) n align ∧
      ∀ i < n, m.initialized (a.ptr.add i) := by
  simp [readable,every,List.all_eq_true]

theorem canWrite_iff (a : Address) (n align : Nat) :
    m.canWrite (some a) n align ↔ m.range (some a) n align ∧
      ∀ i < n, m.writable (a.ptr.add i) := by
  simp [canWrite,every,List.all_eq_true]

/-- Byte displacement is signed. Check both endpoints before converting
the result to a natural offset, including for a zero displacement. -/
def offset (p : Ptr) (delta : Int) : Option Address := do
  let a ← p
  guard (m.valid p)
  let pos := (a.ptr.offset : Int) + delta
  guard (a.first ≤ pos ∧ pos ≤ a.limit)
  return {a with ptr := {a.ptr with offset := pos.toNat}}

theorem offset_iff (a : Address) (delta : Int) :
    (m.offset (some a) delta).isSome ↔ m.valid (some a) ∧
      (a.first : Int) ≤ a.ptr.offset + delta ∧ (a.ptr.offset : Int) + delta ≤ a.limit := by
  simp only [offset,Option.isSome_iff_exists,bind,Option.bind_eq_some_iff,Option.some.injEq]
  simp [guard]

theorem offset_valid {a q : Address} {delta : Int} (ok : m.offset (some a) delta = some q) :
    m.valid (some q) ∧ q.ptr.block = a.ptr.block ∧ q.arrayId = a.arrayId ∧
      q.first = a.first ∧ q.limit = a.limit ∧ (q.ptr.offset : Int) = a.ptr.offset + delta := by
  obtain ⟨before,lo,hi⟩ := (m.offset_iff a delta).mp (by rw [ok]; rfl)
  simp [offset,guard,before,lo,hi] at ok
  subst q
  simp [valid] at before ⊢
  grind

/-- Both positions must be element boundaries in the same array.
The result is measured in elements and must fit signed ptrdiff_t. -/
def difference (p q : Ptr) (stride bits : Nat) : Option Int := do
  let a ← p
  let b ← q
  guard (m.valid p && m.valid q)
  guard (a.ptr.block = b.ptr.block ∧ a.arrayId = b.arrayId ∧ a.first = b.first ∧ a.limit = b.limit)
  guard (0 < stride ∧ 0 < bits ∧ (a.ptr.offset - a.first) % stride = 0 ∧
    (b.ptr.offset - b.first) % stride = 0)
  let d := ((a.ptr.offset : Int) - b.ptr.offset) / stride
  let bound : Int := 2^(bits-1)
  guard (-bound ≤ d ∧ d < bound)
  return d

theorem difference_iff (a b : Address) (stride bits : Nat) :
    let d := ((a.ptr.offset : Int) - b.ptr.offset) / stride
    let bound : Int := 2^(bits-1)
    (m.difference (some a) (some b) stride bits).isSome ↔
      m.valid (some a) ∧ m.valid (some b) ∧ a.ptr.block = b.ptr.block ∧
      a.arrayId = b.arrayId ∧ a.first = b.first ∧ a.limit = b.limit ∧
      0 < stride ∧ 0 < bits ∧ (a.ptr.offset - a.first) % stride = 0 ∧
      (b.ptr.offset - b.first) % stride = 0 ∧ -bound ≤ d ∧ d < bound := by
  simp only [difference,Option.isSome_iff_exists,bind,Option.bind_eq_some_iff,Option.some.injEq]
  simp [guard,and_assoc]

/-- A successful write initializes exactly the destination range.
The supplied function always reads from the pre-write memory. -/
private def write (dst : Pointer) (n : Nat) (value : Nat → UInt8) : Memory :=
  let inside (p : Pointer) := decide (p.block = dst.block ∧ dst.offset ≤ p.offset ∧
    p.offset < dst.offset + n)
  {m with
    byte := fun p => if inside p then value (p.offset - dst.offset) else m.byte p
    initialized := fun p => inside p || m.initialized p}

/-- An inlined zero-byte operation performs no pointer access. -/
def load (p : Ptr) (n align : Nat) : Option Bytes := do
  if n = 0 then return []
  let a ← p
  guard (m.readable p n align)
  return readBytes m.byte a.ptr n

def store (p : Ptr) (bytes : Bytes) (align : Nat) : Option Memory := do
  if bytes.isEmpty then return m
  let a ← p
  guard (m.canWrite p bytes.length align)
  return m.write a.ptr bytes.length (fun i => bytes[i]?.getD 0)

theorem load_iff (p : Ptr) (n align : Nat) :
    (m.load p n align).isSome ↔ n = 0 ∨ m.readable p n align := by
  cases n with
  | zero => simp [load]
  | succ n =>
    cases p with
    | none => simp [load,readable,range]
    | some a => cases h : m.readable (some a) (n+1) align <;> simp [load,guard,h,failure]

theorem store_iff (p : Ptr) (bytes : Bytes) (align : Nat) :
    (m.store p bytes align).isSome ↔ bytes = [] ∨ m.canWrite p bytes.length align := by
  cases bytes with
  | nil => simp [store]
  | cons b bs =>
    cases p with
    | none => simp [store,canWrite,range]
    | some a => cases h : m.canWrite (some a) (bs.length+1) align <;> simp [store,guard,h,failure]

theorem store_load {p : Ptr} {v : Bytes} {align : Nat} {out : Memory}
    (saved : m.store p v align = some out) : out.load p v.length align = some v := by
  by_cases empty : v = []
  · subst v; rfl
  have ok := ((m.store_iff p v align).mp (by rw [saved]; rfl)).resolve_left empty
  cases p with
  | none => simp [canWrite,range] at ok
  | some a =>
    simp [store,empty,guard,ok] at saved
    subst out
    let t := m.write a.ptr v.length (fun i => v[i]?.getD 0)
    have ready : t.readable (some a) v.length align := by
      apply (t.readable_iff ..).mpr
      refine ⟨((m.canWrite_iff ..).mp ok).1,?_⟩
      intro i lt
      simp [t,write,Pointer.add,lt]
    change t.load _ _ _ = _
    simp only [load,List.length_eq_zero_iff,empty,guard,ready,↓reduceIte,pure,bind,
      Option.bind_some,Option.some.injEq]
    apply List.ext_getElem
    · simp [readBytes]
    · intro i _ lt
      simp [readBytes,t,write,Pointer.add,lt]

/-- Library calls require valid pointer arguments even at zero length.
The verifier's byte copies require initialized source bytes. -/
def memmove (dst src : Ptr) (n : Nat) : Option Memory := do
  let d ← dst
  let s ← src
  guard (m.canWrite dst n 1 && m.readable src n 1)
  return m.write d.ptr n (fun i => m.byte (s.ptr.add i))

def memcpy (dst src : Ptr) (n : Nat) : Option Memory := do
  let d ← dst
  let s ← src
  guard (d.ptr.block ≠ s.ptr.block ∨ d.ptr.offset + n ≤ s.ptr.offset ∨
    s.ptr.offset + n ≤ d.ptr.offset)
  m.memmove dst src n

def memset (dst : Ptr) (byte : UInt8) (n : Nat) : Option Memory := do
  let d ← dst
  guard (m.canWrite dst n 1)
  return m.write d.ptr n (fun _ => byte)

def memcmp (p q : Ptr) (n : Nat) : Option Ordering := do
  let a ← p
  let b ← q
  guard (m.readable p n 1 && m.readable q n 1)
  return compare (readBytes m.byte a.ptr n) (readBytes m.byte b.ptr n)

theorem null_zero (p : Ptr) (align : Nat) :
    m.load none 0 align = some [] ∧ m.store none [] align = some m ∧
    m.memmove none p 0 = none ∧ m.memcpy none p 0 = none ∧
    m.memset none 0 0 = none ∧ m.memcmp none p 0 = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem memmove_iff (d s : Address) (n : Nat) :
    (m.memmove (some d) (some s) n).isSome ↔
      m.canWrite (some d) n 1 ∧ m.readable (some s) n 1 := by
  simp only [memmove,Option.isSome_iff_exists,bind,Option.bind_eq_some_iff,Option.some.injEq]
  simp [guard]

theorem memcpy_iff (d s : Address) (n : Nat) :
    (m.memcpy (some d) (some s) n).isSome ↔ CellWrite.Apart d.ptr n s.ptr n ∧
      m.canWrite (some d) n 1 ∧ m.readable (some s) n 1 := by
  simp only [memcpy,memmove,Option.isSome_iff_exists,bind,Option.bind_eq_some_iff,Option.some.injEq]
  simp [guard,CellWrite.Apart]
  grind

theorem memset_iff (d : Address) (b : UInt8) (n : Nat) :
    (m.memset (some d) b n).isSome ↔ m.canWrite (some d) n 1 := by
  simp only [memset,Option.isSome_iff_exists,bind,Option.bind_eq_some_iff,Option.some.injEq]
  simp [guard]

theorem memcmp_iff (a b : Address) (n : Nat) :
    (m.memcmp (some a) (some b) n).isSome ↔
      m.readable (some a) n 1 ∧ m.readable (some b) n 1 := by
  simp only [memcmp,Option.isSome_iff_exists,bind,Option.bind_eq_some_iff,Option.some.injEq]
  simp [guard]

/-- The old source supplies every byte even where the ranges overlap. -/
theorem memmove_bytes {d s : Address} {n : Nat} {out : Memory}
    (ok : m.memmove (some d) (some s) n = some out) :
    out.byte = CellWrite.memmove m.byte d.ptr s.ptr n ∧
      ∀ i < n, out.initialized (d.ptr.add i) := by
  simp only [memmove,bind,Option.bind_some,guard] at ok
  split at ok
  · cases ok
    constructor
    · funext p
      simp [write,CellWrite.memmove]
    · intro i lt
      simp [write,Pointer.add,lt]
  · cases ok

theorem memcpy_overlap (d s : Address) (n : Nat) (overlap : ¬ CellWrite.Apart d.ptr n s.ptr n) :
    m.memcpy (some d) (some s) n = none := by
  unfold CellWrite.Apart at overlap
  simp [memcpy,guard,overlap,failure]

theorem end_load (a : Address) (align : Nat) (past : a.ptr.offset = a.limit) :
    m.load (some a) 1 align = none := by
  simp [load,readable,range,past,guard,failure]
  omega

theorem uninitialized_load (a : Address) (n align i : Nat) (inside : i < n)
    (unset : m.initialized (a.ptr.add i) = false) : m.load (some a) n align = none := by
  cases h : m.load (some a) n align with
  | none => rfl
  | some _ =>
    have ok := (m.load_iff _ _ _).mp (by rw [h]; rfl)
    have read := ((m.readable_iff ..).mp (ok.resolve_left (by omega))).2 i inside
    simp [unset] at read

theorem readonly_store (a : Address) (v : Bytes) (align i : Nat) (inside : i < v.length)
    (denied : m.writable (a.ptr.add i) = false) : m.store (some a) v align = none := by
  cases h : m.store (some a) v align with
  | none => rfl
  | some _ =>
    have ok := (m.store_iff _ _ _).mp (by rw [h]; rfl)
    have write := ((m.canWrite_iff ..).mp (ok.resolve_left (by grind))).2 i inside
    simp [denied] at write

/-- Only a currently live heap allocation returned at its base may
be released. The lifetime ends for every pointer sharing its block. -/
def free (p : Ptr) : Option Memory := do
  let some a := p | return m
  guard (m.valid p && m.heap a.ptr.block)
  guard (a.ptr.offset = 0 ∧ a.limit = m.capacity a.ptr.block ∧ a.arrayId = 0)
  return {m with live := fun block => block != a.ptr.block && m.live block}

theorem free_iff (a : Address) :
    (m.free (some a)).isSome ↔ m.valid (some a) ∧ m.heap a.ptr.block ∧
      a.ptr.offset = 0 ∧ a.limit = m.capacity a.ptr.block ∧ a.arrayId = 0 := by
  simp only [free,Option.isSome_iff_exists,bind,Option.bind_eq_some_iff]
  simp [guard,and_assoc]

theorem freed_invalid {a q : Address} {out : Memory} (h : m.free (some a) = some out)
    (same : q.ptr.block = a.ptr.block) : out.valid (some q) = false := by
  simp only [free,guard,bind] at h
  split at h
  · simp only [pure,Option.bind_some] at h
    split at h
    · cases h
      simp [valid,same]
    · cases h
  · cases h

/-- Embed the existing byte allocation model with every byte initialized.
The bridge is limited to byte accesses, for which alignment is one. -/
def ofCells (cells : CellWrite.Memory σ) : Memory where
  live := fun _ => true
  capacity := cells.capacity
  base := fun _ => 0
  byte := cells.byte
  initialized := fun _ => true
  writable := fun _ => true

theorem load_cell (cells : CellWrite.Memory σ) (p : Option Pointer) :
    (ofCells cells).load (p.map fun q => ⟨q,0,cells.capacity q.block,0⟩) 1 1 =
      (cells.load p).map (fun b => [b]) := by
  cases p with
  | none => rfl
  | some q =>
    by_cases inside : q.offset < cells.capacity q.block
    · simp [ofCells,load,readable,range,valid,every,guard,CellWrite.Memory.load,
        inside,Nat.le_of_lt inside,show q.offset+1 ≤ cells.capacity q.block from inside,
        readBytes,List.range_succ,Pointer.add,Nat.mod_one]
    · simp [ofCells,load,readable,range,valid,every,guard,CellWrite.Memory.load,
        inside,show ¬q.offset+1 ≤ cells.capacity q.block from inside,failure]

end Memory
end RegScript.CSource.Fault
