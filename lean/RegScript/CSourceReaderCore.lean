import RegScript.CSource.Clang.Declarations
import RegScript.CSourceFrontend
import RegScript.CSource.Memory.CursorProof
import RegScript.Wire

namespace RegScript.CSource.Reader
open RestrictedC

theorem cursor_type : cStruct! "memory.c" "Reader" =
    [("bytes", "RsSpan"), ("pos", "size_t")] := rfl

theorem span_type : cStruct! "memory.c" "RsSpan" =
    [("data", "const uint8_t *"), ("len", "size_t")] := rfl

def importedTake := cTree! "memory.c" "rs_take" []
def importedByte := cTree! "memory.c" "rs_byte" []

theorem take_source : Cursor.read .span importedTake = some rsTake :=
  (Cursor.read_iff ..).mpr rfl

theorem byte_source : Cursor.read .byte importedByte = some rsByte :=
  (Cursor.read_iff ..).mpr rfl

theorem byte_iff (t : Tree) :
    Clang.read t = some CursorIR.byteCode ↔ Cursor.read .byte t = some rsByte :=
  CursorIR.read_iff (Clang.Helpers.memory_read _
    (List.getElem_mem (l := Clang.Helpers.memory) (n := 1) (by decide))) byte_source t

theorem span_iff (t : Tree) :
    Clang.read t = some CursorIR.spanCode ↔ Cursor.read .span t = some rsTake :=
  CursorIR.read_iff (Clang.Helpers.memory_read _
    (List.getElem_mem (l := Clang.Helpers.memory) (n := 0) (by decide))) take_source t

structure Live (r : Reader) (memory : Bytes) (sizeMax : Nat) : Prop where
  cursor : r.pos ≤ r.len
  fits : r.len ≤ sizeMax
  backing : r.data.getD 0 + r.len ≤ memory.length
  nullEmpty : r.data = none → r.len = 0

def unread (r : Reader) (memory : Bytes) : Bytes :=
  (memory.drop (r.data.getD 0 + r.pos)).take (r.len - r.pos)

private theorem take_result (n : Nat) (r : Reader) (out : Option Span) :
    (Clang.read importedTake).bind (CursorIR.span n r out) = some (runSpan n rsTake r out) := by
  rw [(span_iff _).mpr take_source,Option.bind_some,CursorIR.span_eq]

/-- An absent output denotes the null out pointer. A nonnull output borrows
the prefix with no copy, including a possible one-past pointer at length zero. -/
def take (n : Nat) (r : Reader) (out : Option Span) : Bool × Reader × Option Span :=
  ((Clang.read importedTake).bind (CursorIR.span n r out)).get (by rw [take_result]; rfl)

private theorem take_ops (n : Nat) (r : Reader) (out : Option Span) :
    take n r out = runSpan n rsTake r out :=
  Option.some.inj ((Option.some_get _).trans (take_result n r out))

def take? (n : Nat) (r : Reader) : Option Reader :=
  let (ok, next, _) := take n r none
  if ok then some next else none

/-- None is a read from a null or invalid address. An ordinary EOF returns
false without changing the reader or the output. -/
def load (memory : Bytes) (r : Reader) (out : UInt8) : Option (Bool × Reader × UInt8) :=
  (Clang.read importedByte).bind (CursorIR.byte memory r out)

theorem load_eq (memory : Bytes) (r : Reader) (out : UInt8) :
    load memory r out = runByte memory rsByte r out := by
  rw [load,(byte_iff _).mpr byte_source,Option.bind_some,CursorIR.byte_eq]

def byte? (memory : Bytes) (r : Reader) : Option (UInt8 × Reader) := do
  let (ok, next, b) ← load memory r 0
  if ok then some (b, next) else none

/-- Even before establishing the backing invariant, a successful byte
read has exactly one possible update to the reader. -/
theorem byte_next {memory : Bytes} {r next : Reader} {v : UInt8}
    (read : byte? memory r = some (v, next)) : next = r.skip 1 := by
  by_cases endOfInput : r.pos = r.len
  · simp [byte?, load_eq, runByte, rsByte, endOfInput] at read
  · simp [byte?, load_eq, runByte, rsByte, endOfInput, Option.bind_eq_some_iff] at read
    grind

theorem byte_eof (memory : Bytes) (r : Reader) (out : UInt8) (eof : r.pos = r.len) :
    load memory r out = some (false, r, out) := by
  simp [load_eq, runByte, rsByte, eof]

theorem unread_length {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax) :
    (r.unread memory).length = r.len - r.pos := by
  simp only [unread, List.length_take, List.length_drop]
  have := h.cursor
  have := h.backing
  omega

theorem unread_skip (r : Reader) (n : Nat) (memory : Bytes) :
    (r.skip n).unread memory = (r.unread memory).drop n := by
  simp [unread, skip, List.drop_take, List.drop_drop, Nat.add_assoc, Nat.sub_sub]

theorem skip_live {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax)
    {n : Nat} (fits : n ≤ r.len - r.pos) : (r.skip n).Live memory sizeMax :=
  ⟨by have := h.cursor; dsimp [skip]; omega, h.fits, h.backing, h.nullEmpty⟩

theorem take_eq (n : Nat) (r : Reader) (out : Option Span) :
    take n r out = if n ≤ r.len - r.pos then
      (true, r.skip n, out.map (fun _ => ⟨r.data.map (· + r.pos), n⟩))
    else (false, r, out) := by
  by_cases fits : n ≤ r.len - r.pos <;> simp [take_ops, runSpan, rsTake, fits, Nat.not_lt_of_ge]

theorem take_spec {r : Reader} {memory : Bytes} {sizeMax : Nat} (n : Nat) (h : r.Live memory sizeMax) :
    Option.Rel (fun next rest => next.Live memory sizeMax ∧ next.unread memory = rest)
      (take? n r) (if n ≤ (r.unread memory).length then some ((r.unread memory).drop n) else none) := by
  rw [unread_length h]
  by_cases fits : n ≤ r.len - r.pos
  · simp only [take?, take_eq, fits, ↓reduceIte]
    exact .some ⟨skip_live h fits, unread_skip r n memory⟩
  · simp [take?, take_eq, fits]

theorem byte_spec {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax) :
    Option.Rel (fun (v : UInt8 × Reader) (w : UInt8 × Bytes) =>
      v.1 = w.1 ∧ v.2.Live memory sizeMax ∧ v.2.unread memory = w.2)
      (byte? memory r) (match r.unread memory with | [] => none | b :: rest => some (b, rest)) := by
  have len := unread_length h
  cases xs : r.unread memory with
  | nil =>
    have e : r.pos = r.len := by rw [xs] at len; have := h.cursor; simp at len; omega
    simp [byte?, byte_eof _ _ _ e]
  | cons b rest =>
    have avail : 1 ≤ r.len - r.pos := by rw [xs] at len; simp at len; omega
    have ne : r.pos ≠ r.len := by omega
    cases atBase : r.data with
    | none => have := h.nullEmpty atBase; omega
    | some base =>
      have src := congrArg (fun l : Bytes => l[0]?) xs
      simp [unread, atBase, List.getElem?_take, List.getElem?_drop] at src
      have advance := unread_skip r 1 memory
      rw [xs] at advance
      simp only [List.drop_succ_cons, List.drop_zero] at advance
      simp only [byte?, load_eq, runByte, rsByte, ne, ↓reduceIte, atBase]
      simp [src, skip_live h avail, advance]

/-- The successful nonnull output of rs_take denotes exactly the requested
prefix, including the zero-byte read allowed on a null-backed empty span. -/
theorem borrowed_bytes {r : Reader} {memory : Bytes} {sizeMax n : Nat} (h : r.Live memory sizeMax)
    (fits : n ≤ r.len - r.pos) :
    (memory.drop ((r.data.map (· + r.pos)).getD 0)).take n = (r.unread memory).take n := by
  cases ptr : r.data with
  | none =>
    have empty := h.nullEmpty ptr
    have z : n = 0 := by omega
    simp [z]
  | some base => simp [unread, ptr, List.take_take, Nat.min_eq_left fits]

end RegScript.CSource.Reader
