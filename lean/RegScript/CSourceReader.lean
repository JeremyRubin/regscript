import RegScript.CSourceFrontend
import RegScript.CSourcePolicy

namespace RegScript.CSource

/-- Offsets into a single immutable byte allocation. A null pointer is
permitted for an empty span. The output objects of the two C helpers are
valid, disjoint from the reader and distinct from the byte allocation. -/
structure Span where
  data : Option Nat
  len : Nat
  deriving DecidableEq, Repr

structure Reader extends Span where
  pos : Nat
  deriving DecidableEq, Repr

namespace Reader
private structure Body (α : Type) (decl : String) (render : α → String) where
  code : α
  source_eq : decl = render code
  cursor_type : (cMemoryFunction! "Reader") = "struct {\n    RsSpan bytes;\n    size_t pos;\n}"
  span_type : (cMemoryFunction! "RsSpan") = "struct {\n    const uint8_t *data;\n    size_t len;\n}"

private def digit (b : Bool) := if b then "1" else "0"

private structure Take where
  strict : Bool
  reject : Bool
  success : Bool

private def Take.render (t : Take) :=
  "_Bool rs_take(Reader *r, size_t n, RsSpan *out) {\n    if (n " ++ (if t.strict then ">" else ">=") ++
  " r->bytes.len - r->pos)\n        return " ++ digit t.reject ++ ";\n    if (out)\n" ++
  "        *out = (RsSpan){r->bytes.data ? r->bytes.data + r->pos : ((void *)0), n};\n" ++
  "    r->pos += n;\n    return " ++ digit t.success ++ ";\n}"

private def takeBody : Body Take (cMemoryFunction! "rs_take") Take.render :=
  ⟨⟨true, false, true⟩, by decide +kernel, rfl, rfl⟩

private structure ByteLoad where
  atEnd : Bool
  preIncrement : Bool
  reject : Bool
  success : Bool

private def ByteLoad.render (b : ByteLoad) :=
  "_Bool rs_byte(Reader *r, uint8_t *out) {\n    if (r->pos " ++ (if b.atEnd then "==" else "!=") ++
  " r->bytes.len)\n        return " ++ digit b.reject ++ ";\n    *out = r->bytes.data[" ++
  (if b.preIncrement then "++r->pos" else "r->pos++") ++ "];\n    return " ++ digit b.success ++ ";\n}"

private def byteBody : Body ByteLoad (cMemoryFunction! "rs_byte") ByteLoad.render :=
  ⟨⟨true, false, false, true⟩, by decide +kernel, rfl, rfl⟩

structure Live (r : Reader) (memory : Bytes) (sizeMax : Nat) : Prop where
  cursor : r.pos ≤ r.len
  fits : r.len ≤ sizeMax
  backing : r.data.getD 0 + r.len ≤ memory.length
  nullEmpty : r.data = none → r.len = 0

def unread (r : Reader) (memory : Bytes) : Bytes :=
  (memory.drop (r.data.getD 0 + r.pos)).take (r.len - r.pos)

def skip (r : Reader) (n : Nat) : Reader := {r with pos := r.pos + n}

/-- An absent output denotes the null out pointer. A nonnull output borrows
the prefix with no copy, including a possible one-past pointer at length zero. -/
def take (n : Nat) (r : Reader) (out : Option Span) : Bool × Reader × Option Span :=
  if (if takeBody.code.strict then n > r.len - r.pos else n ≥ r.len - r.pos) then
    (takeBody.code.reject, r, out)
  else
    (takeBody.code.success, r.skip n, out.map (fun _ => ⟨r.data.map (· + r.pos), n⟩))

def take? (n : Nat) (r : Reader) : Option Reader :=
  let (ok, next, _) := take n r none
  if ok then some next else none

/-- None is a read from a null or invalid address. An ordinary EOF returns
false without changing the reader or the output. -/
def load (memory : Bytes) (r : Reader) (out : UInt8) : Option (Bool × Reader × UInt8) := do
  if (r.pos == r.len) == byteBody.code.atEnd then return (byteBody.code.reject, r, out)
  let base ← r.data
  let offset := if byteBody.code.preIncrement then r.pos + 1 else r.pos
  let b ← memory[base + offset]?
  return (byteBody.code.success, r.skip 1, b)

def byte? (memory : Bytes) (r : Reader) : Option (UInt8 × Reader) := do
  let (ok, next, b) ← load memory r 0
  if ok then some (b, next) else none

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
  by_cases fits : n ≤ r.len - r.pos <;> simp [take, takeBody, fits, Nat.not_lt_of_ge]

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
    simp [byte?, load, byteBody, e]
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
      simp only [byte?, load, byteBody, beq_iff_eq, ne, ↓reduceIte, Bool.false_eq_true,
        atBase]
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

/-- Once scan_policy has selected a fixed-format group, its final
rs_take with a null output advances precisely by the arity or rejects.
The framed operands include the already consumed policy kind. -/
theorem fixed_policy {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax)
    (kind : UInt8) (arity : Fin 4) (choice : (scanPolicyFormat kind).toNat = arity.val) :
    Option.Rel (fun next f => next.Live memory sizeMax ∧
      f = Wire.Frame.op (kind :: (r.unread memory).take arity.val) (next.unread memory))
      (take? arity.val r) (Wire.CPolicyFrame.framed (scanPolicyFormat kind).toNat kind (r.unread memory)) := by
  rw [choice]
  have form : Wire.CPolicyFrame.framed arity.val kind (r.unread memory) =
      Wire.fixed (1 + arity.val) (kind :: r.unread memory) := by
    have bound := arity.isLt
    have small : arity.val = 0 ∨ arity.val = 1 ∨ arity.val = 2 ∨ arity.val = 3 := by omega
    rcases small with e | e | e | e <;> rw [e] <;> rfl
  rw [form, Wire.CPolicyFrame.fixed_prefix]
  have len := unread_length h
  by_cases enough : arity.val ≤ r.len - r.pos
  · have fits : 1 + arity.val ≤ (kind :: r.unread memory).length := by simp [len]; omega
    simp only [take?, take_eq, enough, fits, if_true]
    apply Option.Rel.some
    refine ⟨skip_live h enough, ?_⟩
    rw [unread_skip]
    simp [Nat.add_comm 1]
  · have short : ¬1 + arity.val ≤ (kind :: r.unread memory).length := by simp [len]; omega
    rw [if_neg short]
    simp [take?, take_eq, enough]

end Reader
end RegScript.CSource
