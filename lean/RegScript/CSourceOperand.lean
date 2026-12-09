import RegScript.CSourceDest
import RegScript.CSourceReader

namespace RegScript.CSource.Operand
open CellWrite VM

/-- A register result keeps the C pointer and its captured length. Other
operands borrow the constant tables or the current instruction's ordinal. -/
inductive Borrow where
  | cell (span : CellWrite.Span)
  | array (data : Bytes) (offset count : Nat)

def Borrow.bytes (m : Memory σ) : Borrow → Bytes
  | .cell s => s.bytes m
  | .array data offset count => (data.drop offset).take count

def Borrow.valid (m : Memory σ) : Borrow → Prop
  | .cell s => s.valid m
  | .array data offset count => offset + count ≤ data.length

private structure Body (α : Type) (decl : String) (render : α → String) where
  code : α
  source_eq : decl = render code

private def readText (strict : Bool) :=
  "static _Bool read_cell(Machine *m, unsigned int slot, RsSpan *out) {\n" ++
  "    RsWorkspace *w = m->w;\n" ++
  "    const uint8_t *data = cell_is_resident(w, slot) ? w->payload + slot * w->cell_width : w->overflow[slot - w->resident_slots];\n" ++
  "    size_t len = w->length[slot];\n    if (len " ++ (if strict then ">" else ">=") ++
  " w->cell_width)\n        return w->external->fetch(m, data, len, out);\n" ++
  "    *out = (RsSpan){data, len};\n    return 1;\n}"

private def readBody : Body Bool (cMemoryFunction! "read_cell") readText :=
  ⟨true, by decide +kernel⟩

abbrev Fetch (σ : Type) := Memory σ → Pointer → Nat → Option Borrow

def readCell (f : Fetch σ) (l : Layout) (m : Memory σ) (i : Nat) : Option Borrow :=
  let p := l.ptr i
  let n := (m.length i).toNat
  if (if readBody.code then n > l.width else n ≥ l.width) then f m p n
  else some (.cell ⟨some p, n⟩)

theorem readCell_eq (f : Fetch σ) (d : Decoder σ) (l : Layout) (m : Memory σ)
    (i : Nat) (backed : Dest.Resident l m) (slot : i < slotCount)
    (short : (m.length i).toNat ≤ l.width) :
    ∃ v, readCell f l m i = some v ∧ v.valid m ∧ v.bytes m = slotValue d l m i := by
  refine ⟨.cell ⟨some (l.ptr i), (m.length i).toNat⟩, ?_, ?_, ?_⟩
  · simp [readCell, readBody, Nat.not_lt_of_ge short]
  · exact Nat.le_trans (Nat.add_le_add_left short _) (backed.backing i slot)
  · simp [Borrow.bytes, CellWrite.Span.bytes, slotValue, short]

private structure Sources where
  small : List Nat
  zeros : Nat
  smallFirst : Nat
  smallLast : Nat
  zeroFirst : Nat
  zeroLast : Nat
  ordinalTag : Nat

private def sourceText (b : Sources) :=
  "_Bool rs_source(Machine *m, uint8_t selector, RsSpan *out) {\n" ++
  "    static const uint8_t small[] = {" ++ String.intercalate ", " (b.small.map toString) ++ "};\n" ++
  "    static const uint8_t zeros[" ++ toString b.zeros ++ "] = {0};\n" ++
  "    if (selector < RS_REGISTERS)\n        return read_cell(m, selector, out);\n" ++
  s!"    if (selector >= {b.smallFirst} && selector <= {b.smallLast})\n" ++
  "        *out = (RsSpan){small + (selector - " ++ toString b.smallFirst ++ "), 1};\n" ++
  s!"    else if (selector >= {b.zeroFirst} && selector <= {b.zeroLast})\n" ++
  "        *out = (RsSpan){zeros, selector - " ++ toString b.zeroFirst ++ "U};\n" ++
  s!"    else if (selector == {b.ordinalTag} && m->in_loop)\n" ++
  "        *out = (RsSpan){&m->ordinal, 1};\n    else\n        return 0;\n    return 1;\n}"

private def src : Body Sources (cMemoryFunction! "rs_source") sourceText :=
  ⟨⟨List.range 16, 15, 16, 31, 32, 47, 48⟩, by decide +kernel⟩

private def regCount : Nat := cEnumValue! "RS_REGISTERS"

def source (f : Fetch σ) (l : Layout) (m : Memory σ)
    (ordinal : Option UInt8) (sel : UInt8) : Option Borrow :=
  let b := src.code
  let i := sel.toNat
  if i < regCount then readCell f l m i
  else if b.smallFirst ≤ i ∧ i ≤ b.smallLast then
    some (.array (b.small.map Nat.toUInt8) (i - b.smallFirst) 1)
  else if b.zeroFirst ≤ i ∧ i ≤ b.zeroLast then
    some (.array (List.replicate b.zeros 0) 0 (i - b.zeroFirst))
  else if i = b.ordinalTag then ordinal.map (fun v => .array [v] 0 1)
  else none

/-- External decoders return the requested number of logical bytes for a
live handle. This lets the store ownership invariant bound the length word
itself, even when length[] contains arbitrary stale free-list links. -/
def Sized (d : Decoder σ) := ∀ provider handle n, (d provider handle n).length = n

theorem word_length (d : Decoder σ) (sized : Sized d) (l : Layout) (m : Memory σ) (i : Nat) :
    (slotValue d l m i).length = (m.length i).toNat := by
  simp only [slotValue]
  split
  · simp [readBytes]
  · apply sized

private theorem smallBytes {n : Nat} (h : n < 16) :
    (((List.range 16).map Nat.toUInt8).drop n).take 1 = [n.toUInt8] := by
  apply List.ext_getElem
  · simp
    omega
  · intro i _ hi
    have : i = 0 := by simpa using hi
    subst i
    simp

theorem source_eq (f : Fetch σ) (d : Decoder σ) (sized : Sized d)
    (l : Layout) (q : Dest.State σ) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (backed : Dest.Resident l q.memory) (vm : Machine) (ordinal : Option UInt8) (sel : UInt8) :
    Option.Rel (fun v bs => v.valid q.memory ∧ v.bytes q.memory = bs)
      (source f l q.memory ordinal sel)
      (((Dest.observe d l q).view vm).source (ordinal.map UInt8.toNat) sel) := by
  by_cases reg : sel.toNat < 15
  · let rid : Register := ⟨sel.toNat, reg⟩
    have len := owns.named rid
    change (slotValue d l q.memory sel.toNat).length ≤ 520 at len
    rw [word_length d sized] at len
    obtain ⟨v, result, live, eq⟩ := readCell_eq f d l q.memory sel.toNat backed
      (by change sel.toNat < 1015; omega) (backed.width ▸ len)
    simp only [source, regCount, reg, ↓reduceIte, result, Machine.source]
    exact .some ⟨live, eq⟩
  · by_cases small : 16 ≤ sel.toNat ∧ sel.toNat < 32
    · have small' : 16 ≤ sel.toNat ∧ sel.toNat ≤ 31 := by omega
      simp only [source, regCount, src, reg, ↓reduceIte, small', Machine.source, small]
      refine .some ⟨?_, smallBytes (by omega)⟩
      simp [Borrow.valid]
      omega
    · have small' : ¬ (16 ≤ sel.toNat ∧ sel.toNat ≤ 31) := by omega
      by_cases zero : 32 ≤ sel.toNat ∧ sel.toNat < 48
      · have zero' : 32 ≤ sel.toNat ∧ sel.toNat ≤ 47 := by omega
        simp only [source, regCount, src, reg, ↓reduceIte, small', zero', Machine.source, small, zero]
        refine .some ⟨?_, ?_⟩
        · simp [Borrow.valid]; omega
        · simp only [Borrow.bytes, List.drop_zero, List.take_replicate, Nat.min_eq_left (show sel.toNat - 32 ≤ 15 by omega)]
      · have zero' : ¬ (32 ≤ sel.toNat ∧ sel.toNat ≤ 47) := by omega
        by_cases ord : sel.toNat = 48
        · cases ordinal <;> simp [source, regCount, src, ord,
            Machine.source, Borrow.valid, Borrow.bytes]
        · simp [source, regCount, src, reg, small', zero', ord, Machine.source, small, zero]

private def operandText (useSelector : Bool) :=
  "_Bool rs_operand(Machine *m, Reader *r, RsSpan *out) {\n    uint8_t selector;\n" ++
  "    return rs_byte(r, &selector) && rs_source(m, " ++ (if useSelector then "selector" else "0") ++ ", out);\n}"

private def operandBody : Body Bool (cMemoryFunction! "rs_operand") operandText :=
  ⟨true, by decide +kernel⟩

/-- A failing source selector has already advanced the program cursor.
The frontier of this function is a live cursor into immutable bytecode. -/
def call (f : Fetch σ) (l : Layout) (m : Memory σ) (ord : Option UInt8)
    (program : Bytes) (r : Reader) : Option Borrow × Reader :=
  match r.byte? program with
  | none => (none, r)
  | some (b, next) => (source f l m ord (if operandBody.code then b else 0), next)

theorem call_eq (f : Fetch σ) (d : Decoder σ) (sized : Sized d)
    (l : Layout) (q : Dest.State σ) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (backed : Dest.Resident l q.memory) (vm : Machine) (ord : Option UInt8)
    (program : Bytes) (r : Reader) {sizeMax : Nat} (live : r.Live program sizeMax) :
    let (v, next) := call f l q.memory ord program r
    next.Live program sizeMax ∧ next.unread program = (r.unread program).tail ∧
      Option.Rel (fun value bs => value.valid q.memory ∧ value.bytes q.memory = bs)
        v ((r.unread program).head?.bind (((Dest.observe d l q).view vm).source (ord.map UInt8.toNat))) := by
  have byte := Reader.byte_spec live
  cases wire : r.unread program with
  | nil =>
    rw [wire] at byte
    cases fetch : r.byte? program with
    | none => simp [call, fetch, live, wire]
    | some pair => rw [fetch] at byte; cases byte
  | cons b tail =>
    rw [wire] at byte
    cases fetch : r.byte? program with
    | none => rw [fetch] at byte; cases byte
    | some pair =>
      rw [fetch] at byte
      obtain ⟨same, fresh, rest⟩ := Option.rel_some_some.mp byte
      simp only [call, fetch, operandBody, ↓reduceIte, List.tail_cons, List.head?_cons, Option.bind_some]
      exact ⟨fresh, rest, same ▸ source_eq f d sized l q free owns backed vm ord b⟩

/-- Consume consecutive operands before any machine field or borrowed cell
is changed, as in Schnorr and the two-input arithmetic handlers. -/
def readMany (f : Fetch σ) (l : Layout) (m : Memory σ) (ord : Option UInt8)
    (program : Bytes) : Nat → Reader → Option (List Borrow × Reader)
  | 0, r => some ([], r)
  | n+1, r => do
    let (result, next) := call f l m ord program r
    let v ← result
    let (vs, rest) ← readMany f l m ord program n next
    return (v :: vs, rest)

private def prefixReads (get : UInt8 → Option Bytes) : Nat → Bytes → Option (List Bytes × Bytes)
  | 0, bs => some ([], bs)
  | _+1, [] => none
  | n+1, sel :: rest => do
    let v ← get sel
    let (vs, tail) ← prefixReads get n rest
    return (v :: vs, tail)

private theorem readMany_prefix (f : Fetch σ) (d : Decoder σ) (sized : Sized d)
    (l : Layout) (q : Dest.State σ) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (backed : Dest.Resident l q.memory) (vm : Machine) (ord : Option UInt8)
    (program : Bytes) (n : Nat) (r : Reader) {sizeMax : Nat} (live : r.Live program sizeMax) :
    Option.Rel (fun (vs, k) (bs, tail) =>
      (∀ v ∈ vs, Borrow.valid q.memory v) ∧ vs.map (Borrow.bytes q.memory) = bs ∧
      k.Live program sizeMax ∧ k.unread program = tail)
      (readMany f l q.memory ord program n r)
      (prefixReads (((Dest.observe d l q).view vm).source (ord.map UInt8.toNat)) n (r.unread program)) := by
  induction n generalizing r with
  | zero => simp [readMany, prefixReads, live]
  | succ n ih =>
    have step := call_eq f d sized l q free owns backed vm ord program r live
    cases actual : call f l q.memory ord program r with
    | mk result next =>
      rw [actual] at step
      obtain ⟨fresh, tail, got⟩ := step
      cases wire : r.unread program with
      | nil =>
        rw [wire] at got
        cases result <;> simp_all [readMany, prefixReads]
      | cons sel rest =>
        rw [wire] at got tail
        simp only [List.head?_cons, Option.bind_some] at got
        cases src : ((Dest.observe d l q).view vm).source (ord.map UInt8.toNat) sel <;>
          rw [src] at got
        · cases result <;> simp_all [readMany, prefixReads]
        · cases result with
          | none => cases got
          | some v =>
            obtain ⟨good, same⟩ := Option.rel_some_some.mp got
            have more := ih next fresh
            simp only [List.tail_cons] at tail
            rw [tail] at more
            cases rhs : prefixReads (((Dest.observe d l q).view vm).source (ord.map UInt8.toNat)) n rest <;>
              rw [rhs] at more
            · cases rec : readMany f l q.memory ord program n next with
              | none => simp [readMany, actual, prefixReads, src, rec, rhs]
              | some pair => rw [rec] at more; cases more
            · cases rec : readMany f l q.memory ord program n next with
              | none => rw [rec] at more; cases more
              | some pair =>
                obtain ⟨vs, k⟩ := pair
                rw [rec] at more
                obtain ⟨vsGood, values, finalLive, unread⟩ := Option.rel_some_some.mp more
                simp_all [readMany, prefixReads]

private theorem prefixReads_eq (get : UInt8 → Option Bytes) (n : Nat) (bs : Bytes) :
    prefixReads get n bs =
      if n ≤ bs.length then ((bs.take n).mapM get).map (fun vs => (vs, bs.drop n))
      else none := by
  induction n generalizing bs with
  | zero => simp [prefixReads]
  | succ n ih =>
    cases bs with
    | nil => simp [prefixReads]
    | cons sel rest =>
      by_cases fits : n ≤ rest.length <;>
        simp [prefixReads, ih, fits, List.mapM_cons]
      cases get sel <;> simp
      cases (rest.take n).mapM get <;> rfl

/-- For any number of selectors, all returned spans remain valid, contain
the VM's operand bytes in order, and end at the first unread instruction
byte. The theorem compares rejection on short and invalid input as well. -/
theorem readMany_eq (f : Fetch σ) (d : Decoder σ) (sized : Sized d)
    (l : Layout) (q : Dest.State σ) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (backed : Dest.Resident l q.memory) (vm : Machine) (ord : Option UInt8)
    (program : Bytes) (n : Nat) (r : Reader) {sizeMax : Nat} (live : r.Live program sizeMax) :
    let wire := r.unread program
    Option.Rel (fun (vs, k) (bs, tail) =>
      (∀ v ∈ vs, Borrow.valid q.memory v) ∧ vs.map (Borrow.bytes q.memory) = bs ∧
      k.Live program sizeMax ∧ k.unread program = tail)
      (readMany f l q.memory ord program n r)
      (if n ≤ wire.length then
        ((wire.take n).mapM (((Dest.observe d l q).view vm).source (ord.map UInt8.toNat))).map
          (fun bs => (bs, wire.drop n)) else none) := by
  simpa only [prefixReads_eq] using readMany_prefix f d sized l q free owns backed vm ord program n r live

end RegScript.CSource.Operand
