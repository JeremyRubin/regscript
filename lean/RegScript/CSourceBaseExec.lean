import RegScript.CSourceBorrowedWrite
import RegScript.Base

namespace RegScript.CSource.BaseExec
open VM CellWrite

inductive Helper where
  | hash (family : Nat)
  | slice | joinBits | join | digits | sumAbs | verifyEqual | sighash
  deriving DecidableEq

private inductive Arm where
  | read | hash | slice | joinBits | join | digits | sumAbs | verifyEqual | sighash | reject

private def Arm.render : Arm → String
  | .read => "rs_byte(r, &n) && n && rs_take(&m->stream, n, &data) && rs_write_value(m, dst, data)"
  | .hash => "rs_hash_op(m, r, op, dst)"
  | .slice => "slice(m, r, dst)"
  | .joinBits => "join_bits(m, r, dst)"
  | .join => "join(m, r, dst)"
  | .digits => "digits(m, r, dst)"
  | .sumAbs => "sum_abs(m, r, dst)"
  | .verifyEqual => "verify_equal(m, r, dst)"
  | .sighash => "sighash(m, r, dst)"
  | .reject => "0"

private abbrev Label := String × Nat
private structure Switch where
  cases : List (List Label × Arm)
  fallback : Arm

private def Switch.lines (s : Switch) : List String := [
  "_Bool rs_base_op(Machine *m, Reader *r, unsigned int op, unsigned int dst) {",
  "    RsSpan data;", "    uint8_t n;", "    switch (op) {"] ++
  s.cases.flatMap (fun (labels, arm) => labels.map (fun (name, _) => "      case " ++ name ++ ":") ++
    ["        return " ++ arm.render ++ ";"]) ++
  ["      default:", "        return " ++ s.fallback.render ++ ";", "    }", "}"]

local macro "label!" l:str : term => `(($l, cEnumValue! $l))

private def imported : { s : Switch // (cHandlerLines! "values.c" "rs_base_op") = s.lines } :=
  ⟨⟨[([label! "OP_READ"], .read), ([label! "OP_HASH", label! "OP_PATH", label! "OP_CHAIN"], .hash),
     ([label! "OP_SLICE"], .slice), ([label! "OP_JOIN_BITS"], .joinBits), ([label! "OP_JOIN"], .join),
     ([label! "OP_DIGITS"], .digits), ([label! "OP_SUM_ABS"], .sumAbs),
     ([label! "OP_VERIFY_EQUAL"], .verifyEqual), ([label! "OP_SIGHASH"], .sighash)], .reject⟩,
   by decide +kernel⟩

inductive Target where
  | read | helper (h : Helper) | reject
  deriving DecidableEq

def route (family : Nat) : Target :=
  let selected := imported.val.cases.find? fun (labels, _) => labels.any (fun (_, n) => family == n)
  match (selected.map Prod.snd).getD imported.val.fallback with
  | .read => .read
  | .reject => .reject
  | .hash => .helper (.hash family)
  | .slice => .helper .slice
  | .joinBits => .helper .joinBits
  | .join => .helper .join
  | .digits => .helper .digits
  | .sumAbs => .helper .sumAbs
  | .verifyEqual => .helper .verifyEqual
  | .sighash => .helper .sighash

/-- The complete production switch, including shared HASH/PATH/CHAIN
labels and the default return, for every family decoded from a header. -/
theorem route_eq (family : Fin 16) : route family.val =
    match family.val with
    | 0 => .read
    | 1 | 7 | 14 => .helper (.hash family.val)
    | 3 => .helper .slice
    | 4 => .helper .joinBits
    | 6 => .helper .join
    | 9 => .helper .digits
    | 10 => .helper .sumAbs
    | 12 => .helper .verifyEqual
    | 13 => .helper .sighash
    | _ => .reject := by
  revert family
  decide +kernel

structure State (σ : Type) where
  code : Reader
  stream : Reader
  cells : Dest.State σ

/-- READ's return expression short-circuits first on the program byte, then
on a zero count, then on the witness reader. The destination borrows the
span that the production rs_take placed in its nonnull output object. -/
def read (p : Providers σ) (l : Layout) (program witness : Bytes) (dst : Nat)
    (s : State σ) : Option (State σ) := do
  let (n, code) ← Reader.byte? program s.code
  guard (n != 0)
  let (ok, stream, span) := Reader.take n.toNat s.stream (some ⟨none, 0⟩)
  guard ok
  let v ← span
  let cells ← BorrowedWrite.writeSpan p l s.cells dst witness v
  return ⟨code, stream, cells⟩

def call (other : Helper → Nat → State σ → Option (State σ)) (p : Providers σ)
    (l : Layout) (program witness : Bytes) (family dst : Nat) (s : State σ) :=
  match route family with
  | .read => read p l program witness dst s
  | .helper h => other h dst s
  | .reject => none

def machine (d : Decoder σ) (l : Layout) (witness : Bytes) (vm : Machine) (s : State σ) :=
  (Dest.observe d l s.cells).view {vm with stream := s.stream.unread witness}

private theorem take_live {r : Reader} {witness : Bytes} {sizeMax count : Nat}
    (h : r.Live witness sizeMax) (fits : count ≤ r.len - r.pos) :
    BorrowedWrite.Live witness ⟨r.data.map (· + r.pos), count⟩ := by
  have := h.backing
  have := h.cursor
  cases hp : r.data with
  | none => have := h.nullEmpty hp; simpa [hp, BorrowedWrite.Live] using (show count = 0 by omega)
  | some base =>
    simp only [hp, Option.getD_some] at *
    simpa [BorrowedWrite.Live] using (show base + r.pos + count ≤ witness.length by omega)

/-- Every READ family header and operand at a backed cursor agrees with the
reference instruction after dispatch, including missing operands, an empty
witness, insufficient bytes, and a full destination stack. The advanced
program reader and exact leftover witness are observable in the result. -/
theorem read_eq (other : Helper → Nat → State σ → Option (State σ))
    (p : Providers σ) (d : Decoder σ) (l : Layout) (s : State σ) (free : List Nat)
    (owns : (Dest.observe d l s.cells).Valid free) (live : Dest.Resident l s.cells.memory)
    (program witness : Bytes) {sizeMax : Nat} (code : s.code.Live program sizeMax)
    (stream : s.stream.Live witness sizeMax) (ctx : Context) (iteration : Option Nat)
    (vm : Machine) (header : UInt8) (family : header.toNat / 16 = 0) :
    (call other p l program witness (header.toNat / 16) (header.toNat % 16) s).map
      (fun next => (next.code.unread program, machine d l witness vm next)) =
    (do
      let n :: tail := s.code.unread program | none
      let next ← base ctx iteration header [n] (machine d l witness vm s)
      return (tail, next)) := by
  have source := Reader.byte_spec code
  have dispatch : route 0 = .read := rfl
  simp only [call, family, dispatch, read]
  cases raw : s.code.unread program with
  | nil =>
    rw [raw] at source
    cases hb : Reader.byte? program s.code <;> simp_all
  | cons n tail =>
    rw [raw] at source
    cases hb : Reader.byte? program s.code with
    | none => simp [hb] at source
    | some pair =>
      rcases pair with ⟨count, next⟩
      obtain ⟨rfl, _, nextCode⟩ : count = n ∧ next.Live program sizeMax ∧ next.unread program = tail :=
        by simpa [hb] using source
      simp only [base, family]
      by_cases zero : count = 0
      · simp [zero, guard, failure]
      have nz : (count != 0) = true := bne_iff_ne.mpr zero
      simp only [nz, guard, if_true, bind, pure, Option.bind_some]
      have width : count.toNat ≤ 520 := by have := count.toNat_lt; omega
      rw [Reader.take_eq]
      by_cases fits : count.toNat ≤ s.stream.len - s.stream.pos
      · let v : CSource.Span := ⟨s.stream.data.map (· + s.stream.pos), count.toNat⟩
        have borrowed : BorrowedWrite.contents witness v = (s.stream.unread witness).take count.toNat :=
          Reader.borrowed_bytes stream fits
        let model := {vm with stream := (s.stream.unread witness).drop count.toNat}
        have eq := BorrowedWrite.writeSpan_eq p d l s.cells free owns live model
          (header.toNat % 16) witness v (take_live stream fits)
        rw [borrowed] at eq
        have consumed := Reader.unread_skip s.stream count.toNat witness
        simp only [fits, if_true, Option.map_some, Option.bind_some, Machine.read, machine,
          Native.Store.view, Reader.unread_length stream, width, and_self]
        change ((BorrowedWrite.writeSpan p l s.cells (header.toNat % 16) witness v).bind
          (fun cells => some (State.mk next (s.stream.skip count.toNat) cells))).map _ =
          (((Dest.observe d l s.cells).view model).write (header.toNat % 16)
            ((s.stream.unread witness).take count.toNat)).bind _
        rw [← eq]
        cases out : BorrowedWrite.writeSpan p l s.cells (header.toNat % 16) witness v with
        | none => rfl
        | some result => simp [consumed, nextCode, model, Native.Store.view]
      · simp [fits, Machine.read, machine, Native.Store.view, Reader.unread_length stream,
          failure]

/-- A successful READ supplies both live readers and the backing and
ownership required to execute the next instruction on the same workspace. -/
theorem read_preserves {p : Providers σ} {d : Decoder σ} {l : Layout} {s next : State σ}
    {free : List Nat} (owns : (Dest.observe d l s.cells).Valid free)
    (live : Dest.Resident l s.cells.memory) {program witness : Bytes} {sizeMax dst : Nat}
    (code : s.code.Live program sizeMax) (stream : s.stream.Live witness sizeMax)
    (success : read p l program witness dst s = some next) :
    next.code.Live program sizeMax ∧ next.stream.Live witness sizeMax ∧
      (Dest.observe d l next.cells).Valid (if dst = 15 then free.tail else free) ∧
      Dest.Resident l next.cells.memory := by
  have src := Reader.byte_spec code
  unfold read at success
  cases byte : Reader.byte? program s.code with
  | none => simp [byte] at success
  | some pair =>
    rcases pair with ⟨n, after⟩
    have backed : after.Live program sizeMax := by
      rw [byte] at src
      cases h : s.code.unread program with
      | nil => simp [h] at src
      | cons c cs =>
        obtain ⟨_, good, _⟩ : n = c ∧ after.Live program sizeMax ∧ after.unread program = cs :=
          by simpa [h] using src
        exact good
    by_cases empty : n = 0
    · simp [byte, empty, guard, failure] at success
    by_cases fits : n.toNat ≤ s.stream.len - s.stream.pos
    · simp [byte, Reader.take_eq, fits, empty, guard] at success
      obtain ⟨cells, written, eq⟩ := Option.bind_eq_some_iff.mp success
      cases Option.some.inj eq
      exact ⟨backed, Reader.skip_live stream fits,
        BorrowedWrite.preserves owns live (take_live stream fits) written⟩
    · simp [byte, Reader.take_eq, fits, empty, guard, failure] at success

end RegScript.CSource.BaseExec
