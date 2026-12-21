import RegScript.RVRam
import RegScript.RVVectorEvents

/-! The stack frame, reader object and unread data are disjoint.
The stack initially contains arbitrary bytes. The only data byte
actually read by `skip_vector` is the count after the prefix. -/
namespace RegScript.RVVector
open RV64 RVReader

def initial (mem : RAM) (r data pos : Nat) (wire : Bytes) : Prop :=
  readLE mem 8 r = data ∧
  readLE mem 8 (r+8) = pos+wire.length ∧
  readLE mem 8 (r+16) = pos ∧
  ∀ i b, wire[i]? = some b → mem (data+pos+i) = b

/-- A failed take does not advance. On a short payload the prefix
and count have already been consumed. -/
def consumed (n : Nat) (wire : Bytes) :=
  match wire[n]? with
  | none => if n ≤ wire.length then n else 0
  | some count =>
    if n+1+count.toNat ≤ wire.length then n+1+count.toNat else n+1

def post (regs : Registers) (frame r pos n : Nat) (wire : Bytes) (before after : RAM) : Prop :=
  readLE after 8 (r+16) = pos + consumed n wire ∧
  readLE after 8 (frame+24) = regs 1 ∧
  readLE after 8 (frame+16) = regs 8 ∧
  after (frame+15) = wire[n]?.getD (before (frame+15)) ∧
  ∀ p, (p < r+16 ∨ r+24 ≤ p) → (p < frame+15 ∨ frame+32 ≤ p) → after p = before p

private theorem read_other (mem : RAM) (m a v n p : Nat)
    (apart : a+m ≤ p ∨ p+n ≤ a) :
    readLE (storeLE mem m a v) n p = readLE mem n p :=
  read_same n p fun i lo hi => store_outside mem m a v i (by omega)

private theorem take_null (r data pos n : Nat) (wire : Bytes) :
    takeEvents r 0 data pos n wire = header r pos wire ++
      if n ≤ wire.length then [.write 8 (r+16) (pos+n)] else [] := by
  have fits : min n wire.length = n ↔ n ≤ wire.length := by omega
  by_cases ok : n ≤ wire.length <;> simp [takeEvents, Wire.span, fits, ok, Nat.min_eq_left]

private theorem count_store (mem : RAM) (p : Nat) (b : UInt8) :
    storeLE mem 1 p b.toNat p = b := by simp [storeLE]

local macro "ram" : tactic => `(tactic| (
  simp only [events, afterTake, afterByte, restore, post, consumed, take_null, byteEvents,
    header, RVReader.visit, List.length_cons, List.length_nil, *, ↓reduceIte, List.head?_cons, List.head?_nil,
    List.cons_append, List.nil_append, Option.getD_some, Option.getD_none,
    consistent, applyStores]
  simp (disch := omega) only [read_store, read_other, store_outside, count_store,
    *, true_and, and_true]
  try simp only [Nat.add_assoc, and_true, true_and]
  repeat' apply And.intro
  all_goals first | omega | (intro p hr hf; simp (disch := omega) only [store_outside])))

set_option maxHeartbeats 1500000 in
theorem memory (regs : Registers) (frame r data pos n : Nat) (wire : Bytes) {mem : RAM}
    (ra : regs 1 < 2^64) (s0 : regs 8 < 2^64) (length : pos+wire.length < 2^64)
    (record : frame+32 ≤ r ∨ r+24 ≤ frame)
    (bytes : frame+32 ≤ data+pos ∨ data+pos+wire.length ≤ frame)
    (source : r+24 ≤ data+pos ∨ data+pos+wire.length ≤ r)
    (input : initial mem r data pos wire) :
    consistent (events regs frame r data pos n wire) mem ∧
    post regs frame r pos n wire mem (applyStores (events regs frame r data pos n wire) mem) := by
  obtain ⟨ptr, len, old, backing⟩ := input
  by_cases ok : n ≤ wire.length
  · have avail : n + (wire.drop n).length = wire.length := by rw [List.length_drop]; omega
    have head : wire[n]? = (wire.drop n).head? := by simp
    cases rest : wire.drop n with
    | nil =>
      rw [rest, List.head?_nil] at head
      rw [rest, List.length_nil] at avail
      ram
    | cons b bs =>
      rw [rest, List.head?_cons] at head
      rw [rest, List.length_cons] at avail
      have byte : readLE mem 1 (data+(pos+n)) = b.toNat := by
        rw [← Nat.add_assoc, readLE, backing _ _ head, readLE, Nat.mul_zero, Nat.add_zero]
      have := b.toNat_lt
      by_cases enough : b.toNat ≤ bs.length
      · have full : n+1+b.toNat ≤ wire.length := by omega
        ram
      · have short : ¬n+1+b.toNat ≤ wire.length := by omega
        ram
  · have head : wire[n]? = none := List.getElem?_eq_none (by omega)
    ram

end RegScript.RVVector
