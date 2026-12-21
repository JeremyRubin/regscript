import RegScript.RVUlebExec
import RegScript.RVUlebMachine
import RegScript.RVUlebOptimized
import RegScript.CSource.Memory.UlebCursor

namespace RegScript.RVUleb
open RV64
open Compute (Byte)

def visits (r data : Nat) : Nat → List Byte → List Event
  | _, [] => []
  | p, b :: bs =>
    .write 8 (r+16) (p+1) :: .read 1 (data+p) b.val :: visits r data (p+1) bs

def store (out : Nat) : Option Nat → List Event
  | none => []
  | some n => [.write 4 out n]

/-- Only a nonempty reader loads its data pointer. Each consumed
digit advances the cursor, including a digit that causes rejection. -/
def events (r out data pos : Nat) (wire : List Byte) (consumed : Nat) (result : Option Nat) :=
  [.read 8 (r+8) (pos+wire.length), .read 8 (r+16) pos] ++
    (if wire.isEmpty then [] else [.read 8 r data]) ++
    visits r data pos (wire.take consumed) ++ store out result

private theorem add_eq {x y : Nat} (fits : x + y < 2^64) : add x y = x+y :=
  Nat.mod_eq_of_lt fits

private theorem ok_byte (b : Byte) : b.val < 2^(8*1) := b.isLt

local macro "solve_digit" : tactic => `(tactic| (
  try simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at *
  simp only [optimized, *, if_true, if_false, events, List.length_cons, List.length_nil,
    List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, List.cons_append, List.nil_append,
    List.take_succ_cons, List.take_zero, visits, Option.map_none, Option.map_some, store,
    Option.isSome_none, Option.isSome_some]
  simp only [effects, Trace.matches, Trace.reaches, rv, take, digit, success, reject, finish,
    show add 0 0 = 0 by decide, show add 0 1 = 1 by decide, show add 0 15 = 15 by decide,
    *, signed_byte, signed_low, continuation, terminal, fifth, Nat.or_comm,
    shift_byte _ 7 (by decide), shift_byte _ 14 (by decide), shift_byte _ 21 (by decide),
    ok_byte, Nat.left_eq_add, Nat.succ_ne_zero, Nat.add_zero,
    Nat.reduceAdd, if_true, if_false, not_true, not_false_eq_true, ne_eq, true_and, and_true]
  simp only [add]
  all_goals omega))

set_option maxHeartbeats 1200000 in
private theorem matches_effects (r out data pos : Nat) (wire : List Byte)
    (reader : r + 24 ≤ 2^64) (dst : out + 4 ≤ 2^64)
    (length : pos + wire.length < 2^64) (space : data + (pos + wire.length) ≤ 2^64) :
    (effects rv r out).matches
      (events r out data pos wire (optimized wire).1 ((optimized wire).2.map (· % 2^32)))
      (if (optimized wire).2.isSome then 1 else 0) := by
  rcases wire with _ | ⟨a, xs⟩
  · solve_digit
  have p1 : add pos 1 = pos + 1 := add_eq (by simp only [List.length_cons] at length; omega)
  by_cases first : a.val < 128
  · solve_digit
  rcases xs with _ | ⟨b, xs⟩
  · solve_digit
  have left1 : pos + 1 ≠ pos + (a::b::xs).length := by simp only [List.length_cons]; omega
  have p2 : add pos 2 = pos + 2 := add_eq (by simp only [List.length_cons] at length; omega)
  by_cases second : b.val < 128
  · by_cases z : b.val = 0
    · replace z := eq_true z; solve_digit
    · solve_digit
  rcases xs with _ | ⟨c, xs⟩
  · solve_digit
  have left2 : pos + 2 ≠ pos + (a::b::c::xs).length := by simp only [List.length_cons]; omega
  have p3 : add pos 3 = pos + 3 := add_eq (by simp only [List.length_cons] at length; omega)
  by_cases third : c.val < 128
  · by_cases z : c.val = 0
    · replace z := eq_true z; solve_digit
    · solve_digit
  rcases xs with _ | ⟨d, xs⟩
  · solve_digit
  have left3 : pos + 3 ≠ pos + (a::b::c::d::xs).length := by simp only [List.length_cons]; omega
  have p4 : add pos 4 = pos + 4 := add_eq (by simp only [List.length_cons] at length; omega)
  by_cases fourth : d.val < 128
  · by_cases z : d.val = 0
    · replace z := eq_true z; solve_digit
    · solve_digit
  rcases xs with _ | ⟨e, xs⟩
  · solve_digit
  have left4 : pos + 4 ≠ pos + (a::b::c::d::e::xs).length := by simp only [List.length_cons]; omega
  have p5 : add pos 5 = pos + 5 := add_eq (by simp only [List.length_cons] at length; omega)
  by_cases over : e.val > 15
  · solve_digit
  by_cases z : e.val = 0
  · replace z := eq_true z; solve_digit
  · solve_digit

/-- The SW instruction truncates its source to 32 bits. On a successful
parse this discards no bits of the computed value. -/
private theorem word (wire : List Byte) :
    (optimized wire).2.map (· % 2^32) = (optimized wire).2 := by
  cases h : (optimized wire).2 with
  | none => rfl
  | some n => exact congrArg some (Nat.mod_eq_of_lt (result_lt h))

/-- The memory contract supplies these field and digit reads from
separate backed regions. The unread suffix starts at pos. On failure
there is no result store, but the final consumed digit is recorded. -/
theorem call_wire (regs : Registers) (r out data pos : Nat) (wire : List Byte)
    (reader : r + 24 ≤ 2^64) (dst : out + 4 ≤ 2^64)
    (length : pos + wire.length < 2^64) (space : data + (pos + wire.length) ≤ 2^64) :
    let parsed := Header.readU32 wire
    let count := min 5 (min wire.length ((wire.takeWhile (fun b => !(b.val < 128))).length + 1))
    (call ulebBytes 54 r out regs).matches
      (events r out data pos wire count (parsed.map Prod.fst))
      (if parsed.isSome then 1 else 0) ∧
    parsed = (parsed.map Prod.fst).map (fun n => (n, wire.drop count)) := by
  have h := matches_effects r out data pos wire reader dst length space
  rw [word] at h
  rw [call, execute, ← wire_eq, ← consumed_eq]
  change (effects rv r out).matches _ _ ∧ _
  cases val : (optimized wire).2 <;> rw [val] at h <;> exact ⟨h, rfl⟩

open CSource in
/-- Use the physical reader result for both the event log and the return
flag. The load contract supplies the same bytes at the given data address.
A rejected digit can move the cursor without issuing an output store. -/
theorem call_cursor (regs : Registers) (reader out data : Nat)
    {memory : Bytes} {r : Reader} (live : r.Live memory (2^64-1))
    (record : reader + 24 ≤ 2^64) (dst : out + 4 ≤ 2^64) (space : data + r.len ≤ 2^64) :
    let wire := (r.unread memory).map UInt8.toFin
    let consumed := UlebCursor.count 5 wire
    ∃ value, UlebCursor.run memory r = some (r.skip consumed,value) ∧
      (call ulebBytes 54 reader out regs).matches
        (events reader out data r.pos wire consumed value)
        (if value.isSome then 1 else 0) := by
  obtain ⟨value,exec,_,parsed⟩ := UlebCursor.run_eq live
  refine ⟨value,exec,?_⟩
  have len : r.pos + ((r.unread memory).map UInt8.toFin).length = r.len := by
    rw [List.length_map,Reader.unread_length live]
    have := live.cursor
    omega
  have trace := (call_wire regs reader out data r.pos ((r.unread memory).map UInt8.toFin)
    record dst (by rw [len]; have := live.fits; omega) (by rw [len]; exact space)).1
  rw [← parsed] at trace
  cases value <;> exact trace

end RegScript.RVUleb
