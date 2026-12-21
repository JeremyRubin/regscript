import RegScript.RVFrame
import RegScript.RVReader

namespace RegScript.RVReader
open RV64

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

/-- With a null output no span is borrowed. The longest path through
the actual rs_take image is then ten instructions instead of eighteen. -/
private theorem take_short (m : Alu) (s : Registers) (r n : Nat) :
    let args := put (put (put s 10 r) 11 n) 12 0
    run m (load rsTakeBytes 0) 10 0 args = run m (load rsTakeBytes 0) 18 0 args := by rfl

theorem skip (s : Registers) (r data pos n : Nat) (wire : Bytes)
    (reader : r + 24 ≤ 2^64) (count : n < 2^64)
    (length : pos + wire.length < 2^64) (ptr : data + pos < 2^64)
    (arg0 : s 10 = r) (arg1 : s 11 = n) (arg2 : s 12 = 0) :
    (run rv (load rsTakeBytes 0) 10 0 s).matches (takeEvents r 0 data pos n wire)
      (if n ≤ wire.length then 1 else 0) := by
  have take := call_take s r 0 data pos n wire reader (by decide) count length ptr
  rw [call3, ← take_short, put_same arg0, put_same arg1, put_same arg2] at take
  have size : (wire.take n).length = n ↔ n ≤ wire.length := by rw [List.length_take]; omega
  by_cases h : n ≤ wire.length <;>
    simpa only [Wire.span, size, h, ↓reduceIte, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true] using take

theorem fixed_ok (wire : Bytes) (n : Nat) :
    (if (Wire.fixed n wire).isSome then 1 else 0) = if n ≤ wire.length then 1 else 0 := by
  have size : (wire.take n).length = n ↔ n ≤ wire.length := by rw [List.length_take]; omega
  rw [List.length_take] at size
  by_cases h : n ≤ wire.length <;> simp [Wire.fixed, Wire.span, size, h]

end RegScript.RVReader
