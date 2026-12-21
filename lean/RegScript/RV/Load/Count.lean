import RegScript.RV.Load.Reject

namespace RegScript.RVReadLiterals
open RV64

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

def consume (m : RAM) (input src left width : Nat) :=
  storeLE (storeLE m 8 input (src+width)) 8 (input+8) (left-width)

private def cursor (s : Registers) (next remaining byte one : Nat) :=
  put (put (put (put s 10 next) 14 remaining) 17 byte) 6 one

private theorem take_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+7) 28 s =
      let next := a.plus (s 16) (s 5)
      let remaining := a.minus (s 17) (s 5)
      .write 8 (a.plus (s 11) 0) next <|
      .write 8 (a.plus (s 11) 8) remaining <|
      .read 1 (a.plus (s 16) 0) fun byte =>
        let one := a.plus 0 1
        let t := cursor s next remaining byte one
        if s 5 ≠ one then execute a code k 115 t else execute a code k 35 t := by rfl

private theorem single (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 35 s =
      let count := a.right (s 17) 3
      .write 4 (a.plus (s 13) 12) (a.low count) (execute a code k 126 (put s 17 count)) := by rfl

private def wide (s : Registers) (byte high word count three : Nat) :=
  put (put (put (put (put s 6 byte) 6 high) 17 word) 17 count) 6 three

private theorem double (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+7) 115 s =
      .read 1 (a.plus (s 16) 1) fun byte =>
        let high := a.left byte 8
        let word := a.join high (s 17)
        let count := a.right word 4
        let three := a.plus 0 3
        let t := wide s byte high word count three
        .write 4 (a.plus (s 13) 12) (a.low count)
          (if s 5 ≠ three then execute a code k 126 t else execute a code k 122 t) := by rfl

private def full (s : Registers) (byte high count : Nat) :=
  put (put (put s 16 byte) 16 high) 17 count

private theorem triple (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 122 s =
      .read 1 (a.plus (s 16) 2) fun byte =>
        let high := a.left byte 12
        let count := a.join high (s 17)
        .write 4 (a.plus (s 13) 12) (a.low count)
          (execute a code k 126 (full s byte high count)) := by rfl

private theorem overwrite (m : RAM) (p x y : Nat) :
    storeLE (storeLE m 4 p x) 4 p y = storeLE m 4 p y := by
  funext i
  by_cases away : i < p ∨ p+4 ≤ i
  · rw [store_outside _ _ _ _ _ away, store_outside _ _ _ _ _ away, store_outside _ _ _ _ _ away]
  · obtain rfl | rfl | rfl | rfl : i = p ∨ i = p+1 ∨ i = p+2 ∨ i = p+3 := by omega
    all_goals simp [storeLE]

theorem shift_join {x y n : Nat} (low : x < 2^n) (high : y*2^n < 2^64) :
    rv.join (rv.left y n) x = y*2^n + x := by
  change slli y n ||| x = _
  rw [slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt high, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt low]

def flatCount (m : RAM) (src width : Nat) :=
  readLE m width src / (if width = 1 then 8 else 16)

/-- At word 126 the flat header has been consumed but the caller's
limit and the payload length have not yet been checked. -/
theorem drive_count {s : Registers} {m : RAM} {src left width input lit : Nat} (k : Nat)
    (source : s 16 = src) (length : s 17 = left) (size : s 5 = width)
    (reader : s 11 = input) (record : s 13 = lit)
    (room : input+16 ≤ 2^64) (space : lit+16 ≤ 2^64)
    (bounds : 1 ≤ width ∧ width ≤ 3) (fits : width ≤ left) (endPtr : src+left < 2^64)
    (away : src+width ≤ input ∨ input+16 ≤ src)
    (separate : src+width ≤ lit ∨ lit+16 ≤ src) :
    let count := flatCount m src width
    let after := storeLE (consume m input src left width) 4 (lit+12) count
    ∃ j t, k ≤ j ∧
      (execute rv code (k+18) 28 s).drive m = (execute rv code j 126 t).drive after ∧
      t 10 = src+width ∧ t 14 = left-width ∧ t 17 = count ∧
      ∀ i, i ≠ 6 → i ≠ 10 → i ≠ 14 → i ≠ 16 → i ≠ 17 → t i = s i := by
  intro count after
  let b := fun i => (m (src+i)).toNat
  have bound (i : Nat) : b i < 256 := UInt8.toNat_lt _
  have b0 := bound 0
  have b1 := bound 1
  have b2 := bound 2
  have read (i : Nat) (hi : i < width) :
      readLE (consume m input src left width) 1 (src+i) = b i := by
    simp only [readLE, Nat.mul_zero, Nat.add_zero, consume]
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  have addr : rv.plus lit 12 = lit+12 := Nat.mod_eq_of_lt (by omega)
  have sub' : rv.minus left width = left-width := by
    change (left+2^64-width)%2^64 = _
    omega
  let u := cursor s (src+width) (left-width) (b 0) 1
  have take : (execute rv code (k+18) 28 s).drive m =
      (execute rv code (k+11) (if width ≠ 1 then 115 else 35) u).drive
        (consume m input src left width) := by
    rw [take_step rv s (k+11), source, size, length, reader, sub',
      show rv.plus src width = src+width from Nat.mod_eq_of_lt (by omega),
      show rv.plus input 0 = input from Nat.mod_eq_of_lt (by omega),
      show rv.plus src 0 = src from Nat.mod_eq_of_lt (by omega),
      show rv.plus input 8 = input+8 from Nat.mod_eq_of_lt (by omega),
      Trace.drive, Trace.drive, Trace.drive]
    have first : readLE (consume m input src left width) 1 src = b 0 := read 0 (by omega)
    unfold consume at first
    dsimp only
    rw [first, show rv.plus 0 1 = 1 from rfl]
    split <;> rfl
  rw [take]
  have stable (i : Nat) (a : i ≠ 6) (c : i ≠ 10) (d : i ≠ 14) (e : i ≠ 17) : u i = s i := by
    simp only [u, cursor, put, if_neg a, if_neg c, if_neg d, if_neg e]
  have litAt : u 13 = lit := record
  by_cases short : width = 1
  · rw [if_neg (fun h => h short)]
    have eq : count = b 0 / 8 := by simp [count, flatCount, short, readLE, b]
    refine ⟨k+8, put u 17 count, by omega, ?_, rfl, rfl, rfl, ?_⟩
    · rw [single rv u (k+8), litAt, addr, show rv.right (u 17) 3 = count by
          change b 0 >>> 3 = count
          rw [Nat.shiftRight_eq_div_pow, eq]]
      dsimp only
      rw [show rv.low count = count from Nat.mod_eq_of_lt (by omega : count < 2^32), Trace.drive]
    · intro i a c d _ e
      exact (if_neg e).trans (stable i a c d e)
  rw [if_pos short]
  let low := (b 1 * 256 + b 0)/16
  let v := wide u (b 1) (rv.left (b 1) 8) (b 1 * 256 + b 0) low 3
  let stored := storeLE (consume m input src left width) 4 (lit+12) low
  have boundLow : low < 4096 := by unfold low; omega
  have second : (execute rv code (k+11) 115 u).drive (consume m input src left width) =
      (execute rv code (k+4) (if width ≠ 3 then 126 else 122) v).drive stored := by
    rw [double rv u (k+4), show u 16 = src from source, litAt, addr,
      show rv.plus src 1 = src+1 from Nat.mod_eq_of_lt (by omega), Trace.drive, read 1 (by omega)]
    dsimp only
    rw [show u 17 = b 0 from rfl, shift_join (n := 8) b0 (by omega),
      show rv.right (b 1 * 2^8 + b 0) 4 = low by
        change (b 1 * 256 + b 0) >>> 4 = _
        rw [Nat.shiftRight_eq_div_pow],
      show rv.low low = low from
        Nat.mod_eq_of_lt (by omega : low < 2^32), Trace.drive,
      show u 5 = width from size, show rv.plus 0 3 = 3 from rfl]
    split <;> rfl
  rw [second]
  have kept (i : Nat) (a : i ≠ 6) (c : i ≠ 10) (d : i ≠ 14) (e : i ≠ 17) : v i = s i := by
    simp only [v, wide, put, if_neg a, if_neg e, stable i a c d e]
  by_cases long : width = 3
  · rw [if_neg (fun h => h long)]
    have eq : count = b 2 * 4096 + low := by
      simp [count, flatCount, long, readLE, low, b, Nat.add_assoc]
      omega
    refine ⟨k, full v (b 2) (rv.left (b 2) 12) count, Nat.le_refl _, ?_, rfl, rfl, rfl, ?_⟩
    · have third : readLE stored 1 (src+2) = b 2 := by
        rw [read_same (other := consume m input src left width) _ _ (fun p _ _ =>
          store_outside _ _ _ _ _ (by omega)), read 2 (by omega)]
      rw [triple, show v 16 = src from source, show v 13 = lit from record, addr,
        show rv.plus src 2 = src+2 from Nat.mod_eq_of_lt (by omega), Trace.drive, third]
      dsimp only
      rw [show v 17 = low from rfl, shift_join (n := 12) boundLow (by omega),
        show b 2 * 2^12 + low = count from eq.symm,
        show rv.low count = count from Nat.mod_eq_of_lt (by omega : count < 2^32), Trace.drive]
      unfold stored
      rw [overwrite]
    · intro i a c d g e
      simp only [full, put, if_neg g, if_neg e, kept i a c d e]
  · rw [if_pos long]
    have eq : count = low := by
      simp [count, flatCount, show width = 2 by omega, readLE, low, b]
      omega
    refine ⟨k+4, v, by omega, ?_, rfl, rfl, eq.symm, fun i a c d _ e => kept i a c d e⟩
    unfold after
    rw [eq]

end RegScript.RVReadLiterals
