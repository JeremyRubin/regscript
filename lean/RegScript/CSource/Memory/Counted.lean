import Std

namespace RegScript.CSource.Counted

/-- Even with no iterations left, the loop must exit through its test. -/
def loop (test step : UInt64 → UInt64 → Option UInt64) (inc : UInt64 → Option UInt64)
    (index word : UInt64) (fuel : Nat) : Option UInt64 := do
  if (← test index word) = 0 then return word
  match fuel with
  | 0 => none
  | n+1 =>
    let next ← step index word
    loop test step inc (← inc index) next n

def test (count : Nat) (j _ : UInt64) : Option UInt64 :=
  some (if decide (j < count.toUInt64) then 1 else 0)

def inc (j : UInt64) : Option UInt64 := some (j+1)

/-- Every successful iteration reads the current element. The size
bound keeps the increment representable, including the final one.
No assumption on the body is needed at or beyond the end. -/
theorem suffix (xs : List α) (count : xs.length < 2^64)
    (body : UInt64 → UInt64 → Option UInt64) (step : UInt64 → α → UInt64)
    (read : ∀ j v (h : j.toNat < xs.length), body j v = some (step v xs[j.toNat]))
    (fuel : Nat) (j v : UInt64) (len : j.toNat + fuel = xs.length) :
    loop (test xs.length) body inc j v fuel = some ((xs.drop j.toNat).foldl step v) := by
  have bound : xs.length.toUInt64.toNat = xs.length := Nat.mod_eq_of_lt count
  induction fuel generalizing j v with
  | zero =>
    have done : xs.length ≤ j.toNat := by omega
    rw [loop,List.drop_eq_nil_of_le done]
    simp [test,UInt64.lt_iff_toNat_lt,bound,Nat.not_lt.mpr done]
  | succ n ih =>
    have inside : j.toNat < xs.length := by omega
    have next : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
    have recStep := ih (j+1) (step v xs[j.toNat]) (by omega)
    rw [next] at recStep
    rw [loop,read j v inside]
    simp [test,UInt64.lt_iff_toNat_lt,bound,inside,inc]
    rw [List.drop_eq_getElem_cons inside]
    exact recStep

theorem fold (xs : List α) (count : xs.length < 2^64)
    (body : UInt64 → UInt64 → Option UInt64) (step : UInt64 → α → UInt64)
    (read : ∀ j v (h : j.toNat < xs.length), body j v = some (step v xs[j.toNat]))
    (seed : UInt64) :
    loop (test xs.length) body inc 0 seed xs.length = some (xs.foldl step seed) :=
  suffix xs count body step read xs.length 0 seed (by simp)

end RegScript.CSource.Counted
