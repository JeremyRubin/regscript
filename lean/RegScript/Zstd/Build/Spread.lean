import RegScript.Zstd.Build.Advance
import RegScript.Zstd.Build.Init

namespace RegScript.Zstd.BuildFse
open Prefix (checked)

/-- The signed inner test runs zero times for both zero and the
negative sentinel. Record each store in order before assigning slots. -/
private def copies (symbol : Nat) (frequency : Int) (i : Nat) (fuel : Nat) :
    Option (List Nat) := do
  if (i : Int) < frequency then
    match fuel with
    | 0 => none
    | n+1 =>
      guard (i+1 < 2^31)
      return (← checked 8 symbol) :: (← copies symbol frequency (i+1) n)
  else return []

private def enumerate (s : Nat) : List Int → Option (List Nat)
  | [] => some []
  | f :: fs => do
    let head ← copies s f 0 f.toNat
    return head ++ (← enumerate (s+1) fs)

private theorem copies_eq {s i n : Nat} {f : Int} (small : s < 53)
    (bound : f ≤ 512) (fuel : i + n = f.toNat) :
    copies s f i n = some (List.replicate n s) := by
  induction n generalizing i with
  | zero =>
    rw [copies,if_neg (by omega)]
    rfl
  | succ n ih =>
    rw [copies,if_pos (by omega)]
    simp only [guard,checked,show i+1 < 2^31 by omega,show s < 2^8 by omega,↓reduceIte,
      ih (i := i+1) (by omega),List.replicate_succ]
    rfl

private theorem enumerate_eq {s size : Nat} {freq : List Int} (cap : s + freq.length ≤ 53)
    (range : Fits freq size) (bound : size ≤ 512) :
    enumerate s freq = some (positive freq s) := by
  induction freq generalizing s with
  | nil => rfl
  | cons f fs ih =>
    have hi := (range f (by simp)).2
    have tail : Fits fs size := fun x h => range x (List.mem_cons_of_mem f h)
    simp only [List.length_cons] at cap
    rw [enumerate,copies_eq (by omega) (by omega) (by omega),
      ih (s := s+1) (by omega) tail]
    rfl

def scatter (p : Code) (size high : Nat) (freq : List Int) : Option (List (Nat × Nat)) := do
  let step ← stride size p.step
  let symbols ← enumerate 0 freq
  writes p.advance size high step p.start size symbols

/-- The concrete sequence of stores agrees with the native zip,
including the case of a table consisting entirely of rare symbols. -/
theorem scatter_eq {log : Nat} {freq : List Int} (lo : 5 ≤ log) (hi : log ≤ 9)
    (cap : freq.length ≤ 53) (range : Fits freq (2^log))
    (total : (positive freq).length + (rare freq).length = 2^log) :
    scatter code (2^log) (2^log - (rare freq).length) freq =
      some ((ZstdFse.spread log (positive freq).length).zip (positive freq)) := by
  have limit : 2^log ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  rw [scatter,stride_eq hi,enumerate_eq (by simpa) range limit]
  change writes code.advance (2^log) (2^log - (rare freq).length) (ZstdFse.step log)
    0 (2^log) (positive freq) = _
  by_cases empty : (positive freq).length = 0
  · simp [List.length_eq_zero_iff.mp empty,writes]
  have order := (ZstdFse.fill_eq lo hi total).1
  rw [ZstdFse.fill,if_neg empty] at order
  exact writes_eq hi (by omega) (by omega) order

end RegScript.Zstd.BuildFse
