import RegScript.Nano.Control.Link

namespace RegScript.NanoBase.ScheduleToken

/-- Compare pinned words most significant bit first, retaining both
continuations. Used for routine bounds and body ordering. -/
def compare (a b : Fin n → Fin m) (less ge : Body m) : (k : Nat) → k ≤ n → Body m
  | 0, _ => ge
  | k+1, bound =>
    let next := compare a b less ge k (by omega)
    let i : Fin n := ⟨k,by omega⟩
    .branch (a i) (.branch (b i) next ge) (.branch (b i) less next)

theorem compare_eq (a b : Fin n → Fin m) (less ge : Body m) (k : Nat) (bound : k ≤ n) (f : Frame m)
    (x y : Nat) (lhs : ∀ i, f (a i) = x.testBit i.val) (rhs : ∀ i, f (b i) = y.testBit i.val) :
    run (compare a b less ge k bound) f = if x%2^k < y%2^k then run less f else run ge f := by
  induction k with
  | zero => simp [compare,Nat.mod_one]
  | succ k ih =>
    have low := Nat.mod_lt x (Nat.two_pow_pos k)
    have high := Nat.mod_lt y (Nat.two_pow_pos k)
    have rx := Nat.mod_two_eq_zero_or_one (x/2^k)
    have ry := Nat.mod_two_eq_zero_or_one (y/2^k)
    rw [compare,run]
    simp only [lhs,rhs,run,ih (by omega),Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.mod_pow_succ (x := x),Nat.mod_pow_succ (x := y)]
    rcases rx with xx|xx <;> rcases ry with yy|yy <;>
      simp [xx,yy] <;> omega

end RegScript.NanoBase.ScheduleToken
