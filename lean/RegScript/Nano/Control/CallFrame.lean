import RegScript.Nano.Control.Link
import RegScript.ReleaseControl

namespace RegScript.NanoBase.CallFrame
def compare (a b : Fin n → Fin m) : (k : Nat) → k ≤ n → Body m
  | 0, _ => .reject
  | k+1, bound =>
    let next := compare a b k (by omega)
    let i : Fin n := ⟨k,by omega⟩
    .branch (a i) (.branch (b i) next .reject) (.branch (b i) .skip next)

theorem compare_eq (a b : Fin n → Fin m) (k : Nat) (bound : k ≤ n) (f : Frame m)
    (x y : Nat) (lhs : ∀ i, f (a i) = x.testBit i.val) (rhs : ∀ i, f (b i) = y.testBit i.val) :
    run (compare a b k bound) f = if x%2^k < y%2^k then some f else none := by
  induction k with
  | zero => simp [compare,run,Nat.mod_one]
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

/-- Compare a zero-extended byte with the directory count. Counts at or
above 256 admit every byte and have the same nine-bit representation. -/
private def numberPin (i : Fin 9) : Fin 19 := ⟨i.val,by omega⟩
private def countPin (i : Fin 9) : Fin 19 := ⟨9+i.val,by omega⟩

def body : Body 19 :=
  .branch 18 .reject (compare numberPin countPin 9 (Nat.le_refl _))

def inputFrame (count : Nat) (mode : Bool) (id : UInt8) : Frame 19 := fun j =>
  if j.val < 9 then id.toNat.testBit j.val
  else if j.val < 18 then (min count 256).testBit (j.val-9)
  else mode

theorem body_eq (count : Nat) (mode : Bool) (id : UInt8) :
    run body (inputFrame count mode id) =
      if !mode ∧ id.toNat < count then some (inputFrame count mode id) else none := by
  let f := inputFrame count mode id
  have lhs : ∀ i, f (numberPin i) = id.toNat.testBit i.val := by
    intro i
    simp [f,inputFrame,numberPin,i.isLt]
  have rhs : ∀ i, f (countPin i) = (min count 256).testBit i.val := by
    intro i
    simp [f,inputFrame,countPin,show ¬9+i.val < 9 by omega,show 9+i.val < 18 by omega]
  have small := id.toNat_lt
  have bound : id.toNat % 2^9 < min count 256 % 2^9 ↔ id.toNat < count := by omega
  have flag : inputFrame count mode id 18 = mode := rfl
  rw [body,run,flag]
  unfold f at lhs rhs
  cases mode
  · rw [if_neg (by decide),compare_eq _ _ _ _ _ _ _ lhs rhs]
    simp [bound]
  · rfl

def read (count : Nat) (mode : Bool) (bs : List UInt8) : Option ReleaseControl.Frame := do
  let id :: rest := bs | none
  let _ ← run body (inputFrame count mode id)
  return .special (.call id.toNat) rest

theorem read_eq (d : ReleaseControl.Directory) (mode : Bool) (loops : Nat) (bs : List UInt8) :
    read d.routines.length mode bs = ReleaseControl.frame d mode loops 0x5c bs := by
  cases bs with
  | nil => cases mode <;> rfl
  | cons id rest =>
    cases mode <;> by_cases ok : id.toNat < d.routines.length <;>
      simp [read,body_eq,ReleaseControl.frame,guard,ok,failure]

#guard match read 129 false [128,1] with
  | some (.special (.call 128) [1]) => true
  | _ => false
#guard (read 128 false [128,1]).isNone
#guard (read 1 true [0]).isNone
#guard (read 1 false []).isNone

end RegScript.NanoBase.CallFrame
