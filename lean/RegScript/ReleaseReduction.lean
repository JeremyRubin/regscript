import RegScript.Common

namespace RegScript.ReleaseReduction

inductive Mode where
  | l1 | l0 | l2sq | linf | dot | hamming
  deriving DecidableEq

def decode : Nat → Option Mode
  | 0 => some .l1
  | 1 => some .l0
  | 2 => some .l2sq
  | 3 => some .linf
  | 4 => some .dot
  | 5 => some .hamming
  | _ => none

def step (mode : Mode) (acc : Nat) (pair : UInt8 × UInt8) : Nat :=
  let x := pair.1.toNat
  let y := pair.2.toNat
  let diff := (x-y)+(y-x)
  match mode with
  | .l1 => acc + diff
  | .l0 => acc + if x = y then 0 else 1
  | .l2sq => acc + diff * diff
  | .linf => max acc diff
  | .dot => acc + x * y
  | .hamming => acc + ((List.range 8).filter fun i => (x ^^^ y).testBit i).length

/-- Uniform upper bounds for vectors of at most n bytes. -/
def limit (n : Nat) : Mode → Nat
  | .l1 => n * 255
  | .l0 => n
  | .l2sq | .dot => n * 65025
  | .linf => 255
  | .hamming => n * 8

private theorem step_bound (mode : Mode) (i acc : Nat) (pair : UInt8 × UInt8)
    (bound : acc ≤ limit i mode) : step mode acc pair ≤ limit (i+1) mode := by
  obtain ⟨x,y⟩ := pair
  have hx : x.toNat ≤ 255 := by have := x.toNat_lt; omega
  have hy : y.toNat ≤ 255 := by have := y.toNat_lt; omega
  have diff : (x.toNat-y.toNat)+(y.toNat-x.toNat) ≤ 255 := by omega
  have sq := Nat.mul_le_mul diff diff
  have prod := Nat.mul_le_mul hx hy
  have pop := List.length_filter_le (fun i => (x.toNat ^^^ y.toNat).testBit i) (List.range 8)
  rw [List.length_range] at pop
  cases mode <;> simp only [step,limit] at * <;> first | omega | split <;> omega

theorem fold_bound (mode : Mode) (pairs : List (UInt8 × UInt8)) (i acc : Nat)
    (bound : acc ≤ limit i mode) :
    pairs.foldl (step mode) acc ≤ limit (i+pairs.length) mode := by
  induction pairs generalizing i acc with
  | nil => exact bound
  | cons head tail ih =>
    rw [List.foldl_cons,List.length_cons,show i+(tail.length+1)=i+1+tail.length by omega]
    exact ih _ _ (step_bound mode i acc head bound)

/-- Every prefix fits the accumulator used by the corresponding C loop. -/
def accumulatorBits : Mode → Nat
  | .linf => 8
  | .l0 | .hamming => 16
  | .l1 | .l2sq | .dot => 32

theorem accumulator_bound (mode : Mode) (pairs : List (UInt8 × UInt8))
    (size : pairs.length ≤ 520) :
    pairs.foldl (step mode) 0 < 2 ^ accumulatorBits mode := by
  have upper := fold_bound mode pairs 0 0 (Nat.zero_le _)
  cases mode <;> simp only [limit, accumulatorBits, Nat.zero_add] at * <;> omega

/-- Splitting off a full L1 group preserves the remaining fold, including
the final short tail. -/
theorem l1_group (pairs : List (UInt8 × UInt8)) (sum : Nat) :
    (pairs.drop 16).foldl (step .l1) ((pairs.take 16).foldl (step .l1) sum) =
      pairs.foldl (step .l1) sum := by
  rw [← List.foldl_append, List.take_append_drop]

def reduce (mode : Mode) (lhs rhs : List UInt8) : Option Nat := do
  guard (lhs.length ≤ 520 ∧ rhs.length = lhs.length)
  return (lhs.zip rhs).foldl (step mode) 0

theorem bounded {mode : Mode} {lhs rhs : List UInt8} {result : Nat}
    (ok : reduce mode lhs rhs = some result) :
    result ≤ limit 520 mode ∧ result < 2^32 := by
  by_cases valid : lhs.length ≤ 520 ∧ rhs.length = lhs.length
  case neg => simp [reduce,guard,valid,failure] at ok
  simp [reduce,guard,valid] at ok
  subst result
  obtain ⟨size,same⟩ := valid
  have upper := fold_bound mode (lhs.zip rhs) 0 0 (Nat.zero_le _)
  simp only [List.length_zip,same,Nat.min_self,Nat.zero_add] at upper
  cases mode <;> simp only [limit] at * <;> omega

theorem empty (mode : Mode) : reduce mode [] [] = some 0 := by rfl

#guard reduce .l1 [0,255] [255,0] == some 510
#guard reduce .l0 [0,255] [0,0] == some 1
#guard reduce .l2sq [0,255] [255,0] == some 130050
#guard reduce .linf [7,0] [1,255] == some 255
#guard reduce .dot [255,255] [255,255] == some 130050
#guard reduce .hamming [0,255] [255,0] == some 16
#guard reduce .l1 [0,1] [0] == none
#guard reduce .dot (List.replicate 521 255) (List.replicate 521 255) == none

end RegScript.ReleaseReduction
