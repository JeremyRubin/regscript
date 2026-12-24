import Std

/-! Arithmetic invariants of the packed RegScript wire format. -/

namespace RegScript.Packed

/-- Counts exclude the implicit queue. The contribution occupies bit seven
and is read before the optional second count byte. -/
def encodeCounts (regions routines : Nat) : Nat × Option Nat :=
  if regions < 8 ∧ routines < 8 ∧ (regions ≠ 7 ∨ routines ≠ 7) then
    (regions + 8 * routines, none)
  else (63 + regions, some routines)

def decodeCounts (h : Nat) (extra : Option Nat) : Option (Nat × Nat) :=
  match extra with
  | none => if h < 63 then some (h % 8, h / 8) else none
  | some r =>
    if 63 ≤ h ∧ h < 128 ∧ r < 256 ∧ (h ≥ 71 ∨ r ≥ 8 ∨ (h = 70 ∧ r = 7)) then
      some (h - 63, r)
    else none

theorem counts_roundtrip {banks routines : Nat} (hb : banks ≤ 64) (hr : routines ≤ 255) :
    let fields := encodeCounts banks routines
    fields.1 < 128 ∧ decodeCounts fields.1 fields.2 = some (banks, routines) := by
  simp only [encodeCounts]
  split <;> simp only [decodeCounts] <;> split <;> simp <;> omega

theorem counts_canonical {h banks routines : Nat} {extra : Option Nat}
    (ok : decodeCounts h extra = some (banks, routines)) :
    banks ≤ 64 ∧ routines ≤ 255 ∧ encodeCounts banks routines = (h, extra) := by
  cases extra <;> simp only [decodeCounts] at ok <;> split at ok <;>
    simp at ok <;> unfold encodeCounts <;> split <;> simp <;> omega

local notation "base" => (18446744073709551616 : Nat)

/-- Two independent addends can both be maximum words. -/
theorem muladd_fits (a b c d : UInt64) :
    a.toNat * b.toNat + c.toNat + d.toNat < base * base := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  have := Nat.mul_le_mul (show a.toNat ≤ base - 1 by omega)
    (show b.toNat ≤ base - 1 by omega)
  omega

/-- Add a low word and carry into the high word using unsigned comparison. -/
theorem add_carry (x y : Nat) (hy : y < base) :
    x / base + (if (x % base + y) % base < x % base then 1 else 0) =
      (x + y) / base := by
  split <;> omega

theorem muladd_high (a b c d : UInt64) :
    let p := a.toNat * b.toNat
    let s := p % base + c.toNat
    let t := s % base + d.toNat
    let hi := p / base + (if s % base < p % base then 1 else 0) +
      (if t % base < s % base then 1 else 0)
    hi = (p + c.toNat + d.toNat) / base ∧ hi < base := by
  have first := add_carry (a.toNat * b.toNat) c.toNat c.toNat_lt
  have second := add_carry (a.toNat * b.toNat + c.toNat) d.toNat d.toNat_lt
  have bound := muladd_fits a b c d
  dsimp only
  rw [first]
  simp only [Nat.mod_add_mod] at second ⊢
  omega

inductive Reduction where
  | l1 | l0 | l2sq | linf | dot | hamming

private def bits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 + bits n (x / 2)

private theorem bits_bound (n x : Nat) : bits n x ≤ n := by
  induction n generalizing x with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits]
    have := ih (x / 2)
    omega

def step (mode : Reduction) (x y : UInt8) (acc : Nat) : Nat :=
  let d := (x.toNat - y.toNat) + (y.toNat - x.toNat)
  match mode with
  | .l1 => acc + d
  | .l0 => acc + if x = y then 0 else 1
  | .l2sq => acc + d * d
  | .linf => max acc d
  | .dot => acc + x.toNat * y.toNat
  | .hamming => acc + bits 8 (x ^^^ y).toNat

theorem step_bound (mode : Reduction) (x y : UInt8) (acc : Nat) :
    step mode x y acc ≤ acc + 65025 := by
  have hx : x.toNat ≤ 255 := by have := x.toNat_lt; omega
  have hy : y.toNat ≤ 255 := by have := y.toNat_lt; omega
  have hd : x.toNat - y.toNat + (y.toNat - x.toNat) ≤ 255 := by omega
  have prod := Nat.mul_le_mul hx hy
  have square := Nat.mul_le_mul hd hd
  have pop := bits_bound 8 (x ^^^ y).toNat
  cases mode <;> simp only [step] <;> try split
  all_goals omega

/-- Pairing happens after the equal-length or broadcast check. -/
def reduce (mode : Reduction) (pairs : List (UInt8 × UInt8)) : Nat :=
  pairs.foldl (fun acc p => step mode p.1 p.2 acc) 0

theorem reduce_fits (mode : Reduction) (pairs : List (UInt8 × UInt8))
    (limit : pairs.length ≤ 520) : reduce mode pairs < 2^32 := by
  have bound (xs : List (UInt8 × UInt8)) (init : Nat) :
      xs.foldl (fun acc p => step mode p.1 p.2 acc) init ≤ init + xs.length * 65025 := by
    induction xs generalizing init with
    | nil => simp
    | cons p xs ih =>
      simp only [List.foldl_cons, List.length_cons]
      have := ih (step mode p.1 p.2 init)
      have := step_bound mode p.1 p.2 init
      omega
  unfold reduce
  have := bound pairs 0
  omega

end RegScript.Packed
