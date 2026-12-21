/-! The two permitted implementations of floor_log2. The preprocessor
chooses a whole body. Both operate on a positive 32-bit input. -/
namespace RegScript.RestrictedC

inductive HighBit where
  | subClz (top : Nat)
  | countShifts (initial amount : Nat)

def builtinLog2 : HighBit := .subClz 31
def portableLog2 : HighBit := .countShifts 0 1

private def HighBit.render : HighBit → List String
  | .subClz top => [s!"    return {top}u - (unsigned)__builtin_clz(x);"]
  | .countShifts initial amount => [
      s!"    unsigned n = {initial};",
      s!"    while (x >>= {amount}) ++n;",
      "    return n;"]

def floorLog2C := String.intercalate "\n" (
  ["static unsigned floor_log2(uint32_t x)", "{",
   "    /* All callers pass a positive value. */",
   "#if defined(__GNUC__) && UINT_MAX == 0xffffffffu && !defined(Z16_FORCE_PORTABLE)"] ++
  builtinLog2.render ++ ["#else"] ++ portableLog2.render ++ ["#endif", "}"])

/-- One unit of fuel per condition evaluation, including the final
shift to zero. Exhaustion cannot produce a successful return. -/
private def shifts (amount : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, x, n =>
    let next := x >>> amount
    if next = 0 then some n else shifts amount fuel next (n+1)

/-- The builtin counts leading zeroes of a nonzero unsigned word. -/
def HighBit.eval (p : HighBit) (x : Nat) : Option Nat :=
  match p with
  | .subClz top => if x = 0 then none else some (top - (BitVec.ofNat 32 x).clz.toNat)
  | .countShifts initial amount => shifts amount 32 x initial

private theorem clz_eq {x : Nat} (pos : 0 < x) (bound : x < 2^32) :
    31 - (BitVec.ofNat 32 x).clz.toNat = x.log2 := by
  let v := BitVec.ofNat 32 x
  have hv : v.toNat = x := Nat.mod_eq_of_lt bound
  have ne : v ≠ 0 := by intro h; simp [h] at hv; omega
  have clzLt : v.clz.toNat < 32 := BitVec.clz_lt_iff_ne_zero.mpr ne
  have lo := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) ne
  have hi := BitVec.toNat_lt_two_pow_sub_clz (x := v)
  rw [hv] at lo hi
  rw [show 32 - v.clz.toNat = 31 - v.clz.toNat + 1 by omega] at hi
  exact ((Nat.log2_eq_iff (by omega : x ≠ 0)).mpr ⟨lo, hi⟩).symm

private theorem shifts_eq {fuel x : Nat} (n : Nat) (pos : 0 < x) (fits : x.log2 < fuel) :
    shifts 1 fuel x n = some (n + x.log2) := by
  induction fuel generalizing x n with
  | zero => omega
  | succ fuel ih =>
    rw [Nat.log2_def x] at fits ⊢
    rw [shifts, Nat.shiftRight_succ, Nat.shiftRight_zero]
    by_cases small : x / 2 = 0
    · simp [small, show ¬ 2 ≤ x by omega]
    · simp only [small, if_false, show 2 ≤ x by omega, if_true] at fits ⊢
      rw [ih (n+1) (by omega) (by omega)]
      congr 1
      omega

/-- The portable loop tests its condition at most 32 times. Its counter
starts at zero, increments once per nonzero result and ends below 32. -/
theorem highBit_eq {x : Nat} (pos : 0 < x) (bound : x < 2^32) :
    builtinLog2.eval x = some x.log2 ∧ portableLog2.eval x = some x.log2 ∧ x.log2 < 32 := by
  have fits := (Nat.log2_lt (by omega : x ≠ 0)).mpr bound
  refine ⟨?_, ?_, fits⟩
  · simp only [builtinLog2, HighBit.eval, show x ≠ 0 by omega, if_false, clz_eq pos bound]
  · simpa [portableLog2, HighBit.eval] using shifts_eq 0 pos fits

end RegScript.RestrictedC
