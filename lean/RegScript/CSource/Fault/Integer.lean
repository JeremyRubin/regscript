import RegScript.Verifier.IR

/-! Integer evaluation for the release LP64 target. The IR carries Clang's
operand conversions. Values here are mathematical integers, with `none`
for unsupported types, malformed operands or undefined arithmetic. Signed
conversion uses two's complement and signed right shift is arithmetic. -/
namespace RegScript.CSource.Fault.Integer
open RestrictedC.Verifier (Ty)

structure Format where
  bits : Nat
  signed : Bool

def layout : Ty → Option Format
  | "_Bool" | "bool" | "const bool" => some ⟨1,false⟩
  | "uint8_t" | "const uint8_t" => some ⟨8,false⟩
  | "uint16_t" | "const uint16_t" => some ⟨16,false⟩
  | "int16_t" | "const int16_t" => some ⟨16,true⟩
  | "int" | "int32_t" => some ⟨32,true⟩
  | "unsigned int" | "uint32_t" | "Outcome" | "RsWorkspaceError"
  | "const unsigned int" | "const uint32_t" | "const RsWorkspaceError" => some ⟨32,false⟩
  | "long" | "long long" | "int64_t" => some ⟨64,true⟩
  | "unsigned long" | "unsigned long long" | "uint64_t" | "size_t" | "const size_t" => some ⟨64,false⟩
  | _ => none

def numeric (t : Ty) := (layout t).isSome

def Format.min (f : Format) : Int := if f.signed then -(2^(f.bits-1)) else 0
def Format.limit (f : Format) : Int := if f.signed then 2^(f.bits-1) else 2^f.bits
def Format.Fits (f : Format) (x : Int) := f.min ≤ x ∧ x < f.limit
instance (f : Format) (x : Int) : Decidable (f.Fits x) := by unfold Format.Fits; infer_instance

def Format.convert (f : Format) (x : Int) : Int :=
  if f.signed then x.bmod (2^f.bits)
  else if f.bits == 1 then (x != 0).toInt else x % 2^f.bits

def cast (t : Ty) (x : Int) := (layout t).map (·.convert x)

/-- Arithmetic overflow is defined only for unsigned operands. -/
private def Format.result (f : Format) (z : Int) : Option Int :=
  if f.signed then if f.Fits z then some z else none
  else some (f.convert z)

/-- For comparisons `t` is the common operand type. Shift counts keep
their own promoted type. Logical operators consume truth values after
the caller has selected which operands to evaluate. -/
def binary (op : String) (t : Ty) (x y : Int) : Option Int := do
  let f ← layout t
  match op with
  | "&&" => return ((x != 0) && (y != 0)).toInt
  | "||" => return ((x != 0) || (y != 0)).toInt
  | "<<" =>
    guard (f.Fits x ∧ 0 ≤ y ∧ y < f.bits ∧ (f.signed = true → 0 ≤ x))
    f.result (x * 2^y.toNat)
  | ">>" =>
    guard (f.Fits x ∧ 0 ≤ y ∧ y < f.bits)
    return x >>> y.toNat
  | _ =>
    guard (f.Fits x ∧ f.Fits y)
    match op with
    | "+" => f.result (x + y)
    | "-" => f.result (x - y)
    | "*" => f.result (x * y)
    | "/" | "%" =>
      guard (y ≠ 0 ∧ ¬(f.signed = true ∧ x = f.min ∧ y = -1))
      return if op == "/" then x.tdiv y else x.tmod y
    | "&" => return f.convert ((BitVec.ofInt f.bits x &&& BitVec.ofInt f.bits y).toNat : Int)
    | "|" => return f.convert ((BitVec.ofInt f.bits x ||| BitVec.ofInt f.bits y).toNat : Int)
    | "^" => return f.convert ((BitVec.ofInt f.bits x ^^^ BitVec.ofInt f.bits y).toNat : Int)
    | "==" => return (x == y).toInt
    | "!=" => return (x != y).toInt
    | "<" => return (decide (x < y)).toInt
    | "<=" => return (decide (x ≤ y)).toInt
    | ">" => return (decide (x > y)).toInt
    | ">=" => return (decide (x ≥ y)).toInt
    | _ => none

def compound : String → Option String
  | "+=" => some "+" | "-=" => some "-" | "&=" => some "&" | "|=" => some "|"
  | "<<=" => some "<<" | ">>=" => some ">>"
  | _ => none

/-- Check the computation in Clang's promoted type before narrowing
the result to the type of the modified object. -/
def update (op : String) (t promoted : Ty) (x y : Int) : Option Int := do
  let f ← layout t
  guard (f.Fits x)
  let lhs ← cast promoted x
  let symbol ← compound op
  return f.convert (← binary symbol promoted lhs y)

/-- For both prefix and postfix forms return the value to store. The
postfix expression itself yields the original operand. -/
def unary (op : String) (t : Ty) (x : Int) : Option Int := do
  let f ← layout t
  if op == "!" then return (x == 0).toInt
  guard (f.Fits x)
  match op with
  | "++" | "--" =>
    update (if op == "++" then "+=" else "-=") t (if f.bits < 32 then "int" else t) x 1
  | "-" => f.result (-x)
  | "~" => return f.convert (-x - 1)
  | _ => none

/-- The argument of __builtin_clz has type unsigned int. -/
def clz (x : Int) : Option Int := do
  guard (0 < x ∧ x < 2^32)
  return 31 - (x.toNat.log2 : Int)

theorem Format.convert_fits (f : Format) (x : Int) : f.Fits (f.convert x) := by
  rcases f with ⟨n, _ | _⟩
  · by_cases h : n = 1
    · simp [h,Fits,min,limit,convert,Bool.toInt]
      cases (x != 0) <;> decide
    have pos : (0 : Int) < 2^n := Int.pow_pos (by decide)
    simpa [h,Fits,min,limit,convert] using And.intro (Int.emod_nonneg x (Int.ne_of_gt pos))
      (Int.emod_lt_of_pos x pos)
  · have lo := Int.le_bmod (x := x) (Nat.two_pow_pos n)
    have hi := Int.bmod_lt (x := x) (Nat.two_pow_pos n)
    cases n <;> simp [Fits,min,limit,convert,Nat.pow_succ] at * <;> omega

private theorem result_iff (f : Format) (z : Int) :
    (f.result z).isSome ↔ (f.signed = true → f.Fits z) := by
  unfold Format.result
  by_cases hs : f.signed <;> by_cases hz : f.Fits z <;> simp [hs,hz]

private theorem guarded_iff (p : Prop) [Decidable p] (k : Unit → Option Int) :
    ((guard p : Option Unit).bind k).isSome ↔ p ∧ (k ()).isSome := by
  by_cases hp : p <;> simp [guard,hp] <;> rfl

section
variable {t : Ty} {f : Format} {x y : Int} (typed : layout t = some f) (hx : f.Fits x)
include typed hx

theorem arithmetic_iff (hy : f.Fits y) :
    ((binary "+" t x y).isSome ↔ (f.signed = true → f.Fits (x + y))) ∧
    ((binary "-" t x y).isSome ↔ (f.signed = true → f.Fits (x - y))) ∧
    ((binary "*" t x y).isSome ↔ (f.signed = true → f.Fits (x * y))) ∧
    ((unary "-" t x).isSome ↔ (f.signed = true → f.Fits (-x))) := by
  simp [binary,unary,typed,guarded_iff,hx,hy,result_iff]

theorem division_iff (hy : f.Fits y) :
    ((binary "/" t x y).isSome ↔ y ≠ 0 ∧ ¬(f.signed = true ∧ x = f.min ∧ y = -1)) ∧
    ((binary "%" t x y).isSome ↔ y ≠ 0 ∧ ¬(f.signed = true ∧ x = f.min ∧ y = -1)) := by
  simp [binary,typed,guarded_iff,hx,hy]

theorem shift_iff (y : Int) :
    ((binary "<<" t x y).isSome ↔
      0 ≤ y ∧ y < f.bits ∧ (f.signed = true → 0 ≤ x ∧ f.Fits (x * 2^y.toNat))) ∧
    ((binary ">>" t x y).isSome ↔ 0 ≤ y ∧ y < f.bits) := by
  simp [binary,typed,guarded_iff,hx,result_iff,and_assoc,imp_and]

theorem update_eq {op symbol : String} {p : Ty} {g : Format} (y : Int)
    (h : compound op = some symbol) (promoted : layout p = some g) :
    update op t p x y = (binary symbol p (g.convert x) y).map f.convert := by
  simp [update,typed,guard,hx,cast,promoted,h,Option.map_eq_bind]
  rfl

end

theorem clz_iff (x : Int) : (clz x).isSome ↔ 0 < x ∧ x < 2^32 := by
  simp [clz,guarded_iff]

theorem clz_range {x n : Int} (h : clz x = some n) : 0 ≤ n ∧ n < 32 := by
  have valid := (clz_iff x).mp (by simp [h])
  have bound : x.toNat.log2 < 32 := (Nat.log2_lt (by omega)).mpr (by omega)
  simp only [clz,guard,if_pos valid,Option.pure_def,bind,Option.bind,Option.some.injEq] at h
  omega

/-- The signed quotient overflow also invalidates remainder, even though
the mathematical remainder would be zero. -/
theorem division_overflow :
    binary "/" "int64_t" (-(2^63)) (-1) = none ∧
    binary "%" "int64_t" (-(2^63)) (-1) = none ∧
    binary "%" "int64_t" (-5) 2 = some (-1) ∧
    binary "/" "int64_t" (-5) 2 = some (-2) := by decide

theorem shift_edges :
    binary ">>" "int" (-5) 1 = some (-3) ∧
    binary "<<" "int" (-1) 0 = none ∧
    binary "<<" "uint32_t" 1 31 = some (2^31) ∧
    binary "<<" "uint32_t" 1 32 = none ∧
    binary ">>" "uint32_t" 1 (-1) = none := by decide

/-- The same byte and count can overflow a signed computation or
produce a defined unsigned value that narrows to zero. -/
theorem promoted_updates :
    unary "++" "uint8_t" 255 = some 0 ∧
    unary "++" "int" (2^31-1) = none ∧
    update "<<=" "uint8_t" "int" 1 8 = some 0 ∧
    update "<<=" "uint8_t" "int" 1 31 = none ∧
    update "<<=" "uint8_t" "unsigned int" 1 31 = some 0 := by decide

end RegScript.CSource.Fault.Integer
