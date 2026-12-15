import RegScript.FourHNativeCopy
import RegScript.FourHWire

/-! Clang evaluates the native constexpr base arrays, including their
template instantiations. The independent wire specification computes
bases by summing powers of two over its own width arrays. -/
namespace RegScript.FourHNative

private def constArray (name file : String) : IO (Array Nat) := do
  let dump ← cppAst "-ast-dump" name file
  unless dump.startsWith ("Dumping (anonymous namespace)::" ++ name ++ ":\n") do
    throw <| IO.userError s!"expected a unique 4h constant array {name}"
  let mut size := none
  let mut values := #[]
  for line in dump.splitOn "\n" do
    if let [_,suffix] := line.splitOn "field: Array size=" then
      if size.isSome then throw <| IO.userError s!"multiple 4h arrays in {name}"
      size := suffix.toNat?
    if let [_,suffix] := (line.replace "element: " "elements: ").splitOn "elements: " then
      for value in suffix.splitOn ", " do
        let some n := (value.dropPrefix? "Int ").bind (·.toString.toNat?)
          | throw <| IO.userError s!"nonintegral 4h element in {name}"
        values := values.push n
  unless size = some values.size ∧ values.size > 0 do
    throw <| IO.userError s!"partial Clang constant array {name}"
  return values

elab "fourHConst!" name:str : term => do
  return Lean.toExpr (← constArray name.getString (← Lean.getFileName))

def nativeLengthSlots := (fourHConst! "LENGTH_BASE").zip (fourHConst! "LENGTH_BITS")
def nativeDistanceSlots := (fourHConst! "DIST_BASE").zip (fourHConst! "DIST_BITS")

theorem native_slots :
    nativeLengthSlots = FourHWire.lengths ∧ nativeDistanceSlots = FourHWire.distances := by
  decide +kernel

private def within (lo hi maxBits : Nat) (p : Nat × Nat) :=
  decide (lo ≤ p.1 ∧ p.1 + (2^p.2-1) ≤ hi ∧ p.2 ≤ maxBits)

private theorem limits :
    nativeLengthSlots.all (within 3 65538 15) ∧
    nativeDistanceSlots.all (within 1 4194304 21) := by decide +kernel

/-- Even a partially read field produces an in-range interim value;
the sticky reader flag ultimately rejects the entire candidate. -/
theorem length_bounds {i base bits v : Nat} (slot : nativeLengthSlots[i]? = some (base,bits))
    (field : v < 2^bits) : 3 ≤ base+v ∧ base+v ≤ 65538 ∧ bits ≤ 15 := by
  have mem := Array.mem_of_getElem? slot
  have h := (Array.all_eq_true_iff_forall_mem.mp limits.1) _ mem
  simp [within] at h
  omega

theorem distance_bounds {i base bits v : Nat} (slot : nativeDistanceSlots[i]? = some (base,bits))
    (field : v < 2^bits) : 1 ≤ base+v ∧ base+v ≤ 4194304 ∧ bits ≤ 21 := by
  have mem := Array.mem_of_getElem? slot
  have h := (Array.all_eq_true_iff_forall_mem.mp limits.2) _ mem
  simp [within] at h
  omega

end RegScript.FourHNative
