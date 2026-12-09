import RegScript.CSourcePolicyExecEffects

namespace RegScript.CSource.PolicyExec
open VM MixedExec

/-- Short-circuit the selector reads before charging or writing either
operand. Unary byte operations start with a zero-length second span. -/
def inputs (e : Env σ) (s : State σ) (ord : Option UInt8) (binary : Bool)
    (k : Operand.Borrow → Operand.Borrow → State σ → Option α) :=
  withOperand e.fetch e s ord fun x first =>
    if binary then withOperand e.fetch e first ord fun y next => k x y next
    else k x (.array [] 0 0) first

theorem inputs_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (binary : Bool)
    (a b : UInt8) (tail : Bytes) {sizeMax budget : Nat} (good : Valid e s sizeMax budget)
    (wire : s.code.unread e.program = (if binary then [a,b] else [a]) ++ tail)
    (k : Operand.Borrow → Operand.Borrow → State σ → Option α)
    (f : Bytes → Bytes → Option β) (rel : α → β → Prop)
    (next : ∀ (r : Reader) (x y : Operand.Borrow) (bx bys : Bytes),
      r.unread e.program = tail → Valid e {s with code := r} sizeMax budget →
      x.valid s.cells.memory → y.valid s.cells.memory →
      x.bytes s.cells.memory = bx → y.bytes s.cells.memory = bys →
      bx.length ≤ 520 → bys.length ≤ 520 → (binary = false → bys = []) →
      Option.Rel rel (k x y {s with code := r}) (f bx bys)) :
    Option.Rel rel (inputs e s ord binary k) (do
      let x ← (view e s).source (ord.map UInt8.toNat) a
      let y ← if binary then (view e s).source (ord.map UInt8.toNat) b else some []
      f x y) := by
  cases binary with
  | false =>
    simp only [inputs, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_some]
    apply withOperand_eq e.fetch e s ord e.sized good wire
    intro code x bx rest valid vx ex bound
    exact next code x (.array [] 0 0) bx [] rest valid vx (by simp [Operand.Borrow.valid]) ex rfl bound (by decide) (by simp)
  | true =>
    simp only [inputs, ↓reduceIte, bind]
    apply withOperand_eq e.fetch e s ord e.sized good wire
    intro first x bx rest valid vx ex bound
    apply withOperand_eq e.fetch e {s with code := first} ord e.sized valid rest
    intro code y bys rest valid vy ey boundY
    exact next code x y bx bys rest valid vx vy ex ey bound boundY (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem spanUnits_pair (abi : Charge.SizeABI) (n : Nat) (bounded : n ≤ 1040) :
    Charge.spanUnits abi n 8 = units n := by
  have t : ∀ i : Fin 1041, Charge.spanUnits .word32 i.val 8 = units i.val ∧
      Charge.spanUnits .word64 i.val 8 = units i.val := by decide +kernel
  have p := t ⟨n, by omega⟩
  cases abi with | word32 => exact p.1 | word64 => exact p.2

end RegScript.CSource.PolicyExec
