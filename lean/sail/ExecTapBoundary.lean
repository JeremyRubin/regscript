import ExecTapCursor

/-! Boundary conditions after all operands are available and immediately before the linked result writer. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}
  {first : Bool} {post : Cpu → Prop} {raw : RAM} {len depth cap count : Nat}
  {siblings : List Bytes}
  {row storage offset : Nat}
  {d : Ring}

structure Input (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (p : Nat) (xs : Bytes) (id n : Nat) : Prop extends Frame domain v w pc m where
  state : w 9 = v 10
  dst : w 8 = v 12
  node : Node domain (base v) m p xs
  bank : readLE m 1 (base v+151) = id
  count : readLE m 8 (base v+136) = n

structure Output (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (p : Nat) (xs : Bytes) : Prop extends Frame domain v w pc m where
  state : w 9 = v 10
  dst : w 8 = v 12
  value : w 12 = p
  size : w 13 = xs.length
  len : xs.length = 32
  src : SourceOp.Borrow domain m p xs
  separate : p+32 ≤ base v-720 ∨ base v+33 ≤ p

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
