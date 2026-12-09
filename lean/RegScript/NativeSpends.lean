import RegScript.NativeProgram
import RegScript.CLiteralReceipt
import RegScript.CSighashReceipt

namespace RegScript.Native.Resident
open VM

/-- The same resident evaluator used for arbitrary recognized wires
discharges the literal template for every substitution and input. -/
theorem literal_iff (ctx : Context) (x y : UInt8) (stream : Bytes) (budget : UInt32)
    (lengthAt order : Nat → Nat) (payload : Nat → Bytes) (slots : Fin 7 → Bytes) (left : Nat) :
    checkWire ctx (LiteralReceipt.program x y) (initial stream budget lengthAt order payload slots) =
      some (some (.normal left)) ↔ stream = [x,y] ∧ budget.toNat = left + 3 := by
  rw [checkWire_program _ _ _ _ _ _ _ (LiteralReceipt.scanned x y) (by rfl), Option.some.injEq]
  exact LiteralReceipt.leaf_iff ..

/-- The template commits to the callback value at the initial site across
all resident register bytes, cache contents, and substituted digest bytes. -/
theorem sighash_iff (ctx : Context) (flag : UInt8) (literal stream : Bytes)
    (width : literal.length = 32) (budget : UInt32) (lengthAt order : Nat → Nat)
    (payload : Nat → Bytes) (slots : Fin 7 → Bytes) (left : Nat) :
    checkWire ctx (SighashReceipt.program flag literal) (initial stream budget lengthAt order payload slots) =
      some (some (.normal left)) ↔ CCrypto.sighashSlot flag < 7 ∧
      ctx.sighash 0xffffffff flag = some literal ∧ stream = [] ∧ budget.toNat = left + SighashReceipt.spent := by
  rw [checkWire_program _ _ _ _ _ _ _ (SighashReceipt.scan_program flag literal width) (by rfl),
    Option.some.injEq]
  exact SighashReceipt.leaf_iff ctx flag literal stream width budget.toNat left

end RegScript.Native.Resident
