import RegScript.CSource.Charge.Hash

namespace RegScript.CSource.Price
open RestrictedC.Pricing (Op)
open Charge (SizeABI)

attribute [local irreducible] pad

/-- CHAIN computes the product in size_t before the cast in the
compound assignment. Physical.Counter.add handles the store. -/
def chainBlocks (abi : SizeABI) (rounds n : Nat) :=
  (Op.mul.word abi.bits rounds (pad abi n)).toUInt32.toNat

theorem chainBlocks_eq (abi : SizeABI) (rounds n : Nat) (limit : rounds ≤ 255)
    (room : n ≤ 1024) : chainBlocks abi rounds n = rounds * VM.blocks n := by
  have perRound : VM.blocks n ≤ 17 := by unfold VM.blocks; omega
  have product := Nat.mul_le_mul limit perRound
  have wide : 32 ≤ abi.bits := by cases abi <;> decide
  have exactMul : Op.mul.word abi.bits rounds (VM.blocks n) = rounds * VM.blocks n :=
    (Op.mul.exact wide (by omega) (by omega) (by change rounds * VM.blocks n < 2^31; omega)).1
  rw [chainBlocks,pad_eq abi n room,exactMul]
  exact Nat.mod_eq_of_lt (by omega)

/-- Both operands in the PATH call-count increment are unsigned int. -/
def pathCalls (depth leaf : Nat) := Op.add.word 32 depth leaf

theorem pathCalls_eq (depth leaf : Nat) (levels : depth ≤ 127) (flag : leaf ≤ 1) :
    pathCalls depth leaf = depth + leaf :=
  (Op.add.exact (by decide : 32 ≤ 32) (x := depth) (y := leaf) (by omega) (by omega)
    (by change depth + leaf < 2^31; omega)).1

end RegScript.CSource.Price
