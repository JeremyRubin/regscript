import ExecProductMulCode
import RegScript.CPolicyArithmetic

/-! MULHU on the two shifted operands gives the complete low-limb
  product. After normalizing the shifts and operand order, the
  existing highWord theorem identifies the two carries. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open VM.CPolicyArithmetic

def lowLimb (op : Alu) (x : Nat) := op.right (op.left x 32) 32

def upper (op : Alu) (x y : Nat) :=
  let al := lowLimb op x
  let ah := op.right x 32
  let bl := lowLimb op y
  let bh := op.right y 32
  let ll := op.mulHigh (op.left y 32) (op.left x 32)
  let mid := op.plus (op.right ll 32) (op.mul bl ah)
  let sum := op.plus (op.right mid 32) (op.mul bh ah)
  op.plus sum (op.right (op.plus (lowLimb op mid) (op.mul bh al)) 32)

private theorem lowLimb.eq (x : Nat) : lowLimb rv x = x % 2^32 := by
  change (slli x 32) >>> 32 = _
  rw [slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (2:Nat)^64 = 2^32 * 2^32 by decide, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by decide)]

private theorem shifted (x y : Nat) :
    rv.mulHigh (rv.left y 32) (rv.left x 32) = rv.mul (x % 2^32) (y % 2^32) := by
  have bound : (x % 2^32) * (y % 2^32) < 2^32 * 2^32 :=
    Nat.mul_lt_mul_of_lt_of_lt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  change (slli y 32 * slli x 32) / 2^64 = ((x % 2^32) * (y % 2^32)) % 2^64
  rw [slli, slli, Nat.shiftLeft_eq, Nat.shiftLeft_eq, show (2:Nat)^64 = 2^32 * 2^32 by decide,
    Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mul_mul_mul_comm,
    Nat.mul_div_cancel _ (by decide), Nat.mod_eq_of_lt bound, Nat.mul_comm]

private theorem plus_comm (x y : Nat) : rv.plus x y = rv.plus y x :=
  congrArg (· % 2^64) (Nat.add_comm x y)

private theorem mul_comm (x y : Nat) : rv.mul x y = rv.mul y x :=
  congrArg (· % 2^64) (Nat.mul_comm x y)

theorem upper.eq (x y : UInt64) : upper rv x.toNat y.toNat = x.toNat * y.toNat / 2^64 := by
  rw [← highWord_correct]
  unfold upper
  simp only [lowLimb.eq, shifted]
  rw [mul_comm (y.toNat % 2^32), plus_comm (rv.right _ 32) (rv.mul _ _),
    mul_comm (rv.right y.toNat 32) (rv.right x.toNat 32),
    mul_comm (rv.right y.toNat 32) (x.toNat % 2^32),
    plus_comm (rv.right _ 32) (rv.mul _ _), plus_comm (_ % 2^32) (rv.mul _ _)]
  simp only [highWord, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div,
    UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, rv, add, mul, Nat.shiftRight_eq_div_pow]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
