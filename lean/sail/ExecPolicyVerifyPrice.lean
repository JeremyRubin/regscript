import ExecPolicyVerifyExit
import WalkCharges

/-! Shared arithmetic for the remaining metered policy instructions. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand addr p len : Nat}
  {sel : UInt8} {bs : List UInt8}

open WalkBatch CSource.Charge

variable {work : Work} {n : Nat}

theorem price (value : SourceOp.Borrow domain m p bs)
    (room : v 10+352 ≤ 2^64) (clear : SourceOp.MeterClear (v 10) p bs.length) :
    units rv bs.length = VM.units bs.length := by
  have := value.room
  unfold SourceOp.MeterClear at clear
  change (add bs.length 7 >>> 3) = _
  rw [show add bs.length 7 = bs.length+7 from Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rfl

theorem addPrice (x : UInt32) (small : n < 2^32) :
    rv.low (rv.plus (rv.signed 32 x.toNat) n) = (x+n.toUInt32).toNat := by
  have := x.toNat_lt
  have cast : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt' small
  simp only [rv, add, sx, UInt32.toNat_add, cast]
  split <;> omega


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
