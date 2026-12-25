import ExecPolicyFrame
import RegScript.Policy

/-! The verifier table begins with the user pointer, transaction
  version, absolute lock time and sequence number. The release VM
  compares the low 32 bits of the transaction version. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

structure Input (domain : Nat → Prop) (m : RAM) (table : Nat) (ctx : VM.Context) : Prop where
  room : table+20 ≤ 2^64
  mapped : Mapped domain 20 table
  version : readLE m 4 (table+8) = (ctx.version % (2^32)).toNat
  lockTime : readLE m 4 (table+12) = ctx.lockTime.toNat
  sequence : readLE m 4 (table+16) = ctx.sequence.toNat

theorem Input.keep {domain : Nat → Prop} {m a : RAM} {table : Nat} {ctx : VM.Context}
    (h : Input domain m table ctx)
    (same : ∀ i, table+8 ≤ i → i < table+20 → a i = m i) :
    Input domain a table ctx := by
  refine ⟨h.room, h.mapped, (read_same _ _ ?_).trans h.version,
    (read_same _ _ ?_).trans h.lockTime, (read_same _ _ ?_).trans h.sequence⟩
  all_goals exact fun i lo hi => same i (by omega) (by omega)

def allows (ctx : VM.Context) (op : UInt8) (n : Nat) : Bool :=
  let l := ctx.lockTime.toNat
  let s := ctx.sequence.toNat
  match op with
  | 0x11 => s != 0xffffffff && n ≤ l && l < 500000000
  | 0x1c => s != 0xffffffff && 500000000 ≤ n && n ≤ l
  | 0x12 | 0x1d =>
    ((ctx.version % (2^32)).toNat ≥ 2 && s < 2^31) &&
      (s.testBit 22 == (op == 0x1d) && n ≤ s % 65536)
  | _ => false

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
