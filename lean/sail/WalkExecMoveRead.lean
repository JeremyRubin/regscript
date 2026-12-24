import WalkExecMoveCall

/-! From the already charged packed header, consume the MOVE kind
  and reach rs_policy_op. The selector remains unread at entry. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc p len start byte policy fuel d : Nat} {b : UInt8} {bs : List UInt8}

theorem moveRoute (family : b.toNat / 16 = 11) : handler b = 270 := by
  have ne : b ≠ 0x50 := (no_control (b := b) (by rw [family]; decide)).1
  have ff : b ≠ 0xcf := no_cf (b := b) (by rw [family]; decide)
  rw [handler, if_neg ne, if_neg ff, family]
  rfl

theorem movePending (family : b.toNat / 16 = 11) (pool : d ≠ 0) : Pending d b :=
  ⟨fun h => (pool h).elim, fun _ => by rw [moveRoute family]; decide⟩

theorem MoveCode.readKind (code : MoveCode text start byte policy)
    (hit : AtHandler text domain s start pc v (fetched v p len d b (0x15::bs)) m (offset d b))
    (caller : Caller domain v pc p len) (execute : v 11 = 0)
    (input : OperandReader (v 12) p len m (0x15::bs))
    (family : b.toNat / 16 = 11) (pool : d ≠ 0) :
    ∃ k t a, Outside v a m ∧ OperandReader (v 12) p len a bs ∧
      MoveCall domain v t pc start b a ∧ Link.AtPC text domain s k policy t a := by
  have ne : b ≠ 0x50 := (no_control (b := b) (by rw [family]; decide)).1
  rw [offset, if_neg (not_or.mpr ⟨pool, ne⟩), moveRoute family] at hit
  obtain ⟨_, _, keep, frame, first⟩ := hit
  have read := code.read.read code.leaf code.exit first frame caller input
    (m := m) (fun _ _ _ => rfl) (by decide) (b := b)
    (keep 8 (by decide) (by decide) (by decide) (by decide))
    (keep 11 (by decide) (by decide) (by decide) (by decide))
    (keep 12 (by decide) (by decide) (by decide) (by decide))
    (keep 18 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨_, _, a, live, same, data, out, dst, mode, machine, rd, next⟩ := read
  have selected := code.switch.run code.exit.image next live caller out dst mode machine rd
  obtain ⟨k, t, call, done⟩ := code.transfer selected caller execute
  exact ⟨k, t, a, same, data, call, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
