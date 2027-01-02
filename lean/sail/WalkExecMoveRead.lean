import WalkExecMoveCall

/-! Consume a packed kind after charging its header and preserve
  all remaining operands at the selected route. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc p len start byte policy fuel : Nat} {b : UInt8} {bs : List UInt8}

theorem moveRoute (family : b.toNat / 16 = 11) : handler b = 245 := by
  have ne : b ≠ 0x50 := (no_control (b := b) (by rw [family]; decide)).1
  have ff : b ≠ 0xcf := no_cf (b := b) (by rw [family]; decide)
  rw [handler, if_neg ne, if_neg (no_extended (by rw [family]; decide) ff), family]
  rfl

theorem movePending (family : b.toNat / 16 = 11) : Pending b := by
  unfold Pending
  rw [moveRoute family]
  decide

theorem notExtended {kind : UInt8} (live : PackedPolicy.target kind ≠ 144) :
    ¬ PackedPolicy.extensionKind kind := by
  rintro (rfl | rfl) <;> exact live (by decide)

theorem MoveCode.readKind {kind : UInt8} (code : MoveCode text start byte policy)
    (hit : AtHandler text domain s start pc v (fetched v p len b (kind::bs)) m (handler b))
    (caller : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (kind::bs))
    (family : b.toNat / 16 = 11) (other : ¬ PackedPolicy.extensionKind kind) :
    ∃ a, Outside v a m ∧ OperandReader (v 12) p len a bs ∧
      PackedPolicy.At text domain s v pc start b kind a (PackedPolicy.target kind) := by
  have ne : b ≠ 0x50 := (no_control (b := b) (by rw [family]; decide)).1
  have ff : b ≠ 0xcf := no_cf (b := b) (by rw [family]; decide)
  rw [moveRoute family] at hit
  obtain ⟨_, _, keep, frame, first⟩ := hit
  obtain ⟨mode, rd, _, dst, machine, _⟩ := keep.fields caller ne (no_extended (by rw [family]; decide) ff)
  have read := code.read.read code.leaf code.exit first frame caller input
    (m := m) (fun _ _ _ => rfl) (by decide) (b := b)
    dst mode rd machine
  obtain ⟨_, _, a, live, same, data, out, dst, mode, machine, rd, next⟩ := read
  exact ⟨a, same, data, code.switch.run code.exit.image next live caller out dst mode machine rd other⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
