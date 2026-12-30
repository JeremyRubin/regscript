import VerifierDecisions
import Link.Rodata
import Link.Effects

/-! The header has been split into group and low nibble. Read the
actual target from the linked table before applying the mask test. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private def jumped (op : Alu) (v : Registers) (dest : Nat) :=
  let offset := op.left (v 6) 2
  let table := op.plus 0x1a000 (2^64-1536)
  let w := put (put (put v 6 offset) 7 0x1a000) 7 table
  put (put w 6 (op.plus table offset)) 6 (op.signed 32 dest)

private theorem jump (op : Alu) (v : Registers) :
    runSegment code op 6 (walkHeader+39) v =
      .read 4 (op.plus (op.plus (op.plus 0x1a000 (2^64-1536)) (op.left (v 6) 2)) 0) fun dest =>
        dispatch code.length (jalrTarget (op.signed 32 dest) 0) (jumped op v dest)
          (runSegment code op 0) := rfl

theorem timelock_dispatch {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    (marker : v 14 = 0x5a ∨ v 14 = 0x5b)
    (index : v 6 = 3) (low : v 8 = v 14 % 16)
    (entry : Ready s v (ptr (walkHeader+39))) (ram : Covers s m domain)
    (rom : Link.Rodata domain dataAddress rodata m) :
    ∃ t, t 10 = 2 ∧ Link.AtPC text domain s 16 (walkHeader+391) t m := by
  let target := address (walkHeader+127)
  have atGroup : Link.AtPC text domain s 6 (walkHeader+127) (jumped rv v target) m := by
    refine verifier_image.segment (by decide) entry ram ?_
    change Link.Reaches domain (runSegment code rv 6 (walkHeader+39) v) m _
    have load := rom.load (offset := 12) (n := 4) (by decide +kernel)
    have slot : rv.plus (rv.plus (rv.plus 0x1a000 (2^64-1536)) (rv.left (v 6) 2)) 0 =
        dataAddress+12 := by rw [index]; decide
    rw [jump, slot]
    refine Link.Reaches.load load.1 (load.2.trans effect_table.2) ?_
    dsimp only
    rw [show jalrTarget (rv.signed 32 (address (walkHeader+127))) 0 = target by rfl]
    unfold target
    rw [dispatch_zero]
    exact ⟨trivial, rfl⟩
  obtain ⟨t, final, result⟩ := timelock_markers (jumped rv v target) (v 14) marker rfl low
  exact ⟨t, result, atGroup.then_tail verifier_image (by decide) final⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
