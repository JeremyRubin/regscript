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
  let offset := op.left (v 10) 2
  let table := op.plus 0x1c000 (2^64-864)
  let w := put (put (put v 10 offset) 11 0x1c000) 11 table
  put (put (put w 10 (op.plus table offset)) 11 (op.signed 32 dest)) 10 (op.plus 0 2)

private theorem jump (op : Alu) (v : Registers) :
    runSegment code op 7 (walkStep+82) v =
      .read 4 (op.plus (op.plus (op.plus 0x1c000 (2^64-864)) (op.left (v 10) 2)) 0) fun dest =>
        dispatch code.length (jalrTarget (op.signed 32 dest) 0) (jumped op v dest)
          (runSegment code op 0) := rfl

theorem timelock_dispatch {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    (marker : v 15 = 0x5a ∨ v 15 = 0x5b)
    (index : v 10 = 3) (low : v 13 = v 15 % 16)
    (entry : Ready s v (ptr (walkStep+82))) (ram : Covers s m domain)
    (rom : Link.Rodata domain dataAddress rodata m) :
    ∃ t, t 10 = 2 ∧ Link.AtPC text domain s 20 (walkStep+170) t m := by
  let target := address (walkStep+179)
  have atGroup : Link.AtPC text domain s 7 (walkStep+179) (jumped rv v target) m := by
    refine verifier_image.segment (by decide) entry ram ?_
    change Link.Reaches domain (runSegment code rv 7 (walkStep+82) v) m _
    have load := rom.load (offset := 12) (n := 4) (by decide +kernel)
    have slot : rv.plus (rv.plus (rv.plus 0x1c000 (2^64-864)) (rv.left (v 10) 2)) 0 =
        dataAddress+12 := by rw [index]; decide
    rw [jump, slot]
    refine Link.Reaches.load load.1 (load.2.trans effect_table.2) ?_
    dsimp only
    rw [show jalrTarget (rv.signed 32 (address (walkStep+179))) 0 = target by rfl]
    unfold target
    rw [dispatch_zero]
    exact ⟨trivial, rfl⟩
  obtain ⟨t, final, result⟩ := timelock_markers (jumped rv v target) (v 15) marker rfl low
  exact ⟨t, result, atGroup.then_tail verifier_image (by decide) final⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
