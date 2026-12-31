import WalkOperand

/-! Preserve the linked constant tables across operand reads. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Constants (domain : Nat → Prop) (v : Registers) (addr : Nat) (data : List Nat)
    (m : RAM) : Prop extends Link.Rodata domain addr data m where
  covers : addr ≤ 0x1b4d0 ∧ 0x1b6f4 ≤ addr+data.length
  stack : addr+data.length ≤ v 2-4000 ∨ v 2 ≤ addr
  cursor : addr+data.length ≤ v 12+16 ∨ v 12+24 ≤ addr

variable {domain : Nat → Prop} {v : Registers} {pc p len pos addr start : Nat}
  {m a c : RAM} {s : Cpu} {text bytes : List Nat} {bs wire : List UInt8} {b : UInt8}
  {l : Base.Site}

theorem Outside.trans (ab : Outside v a m) (bc : Outside v m c) : Outside v a c :=
  fun i stack cursor => (ab i stack cursor).trans (bc i stack cursor)

theorem Caller.consumedOutside (h : Caller domain v pc p len) :
    Outside v (consumed v len b bs m) m := by
  intro i stack cursor
  rw [consumed, OperandReader.advance, store_outside _ _ _ _ _ cursor]
  apply Spill.untouched_byte
  intro x mem
  have := spills x mem
  have := h.top
  have := h.room
  omega

theorem Constants.keep (rom : Constants domain v addr bytes m) (same : Outside v a m) :
    Constants domain v addr bytes a := by
  refine ⟨⟨rom.mapped, ?_⟩, rom.covers, rom.stack, rom.cursor⟩
  intro i bound
  have := rom.stack
  have := rom.cursor
  exact (same _ (by omega) (by omega)).trans (rom.bytes i bound)

theorem Constants.safe (rom : Constants domain v addr bytes m) :
    0x1b6f4 ≤ v 2-4000 ∨ v 2 ≤ 0x1b6e4 := by
  have := rom.stack
  have := rom.covers
  omega


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
