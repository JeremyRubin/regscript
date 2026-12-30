import InputDebitDeque
import InputDebitReturn

/-! Follow both program price outcomes. The funded arm supplies a
  complete deque call, including stack bounds and initial counters. The
  short arm runs to the public return without inspecting any opcode. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled WalkBatch.Preflight

variable {env : Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w r : Registers}
  {base p wire len fuel slots width addr : Nat} {ticks : UInt32}
  {program : List UInt8} {bytes : List Nat}

structure DequeEntry (domain : Nat → Prop) (s : Cpu) (r t : Registers)
    (m : RAM) (base p wire slots width len fuel : Nat)
    (program : List UInt8) (ticks : UInt32) : Prop where
  hit : Link.AtPC text domain s fuel 409 t m
  input : DequeInput domain (dequeView t) t (inputBase+209) m program dataAddress rodata
    (entryWork program.length ticks) p
  space : ArenaSpace domain (dequeView t) p slots width
  stack : MoveSpace domain (dequeView t) wire program.length rodata.length p width
  gap : p+workspaceSize slots width ≤ dequeView t 2-execStackDepth ∨ base+512 ≤ p
  counters : StreamCounters (dequeView t) m len 0
  machine : t 10 = base+80
  arg : t 11 = wire
  origin : readLE m 8 (t 10+72) = wire
  programLength : readLE m 8 (t 10+80) = program.length
  outer : readLE m 1 (t 10+64) = 0
  inactive : readLE m 1 (t 10+65) = 0
  dispatches : readLE m 4 (t 10+24) = 0
  calls : readLE m 4 (t 10+28) = 0
  blocks : readLE m 4 (t 10+32) = 0
  fixed : Fixed base r t
  workspace : readLE m 8 (base+48) = p

structure Funded (domain : Nat → Prop) (s : Cpu) (r t : Registers)
    (m : RAM) (base p wire slots width len fuel : Nat)
    (program : List UInt8) (ticks : UInt32) : Prop
    extends DequeEntry domain s (args r) t m base p wire slots width len fuel program ticks where
  frame : PooledFrame domain base r m

theorem Stack.entry {pc : Nat} (h : Stack domain base r pc m) (regs : ∀ i, r i < 2^64)
    (hit : Link.AtPC text domain s fuel (inputBase+184) w m)
    (fixed : Fixed base r w)
    (loaded : w 10 = rv.signed 32 ticks.toNat)
    (fields : SetupFields m base p wire len program.length) (table : readLE m 8 (base+88) = env)
    (layout : Layout domain base env p wire slots width program dataAddress rodata m) :
    if Compute.entry program.length ≤ ticks.toNat then
      DequeEntry domain s r (debitRegs w inputBase wire program.length) (debitRAM m base program.length ticks)
        base p wire slots width len (fuel+16) program ticks
    else Link.AtPC text domain s (fuel+6) (inputBase+190) (priced rv w program.length) m := by
  have branch := input_debit.test verifier_image hit h fixed fields.size layout.short loaded
  split
  · rename_i enough
    rw [if_pos enough] at branch
    have next := input_debit.funded verifier_image branch h fixed fields.size layout.short
      loaded fields.spent fields.wire enough
    have held := fixed.debit (len := program.length) inputBase wire
    have machine := debitRegs.machine (len := program.length) fixed h inputBase wire
    have same : SetupWrites base (debitRAM m base program.length ticks) m := debitRAM.keep
    have safe := layout.keep same.frame
    have input := safe.deque (by decide +kernel) h held.sp machine
      (held.fits regs next) (dest := inputBase+209) rfl rfl
      rfl table fields.workspace enough
    obtain ⟨stack, gap⟩ := safe.moveSpace held.sp machine
    refine ⟨next, input, safe.space held.sp machine, stack, gap, ?_, machine, rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, held,
      (same.read 8 48 (by decide)).trans fields.workspaceSlot⟩
    · constructor
      · rw [input.machine, machine]
        exact (debitRAM.read 8 128 (by decide)).trans fields.length
      rw [input.machine, machine]
      exact (debitRAM.read 8 136 (by decide)).trans fields.pos
    · rw [machine]; exact (debitRAM.read 8 152 (by decide)).trans fields.program
    · rw [machine]; exact (debitRAM.read 8 160 (by decide)).trans fields.programLength
    · rw [machine]; exact (debitRAM.read 1 144 (by decide)).trans fields.ordinal
    · rw [machine]; exact (debitRAM.read 1 145 (by decide)).trans fields.inactive
    · rw [machine]; exact (debitRAM.read 4 104 (by decide)).trans fields.dispatches
    · rw [machine]; exact (debitRAM.read 4 108 (by decide)).trans fields.hashCalls
    rw [machine]; exact (debitRAM.read 4 112 (by decide)).trans fields.hashBlocks
  rename_i short
  rwa [if_neg short] at branch

theorem PooledFrame.charge (h : PooledFrame domain base r m)
    (hit : Link.AtPC text domain s fuel (inputBase+184) w m)
    (fixed : Fixed base (args r) w)
    (loaded : w 10 = rv.signed 32 ticks.toNat)
    (fields : SetupFields m base p wire len program.length) (table : readLE m 8 (base+88) = env)
    (layout : Layout domain base env p wire slots width program dataAddress rodata m) :
    if Compute.entry program.length ≤ ticks.toNat then
      Funded domain s r (debitRegs w inputBase wire program.length) (debitRAM m base program.length ticks)
        base p wire slots width len (fuel+16) program ticks
    else Rejected domain s r := by
  have branch := h.input.entry (argsFit h.caller h.regs) hit fixed loaded fields table layout
  split
  · rename_i enough
    rw [if_pos enough] at branch
    have same : SetupWrites base (debitRAM m base program.length ticks) m := debitRAM.keep
    exact ⟨branch, h.keep (fun k _ _ away => same k away)
      (h.retain fun k away => same k (by omega))⟩
  rename_i short
  rw [if_neg short] at branch
  exact h.short branch fixed.price fields.workspaceSlot layout.resident

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
