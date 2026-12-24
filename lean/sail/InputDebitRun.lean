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

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w r : Registers}
  {base p wire len fuel slots width addr : Nat} {ticks : UInt32}
  {program : List UInt8} {bytes : List Nat}

structure Funded (domain : Nat → Prop) (s : Cpu) (r t : Registers)
    (m : RAM) (base p wire slots width len fuel : Nat)
    (program : List UInt8) (ticks : UInt32) : Prop where
  hit : Link.AtPC text domain s fuel (routineScanSite-365) t m
  input : DequeInput domain (dequeView t) t (inputBase+282) m program dataAddress rodata
    (entryWork program.length ticks) p
  space : ArenaSpace domain (dequeView t) p slots width
  stack : MoveSpace domain (dequeView t) wire program.length rodata.length p width
  gap : p+workspaceSize slots width ≤ dequeView t 2-execStackDepth ∨ base+544 ≤ p
  counters : StreamCounters (dequeView t) m len 0
  machine : t 10 = base+64
  arg : t 11 = wire
  origin : readLE m 8 (t 10+80) = wire
  programLength : readLE m 8 (t 10+88) = program.length
  outer : readLE m 1 (t 10+72) = 0
  inactive : readLE m 1 (t 10+73) = 0
  dispatches : readLE m 4 (t 10+24) = 0
  calls : readLE m 4 (t 10+28) = 0
  blocks : readLE m 4 (t 10+32) = 0
  frame : PooledFrame domain base r m
  fixed : Fixed base (args r) t
  workspace : readLE m 8 (base+32) = p

theorem PooledFrame.charge (h : PooledFrame domain base r m)
    (hit : Link.AtPC text domain s fuel (inputBase+253) w m)
    (fixed : Fixed base (args r) w)
    (length : w 21 = program.length) (loaded : w 10 = rv.signed 32 ticks.toNat)
    (fields : SetupFields m base p wire len program.length ticks)
    (layout : Layout domain base p wire slots width program dataAddress rodata m) :
    if Compute.entry program.length ≤ ticks.toNat then
      Funded domain s r (debitRegs w inputBase wire) (debitRAM m base program.length ticks)
        base p wire slots width len (fuel+15) program ticks
    else Rejected domain s r := by
  have branch := input_debit.test verifier_image hit length layout.short loaded
  split
  · rename_i enough
    rw [if_pos enough] at branch
    have next := input_debit.funded verifier_image branch h.input fixed length layout.short
      loaded fields.spent fields.wire enough
    have held := fixed.debit inputBase wire
    have machine := debitRegs.machine fixed h.input inputBase wire
    have same : SetupWrites base (debitRAM m base program.length ticks) m := debitRAM.keep
    have safe := layout.keep same.frame
    have input := safe.deque (by decide +kernel) h.input held.sp machine
      (held.fits (argsFit h.caller h.regs) next) (dest := inputBase+282) rfl rfl
      (debitRegs.size length layout.short inputBase wire) fields.workspace enough
    obtain ⟨stack, gap⟩ := safe.moveSpace held.sp machine
    refine ⟨next, input, safe.space held.sp machine, stack, gap, ?_, machine, rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.keep (fun k _ _ away => same k away)
        (h.retain fun k away => same k (by omega)), held,
      (same.read 8 32 (by decide)).trans fields.workspace32⟩
    · constructor
      · rw [input.machine, machine]
        exact (debitRAM.read 8 112 (by decide)).trans fields.length
      rw [input.machine, machine]
      exact (debitRAM.read 8 120 (by decide)).trans fields.pos
    · rw [machine]; exact (debitRAM.read 8 144 (by decide)).trans fields.program
    · rw [machine]; exact (debitRAM.read 8 152 (by decide)).trans fields.programLength
    · rw [machine]; exact (debitRAM.read 1 136 (by decide)).trans fields.ordinal
    · rw [machine]; exact (debitRAM.read 1 137 (by decide)).trans fields.inactive
    · rw [machine]; exact (debitRAM.read 4 88 (by decide)).trans fields.dispatches
    · rw [machine]; exact (debitRAM.read 4 92 (by decide)).trans fields.hashCalls
    rw [machine]; exact (debitRAM.read 4 96 (by decide)).trans fields.hashBlocks
  rename_i short
  rw [if_neg short] at branch
  exact h.short branch fixed.price fields.workspace32 layout.resident

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
