import WalkDequeStart

/-! Describe the caller stack, machine, program and constants before
  any spills. The separate view names the eventual stack bottom and
  walk state without changing the actual argument registers. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace : Nat}
  {program : List UInt8} {work : Work}

theorem DequeCaller.walk (args : DequeCaller domain v caller pc) : Stack domain v := by
  have := args.fits 2
  have := args.top
  have := args.state
  have := args.low
  exact ⟨by omega, fun k lo hi => args.stack k (by omega) (by omega), .inr (by omega)⟩

theorem DequeCaller.region (args : DequeCaller domain v caller pc) {offset size : Nat}
    (inside : offset+size ≤ 352) : Region domain v size (v 10+offset) := by
  have := args.high
  have := args.top
  have := args.state
  have := args.room
  have := args.machine
  exact ⟨by omega, fun k lo hi => args.mapped k (by omega) (by omega), .inr (by omega),
    .inr (by omega)⟩

theorem DequeInput.bounds (input : DequeInput domain v caller pc m program addr bytes work workspace) :
    FieldBounds domain v (caller 11) program.length := by
  have := input.low
  have := input.top
  have := input.fits 2
  have := input.wireSafe.1
  exact ⟨fun k lo hi => input.stack k (by omega) (by omega), by omega, input.wire,
    input.nonnull, input.endPtr, by omega⟩

theorem DequeInput.source (input : DequeInput domain v caller pc m program addr bytes work workspace) :
    Source domain v (caller 11) addr bytes program m := by
  have := input.low
  have := input.top
  have := input.state
  have := input.high
  have := input.room
  have := input.machine
  have := input.endPtr
  have := input.wireSafe.1
  have := input.constants.1
  refine ⟨⟨by omega, input.wire, by omega, by omega⟩, input.byte, input.short, input.nonnull,
    ⟨input.rom, input.covers, by omega, by omega⟩, by omega, input.low,
    fun k lo hi => input.stack k lo (by omega), input.walk, .inr (by omega),
    ⟨by omega, .inr (by omega), .inr (by omega)⟩, (input.region (offset := 64) (by decide)).mapped⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
