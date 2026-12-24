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

structure DequeCaller (domain : Nat → Prop) (v caller : Registers) (pc : Nat) : Prop where
  fits : ∀ i, caller i < 2^64
  link : caller 1 = address pc
  top : v 2+22576 = caller 2
  state : v 12 = v 2+10560
  machine : v 10 = caller 10
  low : 256 ≤ v 2
  stack : Mapped domain 22832 (v 2-256)
  high : caller 2 ≤ caller 10
  room : caller 10+360 ≤ 2^64
  mapped : Mapped domain 360 (caller 10)

def OutsideDeque (v : Registers) (p size : Nat) :=
  (p+size ≤ v 2-256 ∨ v 2+22576 ≤ p) ∧ (p+size ≤ v 10 ∨ v 10+360 ≤ p)

structure DequeInput (domain : Nat → Prop) (v caller : Registers) (pc : Nat) (m : RAM)
    (program : List UInt8) (addr : Nat) (bytes : List Nat) (work : Work) (workspace : Nat)
    : Prop extends DequeCaller domain v caller pc where
  length : caller 12 = program.length
  short : program.length < 2^32
  nonnull : caller 11 ≠ 0
  endPtr : caller 11+program.length < 2^64
  wire : Mapped domain program.length (caller 11)
  byte : ∀ i b, program[i]? = some b → readLE m 1 (caller 11 + i) = b.toNat
  wireSafe : OutsideDeque v (caller 11) program.length
  rom : Link.Rodata domain addr bytes m
  covers : addr ≤ 0x1b078 ∧ 0x1b29c ≤ addr+bytes.length
  constants : OutsideDeque v addr bytes.length
  pointer : readLE m 8 (caller 10) = workspace
  space : workspace+2046 < 2^64
  spent : readLE m 4 (caller 10+16) = work.spent.toNat
  balance : readLE m 4 (caller 10+20) = work.remaining.toNat

theorem DequeCaller.walk (args : DequeCaller domain v caller pc) : Stack domain v := by
  have := args.fits 2
  have := args.top
  have := args.state
  have := args.low
  exact ⟨by omega, fun k lo hi => args.stack k (by omega) (by omega), .inr (by omega)⟩

theorem DequeCaller.region (args : DequeCaller domain v caller pc) {offset size : Nat}
    (inside : offset+size ≤ 360) : Region domain v size (v 10+offset) := by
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
    ⟨by omega, .inr (by omega), .inr (by omega)⟩, (input.region (offset := 72) (by decide)).mapped⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
