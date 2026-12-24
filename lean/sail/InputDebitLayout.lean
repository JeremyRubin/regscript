import WalkExecStackBounds
import InputDebitFields
import WalkArenaWorkspace
import WalkExecFunded
import WalkExecEffectMemory

/-! Caller-provided storage at authentication return. The stack bound
  includes the deque frame, walker, policy and cell writer. Keep the input
  and workspace facts across initialization of the Machine object. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w r : Registers}
  {base p wire len fuel slots width addr : Nat} {ticks : UInt32}
  {program : List UInt8} {bytes : List Nat}

def OutsideInput (base start n : Nat) :=
  start+n ≤ base - inputStackDepth ∨ base+544 ≤ start

structure Layout (domain : Nat → Prop) (base p wire slots width : Nat)
    (program : List UInt8) (addr : Nat) (bytes : List Nat) (m : RAM) : Prop where
  room : inputStackDepth ≤ base
  stack : Mapped domain inputStackDepth (base - inputStackDepth)
  short : program.length < 2^32
  nonnull : wire ≠ 0
  endPtr : wire+program.length < 2^64
  mapped : Mapped domain program.length wire
  byte : ∀ i b, program[i]? = some b → readLE m 1 (wire + i) = b.toNat
  wireSafe : OutsideInput base wire program.length
  rom : Link.Rodata domain addr bytes m
  constants : OutsideInput base addr bytes.length
  small : slots ≤ 1000
  widthBound : 0 < width ∧ width ≤ 520
  capacity : p+workspaceSize slots width < 2^64
  arena : Mapped domain (workspaceSize slots width) p
  gap : OutsideInput base p (workspaceSize slots width)
  header : ArenaHeader m p slots width
  apart : WorkspaceSeparation p slots width wire program.length addr bytes.length
  overflow : readLE m 8 (p+4072) = 0
  external : readLE m 8 p = 0

theorem Layout.headerSize (_h : Layout domain base p wire slots width program addr bytes m) :
    4080 ≤ workspaceSize slots width := by unfold workspaceSize; omega

def FrameWrites (base : Nat) (a m : RAM) :=
  ∀ k, (k < base ∨ base+496 ≤ k) → a k = m k

theorem SetupWrites.frame (same : SetupWrites base a m) : FrameWrites base a m :=
  fun k away => same k (by omega)

theorem Layout.keep (h : Layout domain base p wire slots width program addr bytes m)
    (same : FrameWrites base a m) : Layout domain base p wire slots width program addr bytes a := by
  have gap := h.gap
  have safe := h.wireSafe
  have const := h.constants
  unfold OutsideInput at gap safe const
  have := h.headerSize
  refine { h with
    byte := ?_, rom := ⟨h.rom.mapped, ?_⟩,
    header := h.header.keep (fun k lo hi => same k (by omega)),
    overflow := (read_same _ _ (fun k lo hi => same k (by omega))).trans h.overflow,
    external := (read_same _ _ (fun k lo hi => same k (by omega))).trans h.external }
  · intro i b atByte
    have : i < program.length := List.getElem?_eq_some_iff.mp atByte |>.choose
    exact (read_same _ _ fun k lo hi => same k (by omega)).trans (h.byte i b atByte)
  intro i hi
  exact (same _ (by omega)).trans (h.rom.bytes i hi)

theorem Layout.resident (h : Layout domain base p wire slots width program addr bytes m) :
    Resident domain base p m := by
  have := h.room
  have := h.capacity
  have := h.headerSize
  have gap := h.gap
  unfold OutsideInput at gap
  exact ⟨by omega, fun k lo hi => h.stack k (by omega) (by omega), by omega, by omega,
    fun k lo hi => h.arena k lo (by omega), h.overflow, h.external⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
