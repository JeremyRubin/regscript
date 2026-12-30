import InputReservePrepare

/-! The standalone helper writes its private stack, input arguments and tick
  result. Service state and stream contents survive through the debit. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 180000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t r u : Registers}
  {pc fuel f src len total cost base : Nat} {bs : List UInt8} {v : Option Nat}

open WalkBatch.Preflight

variable {p wire slots width stream env : Nat} {ticks : UInt32} {xs : List UInt8}

/-- Scratch for the single reservation may overlap the future deque
    frame. The workspace, rodata and program all lie beyond both. -/
theorem Writes.layout (writes : Writes base a m)
    (h : Layout domain base env p wire slots width bs dataAddress rodata m) :
    Layout domain base env p wire slots width bs dataAddress rodata a := by
  have pages := h.trackerStack
  have gap := h.gap
  have safe := h.wireSafe
  have const := h.constants
  have room := h.room
  unfold OutsideInput at gap safe const pages
  have := h.headerSize
  have same (k : Nat) (far : k < base - inputStackDepth ∨ base+512 ≤ k) : a k = m k :=
    writes k (by omega) (by omega) (by omega) (by omega)
  refine { h with
    byte := ?_, rom := ⟨h.rom.mapped, ?_⟩,
    header := h.header.keep (fun k lo hi => same k (by omega)),
    residentPages := (read_same _ _ (fun k lo hi => same k (by omega))).trans h.residentPages,
    external := (read_same _ _ (fun k lo hi => same k (by omega))).trans h.external }
  · intro i b atByte
    have : i < bs.length := (List.getElem?_eq_some_iff.mp atByte).choose
    exact (read_same _ _ fun k lo hi => same k (by omega)).trans (h.byte i b atByte)
  intro i hi
  exact (same _ (by omega)).trans (h.rom.bytes i hi)

theorem Writes.debit (writes : Writes base a m)
    (k : Nat) (lo : base+80 ≤ k) (away : k < base+96 ∨ base+104 ≤ k) :
    debitRAM a base len ticks k = debitRAM m base len ticks k := by
  rw [debitRAM.same away, debitRAM.same away]
  exact writes k (by omega) (by omega) (by omega) (by omega)

theorem Writes.services (writes : Writes base a m)
    (fields : ServiceFields domain w (debitRAM m base len ticks) env)
    (machine : w 10 = base+80) : ServiceFields domain w (debitRAM a base len ticks) env := by
  have same (k : Nat) (lo : base+80 ≤ k) :=
    writes.debit (len := len) (ticks := ticks) k lo
  refine ⟨(read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans fields.table,
    fields.curve.keep (fun i lo hi => same i (by omega) (by omega)) ?_,
    fields.cache.keep fun i lo hi => same i (by omega) (by omega)⟩
  have zero : readLE (debitRAM m base len ticks) 8 (w 10+320+16) = 0 := fields.curve.fields.2.2
  intro i lo hi
  omega

theorem Writes.streamView (writes : Writes base a m)
    (fields : StreamView domain w (debitRAM m base len ticks) stream xs.length 0 xs)
    (safe : xs.length ≠ 0 → OutsideInput base stream xs.length)
    (room : inputStackDepth ≤ base) (machine : w 10 = base+80)
    (counters : StreamCounters w (debitRAM a base len ticks) xs.length 0) :
    StreamView domain w (debitRAM a base len ticks) stream xs.length 0 xs := by
  obtain ⟨_, ptr, live, pos, payload⟩ := fields
  refine ⟨counters, (read_same _ _ (fun k lo hi =>
    writes.debit k (by omega) (by omega))).trans ptr, live, pos, payload.keep ?_⟩
  intro k lo hi
  have far := safe (by omega)
  unfold OutsideInput at far
  rw [debitRAM.same (by omega), debitRAM.same (by omega)]
  exact writes k (by omega) (by omega) (by omega) (by omega)

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
