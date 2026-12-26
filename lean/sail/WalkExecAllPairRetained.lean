import WalkExecAllBorrow
import ExecPolicyPairRun

/-! Borrowed operands lie outside the whole policy frame and
  the reader cursor. For a bank operand the live row determines its
  slot in the preflight allocation plan. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl SourceOp

variable {e : Main} {a : RAM} {lengths storage ptr : Nat} {st : State}
  {xs : Bytes} {t : Registers}

theorem SourcePointer.outsideFrame (pointer : SourcePointer e a lengths storage st xs ptr)
    (cells : Cells e lengths storage st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (rom : 0x194dc ≤ 0x19188+e.bytes.length) :
    ptr+xs.length ≤ e.v 2-execStackDepth ∨ e.v 2+10590 ≤ ptr := by
  have := space.room
  rcases pointer.source with direct | stored
  · have := space.cells
    have := space.rom
    have := entry.top
    have := entry.high
    have := entry.machine
    unfold DirectPointer at direct
    omega
  obtain ⟨id, bank, j, c, next, found, live, src, address⟩ := stored
  obtain ⟨b, first, data, decl⟩ := cells.rows.row id bank found
  let i := Deque.index first j b.capacity
  have valid : i < b.capacity := wrapped.small data.row.cursor
    (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp live).choose data.row.live)
  have fits := cells.fits bank (List.mem_of_getElem? found) xs (List.mem_of_getElem? live)
  rw [data.shape] at fits
  have here : ptr = payloadPtr b lengths (slotPtr storage b i) := by
    unfold i
    rw [address]
    unfold payloadPtr slotPtr
    rw [← src.offset, ← src.capacity, ← src.start, ← src.width, ← src.stride,
      data.row.offset, data.row.capacity, data.row.start, data.row.width, data.row.stride]
  obtain ⟨lo, hi⟩ := (cells.rows.placement decl).slot (storage := storage) valid
  have endPtr : ptr+xs.length ≤ slotPtr storage b i + b.stride := by
    rw [here]
    exact data.slotBound fits
  have := cells.backing.stack
  unfold payloadPtr at here
  split at here <;> omega

theorem SourcePointer.retained (pointer : SourcePointer e a lengths storage st xs ptr)
    (cells : Cells e lengths storage st a)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (rom : 0x194dc ≤ 0x19188+e.bytes.length)
    (sp : t 2+112 = e.v 2) (rd : t 11 = e.v 2+10088) :
    PolicyOp.Pair.Retained t ptr xs := by
  intro _
  have := pointer.outsideFrame cells entry space rom
  unfold PolicyOp.base
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
