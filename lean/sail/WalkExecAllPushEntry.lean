import WalkExecAllValueWriter
import WalkExecAllMoveStep
import PushSelect

/-! Obtain the bank writer's pool header and data pointers
  from the live register and bank invariant. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge

variable {e : Main} {lengths storage : Nat} {st : State} {s : Cpu} {a m : RAM}

theorem Cells.pushPool (cells : Cells e lengths storage st a)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (writes : RangeWrites e.v m a) :
    PushOp.Pool e.domain m (poolBase e.v) st.banks.length ∧
    readLE m 8 (poolBase e.v+1560) = lengths ∧ readLE m 8 (poolBase e.v+1584) = storage := by
  let probe := put e.v 12 (e.v 2-16)
  have := space.room
  have machine : probe 10 = e.v 10 := rfl
  have scratch : e.v 2-writerDepth ≤ probe 12 ∧ probe 12+16 ≤ e.v 2 := by
    change e.v 2-writerDepth ≤ e.v 2-16 ∧ e.v 2-16+16 ≤ e.v 2
    omega
  have memory := cells.banks writes.store (RangeWrites.refl e.v m) machine scratch
  exact ⟨⟨memory.room, memory.mapped, memory.count, memory.bound⟩, memory.table, memory.base⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
