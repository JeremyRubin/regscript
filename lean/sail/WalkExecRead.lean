import WalkExecDriverState
import WalkExecReader

/-! Supply rs_walk_step with the active reader, including interior
  slices of a routine or branch. Consuming the header advances the
  same driver cursor by one, without touching any return row. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {cur f : Suspended} {fs gs : List Suspended} {l : Site}
  {b : UInt8} {bs : List UInt8} {calls : UInt32} {live : RoutineDepth.Frames}

theorem ExecCall.active (call : ExecCall v w site owner) (args : TableArgs domain v w)
    (entry : DequeCaller domain v caller pc)
    (state : DriverState domain v m origin program count cur fs) :
    Caller domain w (site+216) (origin+cur.first) cur.len ∧
    OperandReader (w 12) (origin+cur.first) cur.len m (cur.rest program) := by
  have data := state.data.source state.bounds
  have := entry.low
  have := args.sp
  have := call.reader
  have := data.bytes.outside
  have := data.window
  refine ⟨⟨args.fits, call.link, by omega,
    fun k lo hi => entry.stack k (by omega) (by omega),
    fun k lo hi => entry.stack k (by omega) (by omega),
    fun k lo hi => data.bytes.mapped k lo (by omega), by omega, by omega⟩, ?_⟩
  rw [call.reader]
  exact data.operand state.current entry

theorem ExecCall.consume (call : ExecCall v w site owner) (args : TableArgs domain v w)
    (entry : DequeCaller domain v caller pc)
    (state : DriverState domain v m origin program count cur fs)
    (head : cur.rest program = b::bs) :
    let a := consumed w cur.len b bs m
    VisitWrites v a m ∧
      DriverState domain v a origin program count (cur.afterId program) fs := by
  obtain ⟨abi, _⟩ := call.active args entry state
  have := args.sp
  have := call.reader
  have writes : VisitWrites v (consumed w cur.len b bs m) m :=
    fun k lo hi => abi.consumedOutside k (by omega) (by omega)
  refine ⟨writes, state.afterId entry writes (writes.stack state.stack) ?_⟩
  have length : (cur.rest program).length = cur.len-cur.pos :=
    CSource.Reader.unread_length (state.data.source state.bounds).live
  have := state.bounds.1
  have := state.bounds.2
  have := state.data.bytes.small
  rw [head, List.length_cons] at length
  unfold consumed OperandReader.advance Suspended.afterId
  rw [call.reader, head, List.length_cons,
    show cur.pos + min 1 (bs.length+1) = cur.len-(bs.length+1)+1 by omega]
  exact read_store _ _ _ _ (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
