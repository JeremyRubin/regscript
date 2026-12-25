import WalkExecWire

/-! Recover the full main reader at the execution-mode call, with
  position zero and the byte range taken from the parsed program. -/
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

variable {wire : List UInt8}

theorem ExecCall.asCaller (call : ExecCall v w site owner) (args : TableArgs domain v w)
    (entry : DequeCaller domain v caller pc)
    (data : ExecWire domain v m p wire) : Caller domain w (site+214) p wire.length := by
  have := entry.low
  have := args.sp
  have := call.reader
  have := data.outside
  exact ⟨args.fits, call.link, by omega,
    fun k lo hi => entry.stack k (by omega) (by omega),
    fun k lo hi => entry.stack k (by omega) (by omega), data.mapped, by omega, by omega⟩

theorem ExecCall.operand (call : ExecCall v w site owner) (args : TableArgs domain v w)
    (data : ExecWire domain v (execRAM v m p wire.length) p wire) :
    OperandReader (w 12) p wire.length (execRAM v m p wire.length) wire := by
  have := args.stack.room
  have := args.state
  have := data.range
  have := data.small
  have := data.outside
  rw [call.reader]
  refine ⟨by omega, by omega, by omega, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
  · rw [execRAM, initReader, show execView v 12 = v 2+10088 from rfl]
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · rw [execRAM, initReader, show execView v 12 = v 2+10088 from rfl,
      read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · rw [execRAM, initReader, show execView v 12 = v 2+10088 from rfl, Nat.sub_self]
    exact read_store _ _ _ _ (by decide)
  intro i b found
  rw [Nat.sub_self, Nat.add_zero]
  exact data.bytes i b found

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
