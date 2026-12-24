import VerifierBankLayout
import WalkExecArgPaths

/-! From the deque entry PC through the first call in main when its
  arguments are all local literals. The directory, recorded depths,
  masks and visible registers all come from the same execution. -/
namespace RegScript.RV64.SailProof

open Verifier

open WalkBatch.Preflight ReleaseBatch in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_first_literals {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width first cost : Nat} {program : Bytes}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory} {calls : UInt32}
    {b id arity : UInt8} {bs wire rest stream : Bytes} {values : List Bytes}
    {defs : List ReleaseControl.Routine} {defn : ReleaseControl.Routine}
    {effects : ReleaseBatch.Effects ReleaseMachine.State}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (sep : WriteSeparation domain (dequeView caller) workspace width (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (initial : readLE m 4 (dequeView caller 10+24) = calls.toNat)
    (base : readLE m 8 (dequeView caller 10+80) = caller 11)
    (ready : ReleaseControl.definitionsUsing ReleaseControl.frame dir =
      some (ReleaseControl.Definitions.ready defs))
    (head : dir.main = b::id::bs) (kind : IsCall b) (funded : cost < work.remaining.toNat)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (body : (dir.starts.2.zip dir.routines)[id.toNat]? = some (first,wire))
    (summary : defs[id.toNat]? = some defn)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (model : LiteralEffects effects) (positive : arity.toNat ≠ 0)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width) :
    Link.ThroughFills text domain (fun back =>
      ∃ a, RuntimeDirectory domain (dequeView caller) a program (caller 11) dataAddress rodata dir ∧
        Recorded (dequeView caller) 0 a defs ∧
        FirstCallPaths text domain back (dequeView caller) caller pc a routineScanSite walkStart
          workspace slots width batchId program dir dataAddress rodata work cost calls defn.peak
          b id bs first wire.length rest stream values effects) s := by
  apply (deque_launch entry ram input space header apart decision parsed initial base).map
  rintro back ⟨a, writes, data, records, launch⟩
  have saved := records defs ready
  exact ⟨a, data, saved, launch.firstCall input space header apart sep (by decide) writes data
    data.masksClear parsed saved head kind funded inputs body summary read model positive capacity
    walk_headers walk_scan.toLayout exec_driver batch_push.toGuard batch_execute batch_invoke
    batch_writers batch_arguments⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
