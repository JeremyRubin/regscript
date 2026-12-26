import WalkExecAllHashWrite
import WalkExecAllBaseSource
import WalkExecAllServiceRun
import ExecHashChainFeeCode
import ExecHashVectorCall

/-! With no rounds the linked CHAIN handler hands the original seed
  directly to the shared value writer. The segment scan may already
  have consumed its source slot. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v w : Registers} {s : Cpu} {m : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel pc start p : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {old st : State} {seed rest : Bytes} {b : UInt8}
  {svc : Link.Services} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {n first stop width size total : Nat}

theorem BaseHandler.chainZero
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (code : HashOp.VectorCallCode (loadLinked e.text 0) start writer)
    (store : HashOp.WriteCode (loadLinked e.text 0) start)
    (write : StepWriter e lengths storage writer)
    (caller : SliceCaller e v pc b m)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (args : HashOp.ChainArgs e.domain v w pc m n first stop width size total)
    (hit : Link.AtPC e.text e.domain s fuel (start+333) w m)
    (ptr : w 12 = p) (len : seed.length = size) (fits : size ≤ 32)
    (origin : ∃ a, Cells e lengths storage old a ∧ SourcePointer e a lengths storage old seed p)
    (value : SourceOp.Borrow e.domain m p seed) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (writeValue st b seed) (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  obtain ⟨_, cells, pointer⟩ := origin
  obtain ⟨_, call⟩ := store.prepare code.call handler.move.image hit args.toFrame args.machine
    args.dst ptr (args.size.trans len.symm) value
  exact Run.services (ready.finishHash handler.control handler.ctrl.entry write caller layout store
    call (pointer.writerSource cells handler.rom) (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
