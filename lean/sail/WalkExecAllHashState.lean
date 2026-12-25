import WalkExecAllReadMemory
import WalkExecAllHashCounters

/-! Hash activity is recorded after the successful computation. Both
  increments leave the work budget, reader and service inputs in place. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {m : RAM}
  {lengths storage slots pos cursor : Nat} {rest : Bytes}
  {work : Work} {calls : UInt32} {policy take reader writer cell : Nat}
  {site : BatchId.Site} {sites : BaseSites}

theorem WriteState.hashed
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (n blocks : Nat) :
    WriteState e lengths storage k pos rest
      {st with hashCalls := st.hashCalls+n, hashBlocks := st.hashBlocks+blocks}
      (hashReceipt e.v m n blocks) work calls cursor := by
  have update : MachineUpdate e.v (hashReceipt e.v m n blocks) m :=
    fun i away => hashReceipt.outside _ _ _ _ i away.1
  exact ready.update handler.ctrl.entry handler.arena update
    ((hashReceipt.read _ _ _ _ _ _ (by omega)).trans ready.stream.position) ready.remaining
    (ready.metadata.active.keep (fun i lo _ => hashReceipt.outside _ _ _ _ i (by omega))
      (update.kept (fun _ _ _ => rfl)))
    (ready.metadata.cache.keep fun i lo hi => hashReceipt.outside _ _ _ _ i (by omega))
    (ready.words.hashed n blocks)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
