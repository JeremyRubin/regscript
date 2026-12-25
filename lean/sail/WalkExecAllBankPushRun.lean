import WalkExecAllBankPushStore
import WalkExecAllBankReturn
import WalkExecAllPushEntry
import WalkExecAllWritePrepare
import ExecBankPushCall

/-! The caller resumes with the edited row on success and the saved
  stack alone on rejection. Neither path permits a second debit. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v : Registers} {m : RAM} {k : Scope} {b : UInt8}
  {lengths storage slots pos cursor cost pc : Nat} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat} {work : Work} {calls : UInt32}
  {st : State} {rest : Bytes}
open SourceOp

variable {a z : RAM} {id start push first p i : Nat} {s back : Cpu} {u w : Registers}
  {bank : ReleaseMachine.Bank} {d : ReleaseDirectory.Bank} {xs : Bytes}
  {replace : Bool} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem WriteState.runPush {op : Nat}
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (code : BankOp.PushCode (loadLinked e.text 0) start push)
    (body : PushOp.Code (loadLinked e.text 0) push)
    (caller : SliceCaller e v pc b m)
    (found : st.banks[id]? = some bank)
    (source : Borrow e.domain m p xs)
    (bounds : e.workspace+4080 ≤ p ∧ p+xs.length ≤ e.workspace+4080+15*e.width)
    (call : BankOp.PushCall e.text e.domain s v u pc start push m (poolBase e.v) id op p xs.length) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((BankStorage.push bank.shape (decide (op = 1)) xs bank.values).map
        (BankSemantics.updated st id bank))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have image := handler.move.image
  have entry := handler.ctrl.entry
  have := caller.sp
  have := call.sp
  have := call.stack.top
  have := handler.space.room
  have sp : e.v 2-writerDepth+16 ≤ u 2 ∧ u 2+40 ≤ e.v 2 := by omega
  have stack : PushOp.Stack e.domain u (start+316) := by
    refine ⟨call.fits, call.args.link, by omega, ?_⟩
    unfold PushOp.base
    exact fun i lo hi => entry.stack i (by omega) (by omega)
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  obtain ⟨d, first, row, decl⟩ := ready.cells.rows.row id bank found
  obtain ⟨memory, table, base⟩ := ready.cells.pushPool handler.space (RangeWrites.refl e.v m)
  have writable := fun accept => ready.cells.pushSource handler apart found decl row source bounds sp accept
  obtain ⟨_, hit⟩ := call.hit
  have run := body.run (xs := xs) image hit call.args stack memory inside
    (by unfold poolBase; omega) table base row (fun pass => (writable pass.2).2)
  rw [pushSpec]
  by_cases pass : PushOp.Allowed (decide (op = 1)) bank xs
  · rw [if_pos pass] at run ⊢
    obtain ⟨safe, _, input⟩ := writable pass.2
    obtain ⟨next, final, same⟩ := ready.pushedBank handler caller found decl row pass.2 sp safe input
    apply Link.ThroughMemory.map run.memory
    intro back result
    exact next.bankSuccess handler final (call.finish code layout image result same)
  rw [if_neg pass] at run ⊢
  have frame (i : Nat) (lo : u 2 ≤ i) : PushOp.saved u m i = m i :=
    PushOp.saved.keep stack.room (.inr lo)
  have changed (i : Nat) (away : i < e.v 2-writerDepth ∨ e.v 2 ≤ i) :
      PushOp.saved u m i = m i := PushOp.saved.keep stack.room (by unfold PushOp.base; omega)
  have failed := ready.scratch entry handler.space handler.arena handler.origin changed
  exact Link.ThroughMemory.done (failed.bankFailure handler (caller.keep (fun i live => frame i (by omega)))
    (call.finish code layout image run (fun i lo _ => frame i lo)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
