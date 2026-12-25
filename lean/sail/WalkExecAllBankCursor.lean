import WalkExecAllCursorRequest
import WalkExecAllCursorAge
import ExecBankCursorModel

/-! Execute a cursor age in the shared READ and BWRITE operand decoder. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BankSemantics

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {v w u : Registers}
  {m a z : RAM} {lengths storage slots pos cursor pc start id op fuel : Nat}
  {b tag : UInt8} {work : Work} {calls : UInt32} {bs tail rest : Bytes}
  {age : Option BankAge} {bank : ReleaseMachine.Bank}
  {policy take reader writer cell : Nat} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem BaseHandler.ageReject
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : SliceCaller e v pc b m)
    (answer : PolicyOp.Answer e.text e.domain s v pc m false) :
    e.result none s := by
  have finish := handler.control.finish
  have stop := caller.status (fun _ _ => rfl) answer
  have failed := stop.failed finish.status finish.image (by decide) (by decide)
  exact ⟨m, failed.free finish.status finish.exit finish.image, ready.kept, by simp⟩

theorem BaseHandler.bankCursor {selector n word helper : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (linked : BankOp.Cursor.Code (loadLinked e.text 0) helper)
    (code : BankOp.Cursor.CallCode (loadLinked e.text 0) start word helper)
    (leaf : Link.Leaf e.text word ulebBytes)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (done : BankAged e lengths storage start op effects defs)
    (ready : WriteState e lengths storage k pos bs st m work calls cursor)
    (caller : SliceCaller e v pc b m) (dst : b.toNat%16 < 15)
    (found : st.banks[id]? = some bank)
    (active : BankOp.Active e.domain v w pc m id op (poolBase e.v))
    (hit : Link.AtPC e.text e.domain s fuel (start+235) w m)
    (first : ReleaseBatch.u32 bs = some (selector, tail))
    (second : ReleaseBatch.u32 tail = some (n, rest))
    (nz : selector ≠ 0) (binding : e.dir.cursorBanks[(selector-1)/2]? = some id.toUInt8) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (addressed k.ids.head? b id (decide (op = 6)) (some (.cursor selector n)) dst st)
      (e.live (invariant e (Cells e lengths storage)) k (pos+bs.length-rest.length) rest) := by
  have := caller.sp
  have := caller.reader
  have := active.stack.top
  have := handler.space.room
  obtain ⟨mapped, wire, input, safe⟩ := ready.ageRead handler caller
  obtain ⟨t, a, _, pending, sel, arg, after, same, step⟩ :=
    code.words leaf handler.move.image hit active mapped wire input (by omega) safe first second
  obtain ⟨spills, current⟩ := ready.ageAdvance handler caller
    ((u32_suffix second).trans (u32_suffix first)) after.pos (fun i rd stack => same i rd (by omega))
  obtain ⟨prev, read, inside, bound, request⟩ := handler.cursorRequest spills current found nz binding
  have run := code.run layout linked handler.move.image step pending sel arg request
  change Run _ _ ((ReleaseMachine.moveCursor selector n st).bind fun (x, next) =>
    indexed b id (decide (op = 6)) dst x next) _
  rw [BankOp.Cursor.resolved_bind read (Nat.le_of_lt bound) n
    (indexed b id (decide (op = 6)) dst) (fun x bad => indexed_invalid (selector := selector)
      found dst _ bad)]
  apply Link.ThroughMemory.bind run
  rintro back ⟨z, update, answer⟩
  have := handler.arena.headerSize
  have := handler.arena.safe.1
  have := current.cells.cursors.length
  have := current.cells.cursors.small
  cases eq : BankOp.Cursor.resolved selector prev n bank.values.length with
  | none =>
    rw [eq] at update answer
    have next := current.scratch (z := z) handler.ctrl.entry handler.space handler.arena handler.origin
      (fun i away => update i (by omega))
    have preserved := spills.keep (a := z) (fun i live => update i (by omega))
    exact Link.ThroughMemory.done (handler.ageReject next preserved answer)
  | some value =>
    rw [eq] at update answer
    have fits := Nat.lt_trans (BankOp.Cursor.resolved_live eq) bound
    have next := (current.cursorAge handler apart inside fits).scratch (z := z)
      handler.ctrl.entry handler.space handler.arena handler.origin (fun i away => update i (by omega))
    have preserved := spills.keep (a := z) (fun i live =>
      (update i (by omega)).trans (store_outside _ _ _ _ i (by unfold BankOp.Cursor.position; omega)))
    obtain ⟨u, _, aged, entered⟩ := answer
    rw [show (if op = 0 then start+36 else start+329) =
      start+(if op = 0 then 36 else 329) by split <;> rfl] at entered
    exact done next preserved dst found aged entered

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
