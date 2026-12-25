import WalkExecAllArgBankLoop
import WalkExecAllArgEnter

/-! Load any scanned list at a direct or batched call. A zero-arity
  record goes straight to admission with the original reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m : RAM} {w t : Registers} {s : Cpu}
  {lengths storage slots first len : Nat}
  {id arity b : UInt8} {work : Work} {calls : UInt32} {st : State}
  {bs rest : Bytes} {l : Site} {reader take writePC cell cursorPC helper : Nat}
  {effects : ReleaseBatch.Effects State} {args : List Arg} {answer : Option State}
  {cur : Suspended} {fs : List Suspended} {live peak : RoutineDepth.Frames}

theorem loadRecord
    (start : AtArguments e.text e.domain s e.v e.caller e.pc m e.site e.start e.owner l e.program
      e.dir.routines.length e.addr e.bytes work calls cur fs live b id arity)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width (e.caller 11) e.program.length)
    (constants : ArgSpace e.domain e.v e.workspace e.width e.addr e.bytes.length)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (registers : CallRegisters e.v m e.workspace e.width st.registers)
    (banks : ArgBanks e lengths storage st m)
    (selection : Selection e.v m id arity) (balance : st.remaining = work.remaining.toNat)
    (writer : WriteCode e.text l writePC cell) (ops : Batch.ArgumentCode e.text l reader take)
    (cursor : Batch.Cursor (loadLinked e.text 0) l cursorPC)
    (linked : BankOp.Cursor.Code (loadLinked e.text 0) cursorPC)
    (peek : Batch.Peek.Code (loadLinked e.text 0) l helper)
    (read : ReleaseBatch.readArgs e.dir.cursorBanks.length arity.toNat (cur.rest e.program) =
      some (args, rest))
    (model : BankArgEffects effects) (limit : arity.toNat ≤ 15) (width : e.width = 520)
    (target : Callee e.v m (e.caller 11) e.program e.dir.routines.length id.toNat first len peak)
    (code : Layout e.text e.start l) (driver : DriverCode e.text e.site e.start l)
    (invoke : Batch.Invoke e.text l) :
    Link.ThroughMemory e.text e.domain
      (LoadedRecord e lengths storage m l work calls cur fs live peak b first len rest
        (loadArgs effects e.dir.cursorBanks args 0 st)) s := by
  obtain ⟨state, shared, w, t, fuel, saved, call, firstArg⟩ := start
  by_cases zero : arity.toNat = 0
  · have empty : arity = 0 := UInt8.toNat_inj.mp zero
    subst arity
    rw [zero] at read
    simp [ReleaseBatch.readArgs] at read
    obtain ⟨rfl, rfl⟩ := read
    have length : (cur.rest e.program).length = cur.len-cur.pos :=
      CSource.Reader.unread_length (state.driver.data.source state.driver.bounds).live
    have same : cur.afterArgs (cur.rest e.program) = cur := by
      have := state.driver.bounds.1
      unfold Suspended.afterArgs
      rw [length, show cur.len - (cur.len-cur.pos) = cur.pos by omega]
    refine .done ⟨_, m, call.writer, .refl, work, rfl, balance, state.budget, registers, banks, .refl, ?_⟩
    rw [same]
    exact AtArguments.nullary ⟨state, shared, w, t, fuel, saved, call, firstArg⟩
      code driver invoke entry target
  have operands := call.toVisitor.operands entry call.writer.low state.driver
  have mem : ArgBankState e lengths storage (callee e.start t) m (e.caller 11+cur.first)
      cur.len id arity work calls (cur.rest e.program) st :=
    ⟨⟨⟨registers.fields, selection, state.budget, operands⟩, balance, registers.view⟩, banks⟩
  obtain ⟨u, active, location, _, step⟩ := firstArg
  rw [if_neg zero] at step
  have iter : Batch.Iteration e.text e.domain s l (callee e.start t) (e.start+367)
      (poolBase e.v) (row e.v id.toNat) (fuel+4) arity.toNat arity u m := by
    refine ⟨active, location, by rw [step.1, Nat.zero_add], selection.inputs, ?_⟩
    rw [if_neg zero]
    exact step.2
  have loaded := mem.loadAll call.writer entry (space.cursor state.driver.bounds) arena
    writer ops cursor linked peek iter read model limit width
  rw [step.1] at loaded
  exact loaded.map fun _ post => post.enter saved call entry space constants state shared
    target code driver invoke

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
