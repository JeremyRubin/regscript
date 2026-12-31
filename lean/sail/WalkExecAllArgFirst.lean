import WalkExecAllArgLoad
import WalkExecAllArgBankEntry
import WalkExecArgInputs

/-! Follow the first selected record through all operand loads. Retain
  the pre-argument register view for RESTORE and the compiled target for
  the admission test. Argument failures return via the linked cleanup. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier BatchId CSource.Charge

variable {e : Main} {a z m : RAM} {w : Registers} {s : Cpu}
  {k : Scope} {pos lengths storage slots cursor fee policy : Nat}
  {id arity b : UInt8} {work : Work} {calls : UInt32} {st : State}
  {bs rest : Bytes} {l : Site} {reader word take writePC cell cursorPC helper : Nat}
  {effects : ReleaseControl.Effects State} {defs : List Routine} {args : List Arg}

def FirstLoaded (e : Main) (lengths storage : Nat) (l : Site) (defs : List Routine)
    (k : Scope) (pos : Nat) (b id : UInt8) (bs rest : Bytes) (st : State)
    (a : RAM) (work : Work) (calls : UInt32) (loaded : State) (back : Cpu) :=
  ∃ m, BeforeArgs e.v m a ∧
    let next := recordRAM e b id m work calls
    let budget := if b = 0x5d then Batch.unitCost work else work
    let count := if b = 0x5d then calls+1 else calls
    (b = 0x5e → ∀ mask, e.dir.returns[id.toNat]? = some mask →
      readLE next 2 (e.v 2+10056) = 32767 ^^^ mask) ∧
    CallRegisters e.v next e.workspace e.width (recordState st b).registers ∧
    ∃ first wire defn, (e.dir.starts.2.zip e.dir.routines)[id.toNat]? = some (first,wire) ∧
      defs[id.toNat]? = some defn ∧ routineUsing Extensions.reader e.dir (first,wire) = some defn ∧
      LoadedRecord e lengths storage next l budget count
        (k.reader e.activation e.dir (pos+2) bs) e.activation.stack
        ⟨k.ids.length, k.ifs⟩ defn.peak b first wire.length rest (some loaded) back

private theorem failedLoad {u : Registers} {out : RAM}
    (kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial a)
    (before : BeforeArgs e.v m a) (visit : Writer e.v u)
    (writes : ArgWrites e.v u e.workspace e.width out (recordRAM e b id m work calls))
    (failed : ThroughFree e.text e.domain s e.v e.caller e.pc out e.site e.owner false) :
    e.result none s := by
  refine ⟨out, failed, ?_, fun _ h => nomatch h⟩
  intro i live away
  have := visit.low
  have := visit.stack
  have := live.stack
  have := live.machine
  have := live.tables
  have := live.payload
  refine (writes i (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).trans ?_
  refine Eq.trans ?_ ((before i (by omega) (by omega) (by omega)).trans (kept i live away))
  unfold recordRAM
  split
  · exact Batch.update_outside _ _ _ _ _ (by omega)
  split
  · exact store_outside _ _ _ _ _ (by unfold poolBase; omega)
  rfl

theorem Paid.loadFirst
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (id::bs) st s a z
      work calls cursor w)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width (e.caller 11) e.program.length)
    (constants : ArgSpace e.domain e.v e.workspace e.width e.addr e.bytes.length)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (writer : WriteCode e.text l writePC cell) (ops : Batch.ArgumentCode e.text l word take)
    (advance : Batch.Cursor (loadLinked e.text 0) l cursorPC)
    (linked : BankOp.Cursor.Code (loadLinked e.text 0) cursorPC)
    (peek : Batch.Peek.Code (loadLinked e.text 0) l helper)
    (invoke : Batch.Invoke e.text l)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (lookup : (arities e.dir)[id.toNat]? = some arity)
    (read : ReleaseBatch.readArgs e.dir.cursorBanks.length arity.toNat bs = some (args, rest))
    (model : BankArgEffects (callEffects effects
      (invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length)) k.ids k.ifs))
    (width : e.width = 520) (funded : b = 0x5d → (dispatchState st).remaining ≠ 0)
    (start : Arguments e l defs k pos b id arity bs (dispatchState st) s a
      (Batch.unitCost work) (calls+1)) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (recordArgs (callEffects effects
        (invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length)) k.ids k.ifs)
        e.dir.cursorBanks b args (dispatchState st))
      (FirstLoaded e lengths storage l defs k pos b id bs rest (dispatchState st) a
        (Batch.unitCost work) (calls+1)) := by
  obtain ⟨m, before, mask, registers, balance, selected, selection,
    first, wire, defn, row, found, compiled, target⟩ := start
  have banks := paid.recordBanks entry space arena before
  rw [← paid.argRest] at read
  have run := loadRecord selected entry space constants arena registers banks selection
    balance writer ops advance linked peek read model (inputLimit parsed lookup)
    width target code.layout code.driver invoke
  rw [recordArgs, if_neg (fun h => funded h.1 h.2)]
  apply run.map
  intro back done
  cases result : loadArgs (callEffects effects
      (invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length)) k.ids k.ifs)
      e.dir.cursorBanks args 0 (recordState (dispatchState st) b) with
  | none =>
    rw [result] at done
    obtain ⟨_, _, visit, writes, failed⟩ := done
    exact failedLoad paid.before.kept before visit writes failed
  | some loaded =>
    rw [result] at done
    exact ⟨m, before, mask, registers, first, wire, defn, row, found, compiled, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
