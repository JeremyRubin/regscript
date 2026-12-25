import WalkExecAllArgBankPeek
import WalkExecAllArgBankRequest
import BatchCursorExec

/-! One bank argument, from the paired ULEBs through cursor validation
  and argument payment. A rejected cursor exits before any slot access. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch Verifier BatchId CSource.Charge

variable {e : Main} {m a z : RAM} {w t u : Registers} {s : Cpu}
  {lengths storage slots p len pc fuel remaining selector n src index first j : Nat}
  {id arity b : UInt8} {work : Work} {calls : UInt32} {st next : State}
  {bs tail rest xs : Bytes} {bank : ReleaseMachine.Bank} {shape : ReleaseDirectory.Bank}
  {l : Site} {reader take writePC cell helper cursor : Nat}
variable {effects : ReleaseBatch.Effects State} {out : Option State} {arg : Arg}

private theorem fromBank {cursors : Nat}
    (read : readArg cursors bs = some (.fromBank selector n,rest)) :
    ∃ tail, ReleaseBatch.u32 bs = some (selector,tail) ∧
      ReleaseBatch.u32 tail = some (n,rest) ∧ selector ≠ 0 ∧ selector ≤ 2*cursors := by
  cases first : ReleaseBatch.u32 bs with
  | none => simp [readArg, first] at read
  | some pair =>
    obtain ⟨source,tail⟩ := pair
    cases second : ReleaseBatch.u32 tail with
    | none => simp [readArg, first, second] at read
    | some pair =>
      obtain ⟨amount,wire⟩ := pair
      by_cases zero : source = 0
      · by_cases small : amount ≤ 520
        · simp [readArg, first, second, zero, guard, small] at read
          change ((if amount ≤ wire.length then some (wire.take amount,wire.drop amount) else none).bind
            fun t => some (Arg.literal t.1,t.2)) = _ at read
          split at read <;> simp at read
        simp [readArg, first, second, zero, guard, small, failure] at read
      by_cases valid : source ≤ 2*cursors
      · simp [readArg, first, second, zero, guard, valid] at read
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := read
        exact ⟨tail,rfl,second,zero,valid⟩
      simp [readArg, first, second, zero, guard, valid, failure] at read

theorem ArgBankState.readBank
    (state : ArgBankState e lengths storage w m p len id arity work calls bs st)
    (visit : Writer e.v w) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (code : WriteCode e.text l writePC cell)
    (ops : Batch.ArgumentCode e.text l reader take)
    (route : Batch.Cursor (loadLinked e.text 0) l cursor)
    (linked : BankOp.Cursor.Code (loadLinked e.text 0) cursor)
    (peek : Batch.Peek.Code (loadLinked e.text 0) l helper)
    (iter : Batch.Iteration e.text e.domain s l w pc (poolBase e.v) (row e.v id.toNat)
      fuel (remaining+1) arity t m)
    (read : readArg e.dir.cursorBanks.length bs = some (.fromBank selector n, rest))
    (model : BankArgEffects effects) (limit : arity.toNat ≤ 15) :
    Link.ThroughMemory e.text e.domain
      (ArgPaid e lengths storage l w pc m p len id arity work calls rest writePC (t 22)
        (ReleaseBatch.load effects e.dir.cursorBanks (t 22) st (.fromBank selector n))) s := by
  obtain ⟨tail,first,second,nz,valid⟩ := fromBank read
  have hit := iter.hit
  rw [if_neg (by omega)] at hit
  obtain ⟨a,pair,keep⟩ := ops.words.run ops.uleb ops.ids ops.pop hit iter.live state.input
  rw [iter.location] at pair
  obtain ⟨_,input,arg,u,active,dest,loc,sel,next⟩ :=
    pair.bank ops.literal ops.uleb.toImage (visit.visitorStack entry) first nz second
  obtain ⟨prior,regs,current⟩ := state.words visit entry space arena keep input
  have inside : (selector-1)/2 < e.dir.cursorBanks.length := by omega
  let b := e.dir.cursorBanks[(selector-1)/2]
  have binding : e.dir.cursorBanks[(selector-1)/2]? = some b := List.getElem?_eq_getElem inside
  obtain ⟨bank,found⟩ := current.toArgBanks.lookup binding
  obtain ⟨old,previous,inRange,bound,request⟩ := current.request visit entry space arena found nz binding
  have run := route.execute linked ops.uleb.toImage ops.ids ops.pop next active
    (visit.visitorStack entry) request visit.mode sel arg
  rw [model.loadBank binding found previous bound]
  have := iter.index
  have small : t 22 < 15 := by omega
  apply run.map
  rintro back ⟨z,same,answer⟩
  cases eq : BankOp.Cursor.resolved selector old n bank.values.length with
  | none =>
    rw [eq] at same answer
    obtain ⟨writes,_⟩ := current.scratch visit entry space arena same
    obtain ⟨r,f,held,status,step⟩ := answer
    exact ⟨z,writes.trans prior,f,r,held,status,step⟩
  | some age =>
    rw [eq] at same answer
    have live := BankOp.Cursor.resolved_live eq
    obtain ⟨writes,steady,updated⟩ := current.cursor visit entry space arena inRange
      (show age < 2^32 by omega) same
    obtain ⟨r,f,active,idx,here,selected,distance,hit⟩ := answer
    have rev : age < bank.values.reverse.length := by simpa
    let xs := bank.values.reverse[age]
    have lookup : bank.values.reverse[age]? = some xs := List.getElem?_eq_getElem rev
    have item : bank.values[bank.values.length-1-age]? = some xs := by
      rw [List.getElem?_eq_getElem (by omega)]
      unfold xs
      rw [List.getElem_reverse]
    simp only [Option.bind_some,lookup]
    have paid := updated.peekPaid visit entry space arena code ops peek model found live item
      hit active request.fields.pool selected distance (idx.trans dest) (here.trans loc) small
    exact paid.prefix (writes.trans prior) ((ArgSaved.keep steady).trans (.keep regs))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
