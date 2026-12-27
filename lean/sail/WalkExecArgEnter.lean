import WalkExecArgDriver
import WalkExecCallStream

/-! Join a literal list to the linked invocation and the return driver.
  An earlier failed debit restores both callers and releases the
  arena. A successful list can still fail the depth tests. -/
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

variable {l : Site} {b id arity : UInt8} {mask dirty index backPC reader take writePC cell : Nat}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
variable {len remaining cursors : Nat} {bs tail rest : List UInt8} {next : Work}
variable {value : List UInt8} {values : List (List UInt8)}

open ReleaseBatch
variable {effects : ReleaseBatch.Effects ReleaseMachine.State} {banks : Bytes}
  {st final : ReleaseMachine.State}
variable {first : Nat} {peak : RoutineDepth.Frames} {answer : Option ReleaseMachine.State}

def LoadedCall (text : List Nat) (domain : Nat → Prop) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (l : Site) (program : Bytes)
    (count addr : Nat) (bytes : List Nat) (work : Work) (calls : UInt32)
    (cur : Suspended) (fs : List Suspended) (live peak : RoutineDepth.Frames)
    (b : UInt8) (first len workspace width : Nat) (rest : Bytes)
    (answer : Option ReleaseMachine.State) (back : Cpu) :=
  ∃ a, TableIntact v a m ∧ KeepsStream v a m ∧
    match answer with
    | none => ThroughFree text domain back v caller pc a site owner false
    | some final => ∃ next : Work, next.spent + next.remaining = work.spent + work.remaining ∧
        final.remaining = next.remaining.toNat ∧ RegisterView v a workspace width final.registers ∧
        RegisterFields v a workspace width ∧
        Entered text domain back v caller pc a site start owner l program count addr bytes next calls
          (cur.afterArgs rest) fs live peak b first len

theorem ArgPost.invoke
    (post : ArgPost text domain l v (callee start t) (start+277) m workspace width
      (caller 11+cur.first) cur.len id arity work calls 0 rest answer s)
    (saved : WalkCaller domain v w t caller pc m site owner)
    (call : DirectCall v (callee start t) start b)
    (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width (caller 11) program.length)
    (constants : ArgSpace domain v workspace width addr bytes.length)
    (state : ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs)
    (shared : SharedDepth v m cur live)
    (target : Callee v m (caller 11) program count id.toNat first len peak)
    (code : Layout text start l) (driver : DriverCode text site start l)
    (invoke : Batch.Invoke text l) :
    LoadedCall text domain v caller pc m site start owner l program count addr bytes work calls
      cur fs live peak b first len workspace width rest answer s := by
  obtain ⟨a, writes, result⟩ := post
  have held := saved.keep (writes.spills call entry space.toRegisterSpace)
  have table := writes.table call.writer entry space.toRegisterSpace
  refine ⟨a, table, ?_, ?_⟩
  · intro length pos stream
    exact stream.keep fun k lo hi => writes.machineByte call.writer entry space k
      (by omega) (by omega) (by omega)
  cases answer with
  | none => exact held.failed code driver result
  | some final =>
    obtain ⟨next, fuel, r, total, finished, iter⟩ := result
    have ready : Batch.InCall text domain s (callee start t) r (start+277) (poolBase v)
        (row v id.toNat) a (l.start+97) := ⟨⟨fuel, iter.hit⟩, iter.live, iter.location⟩
    have updated := writes.executed call.writer entry space constants state finished
    refine ⟨next, total, finished.balance, finished.view, finished.fields, ?_⟩
    exact held.invoke call ready updated
      (writes.depth call.writer entry space.toRegisterSpace shared) code driver invoke entry
      (table.target state.driver.data.directory.small target)

theorem AtArguments.loadLiterals
    (args : AtArguments text domain s v caller pc m site start owner l program count addr bytes
      work calls cur fs live b id arity)
    (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width (caller 11) program.length)
    (constants : ArgSpace domain v workspace width addr bytes.length)
    (fields : RegisterFields v m workspace width) (selection : Selection v m id arity)
    (balance : st.remaining = work.remaining.toNat)
    (view : RegisterView v m workspace width st.registers)
    (writer : WriteCode text l writePC cell) (ops : Batch.ArgumentCode text l reader take)
    (read : readArgs banks.length arity.toNat (cur.rest program) =
      some (values.map Arg.literal, rest))
    (model : LiteralEffects effects) (limit : arity.toNat ≤ 15)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width)
    (target : Callee v m (caller 11) program count id.toNat first len peak)
    (code : Layout text start l) (driver : DriverCode text site start l)
    (invoke : Batch.Invoke text l) :
    Link.ThroughMoves text domain
      (LoadedCall text domain v caller pc m site start owner l program count addr bytes work calls
        cur fs live peak b first len workspace width rest
        (loadArgs effects banks (values.map Arg.literal) 0 st)) s := by
  by_cases zero : arity.toNat = 0
  · have empty : arity = 0 := UInt8.toNat_inj.mp zero
    subst arity
    rw [zero] at read
    simp [readArgs] at read
    obtain ⟨rfl, rfl⟩ := read
    have state := args.1.driver
    have length : (cur.rest program).length = cur.len-cur.pos :=
      CSource.Reader.unread_length (state.data.source state.bounds).live
    have same : cur.afterArgs (cur.rest program) = cur := by
      have := state.bounds.1
      unfold Suspended.afterArgs
      rw [length, show cur.len - (cur.len-cur.pos) = cur.pos by omega]
    refine Link.ThroughMoves.done ⟨m, fun _ _ => rfl, fun {_ _} h => h,
      work, rfl, balance, view, fields, ?_⟩
    rw [same]
    exact args.nullary code driver invoke entry target
  obtain ⟨_, _, saved, call, loaded⟩ := args.literals entry (space.cursor args.1.driver.bounds)
    fields selection balance view writer ops read model zero limit capacity
  exact loaded.map fun _ post => post.invoke saved call entry space constants args.1 args.2.1
    target code driver invoke

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
