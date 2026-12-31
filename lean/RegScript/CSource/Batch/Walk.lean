import RegScript.CSource.Batch.Capacity
import RegScript.CSource.Batch.Shared
import RegScript.CSource.Batch.Transfer
import RegScript.CSource.ExecRange.Declared

namespace RegScript.CSource.BatchCursor
open ReleaseControl (Directory Effects Frame Invoke)
open ReleaseReplay (Action)
open Physical (Machine Invocation)

variable {ctx : Invocation}

private def service (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat) : ReleaseBatch.Effects σ :=
  ⟨e.debit,e.move,e.peek,e.write,e.dispatch,call ords ifs⟩

/-- A missing workspace slot would leave the machine stuck. An ordinary
VM failure still has a defined transition with a rejecting result. -/
def replayFrame (e : ReleaseBatch.Effects (Machine ctx)) (arities banks wire : Bytes)
    (s : Machine ctx) : Option (Option (BankMemmove.Memory × Machine ctx × Bytes)) := do
  guard (banks.length ≤ ctx.backing.slots)
  return (replay e (transfer e banks) arities banks.length wire s).map snapshot

theorem replayFrame_eq (e : ReleaseBatch.Effects (Machine ctx))
    (ops : CellServices e.move e.peek e.debit e.write)
    (arities banks wire : Bytes) (s : Machine ctx) (fits : banks.length ≤ ctx.backing.slots)
    (named : Named arities) :
    replayFrame e arities banks wire s =
      some ((ReleaseBatch.replayFrame e arities banks wire s).map snapshot) := by
  simp only [replayFrame,guard,fits,if_true,pure,bind,Option.bind_some,
    replay_shared e ops _ _ _ _ named,ReleaseBatch.nativeReplay_eq]

/-- Leaving a batch preserves its final machine, including all updated
cursor words, and discards only the extra observations. -/
theorem leave_frame (e : ReleaseBatch.Effects (Machine ctx))
    (ops : CellServices e.move e.peek e.debit e.write)
    (arities banks wire : Bytes) (s : Machine ctx) (fits : banks.length ≤ ctx.backing.slots)
    (named : Named arities) :
    (replayFrame e arities banks wire s).map (Option.map (fun p => p.2.1)) =
      some ((ReleaseBatch.replayFrame e arities banks wire s).map Prod.fst) := by
  rw [replayFrame_eq e ops _ _ _ _ fits named]
  cases ReleaseBatch.replayFrame e arities banks wire s <;> rfl

def execute (e : Effects (Machine ctx)) (call : Invoke (Machine ctx))
    (d : Directory) (ords : List Nat) (ifs pc : Nat) (h : UInt8) (tail : Bytes) (s : Machine ctx) (f : Frame) :
    Option (Option (Action (Machine ctx))) :=
  match f with
  | .special (.batch b) _ => do
    let some paid := HeaderProgram.selected.dispatch.paid e.debit e.dispatch s | return none
    let result ← (replayFrame (service e call ords ifs) b.arities b.banks tail paid).map
      (Option.map (fun p => p.2.1))
    return (HeaderCompletion.execute HeaderProgram.selected.batch.result result).map .atom
  | _ => some (ReleaseExecHeader.execute e call d ords ifs pc h tail s f)

theorem execute_eq (e : Effects (Machine ctx)) (ops : CellServices e.move e.peek e.debit e.write)
    (call : Invoke (Machine ctx)) (d : Directory) (ords : List Nat) (ifs pc : Nat) (h : UInt8) (tail : Bytes)
    (s : Machine ctx) (f : Frame) {definition : Option Nat} {loops : Nat}
    (fits : d.cursorBanks.length ≤ ctx.backing.slots) (named : Named (ReleaseControl.arities d))
    (read : ReleaseControl.frame d definition loops h tail = some f) :
    execute e call d ords ifs pc h tail s f =
      some (ReleaseExecHeader.execute e call d ords ifs pc h tail s f) := by
  cases f with
  | ordinary => rfl
  | special a rest =>
    cases a <;> try rfl
    obtain ⟨banks,sizes,room,arity⟩ := BatchScratch.replay_fits read fits named
    simp only [execute,ReleaseExecHeader.execute]
    cases HeaderProgram.selected.dispatch.paid e.debit e.dispatch s with
    | none => rfl
    | some paid =>
      simp only [bind,Option.bind_some,leave_frame (service e call ords ifs) ops _ _ _ paid room arity]
      rw [banks,sizes]
      let out := HeaderCompletion.execute HeaderProgram.selected.batch.result
        ((ReleaseBatch.replayFrame (service e call ords ifs) (ReleaseControl.arities d) d.cursorBanks
          tail paid).map Prod.fst)
      change some (out.map Action.atom) = some (out.bind fun s => some (.atom s))
      cases out <;> rfl

private def header (e : Effects (Machine ctx)) (call : Invoke (Machine ctx))
    (d : Directory) (s : Step.State (Machine ctx)) : Option (Driver.Status × Step.State (Machine ctx)) := do
  let ords ← ReleaseExecHeader.activeOrds [] s
  let r := ScanEngine.window s
  let (h,after) ← Reader.byte? d.main r
  let f ← ReleaseHeader.operands d none s.loops.toNat h d.main after
  let action ← execute e call d ords (s.depth-s.loops).toNat r.pos h
    (after.unread d.main) s.payload f
  match action.bind (ReleaseExecHeader.materialize s (after.unread d.main) f) with
  | none => return (.invalid,s)
  | some t => return (.complete,t)

def step (e : Effects (Machine ctx)) (call : Invoke (Machine ctx)) (d : Directory) :=
  ReleaseExecHeader.stepWith (header e call d)

private theorem bounded (e : Effects (Machine ctx)) (ops : CellServices e.move e.peek e.debit e.write)
    (call : Invoke (Machine ctx)) (d : Directory)
    (fits : d.cursorBanks.length ≤ ctx.backing.slots) (named : Named (ReleaseControl.arities d)) :
    ExecRange.OnFrame ReleaseControl.frame e call d none [] d.main (header e call d) := by
  intro a h tail f live bytes read
  intro ords active inside
  apply Eq.trans _ (ExecRange.standard e call d none [] d.main a h tail f live bytes read ords active inside)
  rw [ReleaseExecHeader.stepWith, ReleaseExecHeader.stepWith, Step.call_header _ _ _ inside,
    Step.call_header _ _ _ inside]
  simp only [Step.withSourceRepeat]
  apply congrArg (Option.map _)
  have one : 1 ≤ (ScanEngine.window a).len - (ScanEngine.window a).pos := by
    rw [← Reader.unread_length live,bytes]
    simp
  have after : ((ScanEngine.window a).skip 1).unread d.main = tail := by rw [Reader.unread_skip,bytes]; rfl
  unfold header ReleaseExecHeader.header ReleaseExecHeader.observe
  cases ords : ReleaseExecHeader.activeOrds [] a with
  | none => rfl
  | some os =>
    simp only [PolicyRead.byte_step live,bytes,List.head?_cons,Option.map_some,bind,Option.bind_some,
      ReleaseHeader.operands_eq d none a.loops.toNat (Reader.skip_live live one) (by decide) h,
      after,read,execute_eq e ops call d _ _ _ _ _ _ _ fits named read,pure,
      List.drop_succ_cons,List.drop_zero]
    cases ReleaseExecHeader.execute e call d os (a.depth-a.loops).toNat
      (ScanEngine.window a).pos h tail a.payload f with
    | none => rfl
    | some action =>
      simp only [Option.bind_some]
      cases ReleaseExecHeader.materialize a tail f action <;> rfl

/-- Even a rejecting run has a defined trace. A failed capacity
check would leave the header without a transition and prevent this. -/
theorem returned (scratch : Driver.Scratch) (e : Effects (Machine ctx))
    (ops : CellServices e.move e.peek e.debit e.write) (call : Invoke (Machine ctx)) (d : Directory) (s : Machine ctx)
    {code : List ReleaseControl.Instr} (size : d.main.length ≤ 4000000)
    (parsed : ReleaseControl.scan d none d.main = .code code)
    (fits : d.cursorBanks.length ≤ ctx.backing.slots) (named : Named (ReleaseControl.arities d)) :
    ∃ tag t, Walk.Returned (step e call d) (Walk.start d.main scratch s) (tag,t) := by
  obtain ⟨tag,t,path,_⟩ := ExecRange.mainWalk e call d d.main scratch s
    (bounded e ops call d fits named) size (BatchScratch.scanned parsed)
  exact ⟨tag,t,path⟩

noncomputable def main (scratch : Driver.Scratch) (e : Effects (Machine ctx))
    (call : Invoke (Machine ctx)) (d : Directory) (s : Machine ctx) : Option (Option (Machine ctx)) :=
  DeclaredWalk.mainUsing scratch d s (step e call d)

/-- A completed preflight suffices even if execution fails in a batch.
Both readers agree on the frames admitted with the actual slot count. -/
theorem main_eq (scratch : Driver.Scratch) (e : Effects (Machine ctx))
    (ops : CellServices e.move e.peek e.debit e.write) (call : Invoke (Machine ctx)) (d : Directory) (s : Machine ctx)
    {code : List ReleaseControl.Instr} (size : d.main.length ≤ 4000000)
    (parsed : ReleaseControl.scan d none d.main = .code code)
    (fits : d.cursorBanks.length ≤ ctx.backing.slots) (named : Named (ReleaseControl.arities d)) :
    main scratch e call d s = some (DeclaredWalk.main scratch e call d s) := by
  have scanned := BatchScratch.scanned parsed
  rw [DeclaredWalk.main_eq _ _ _ _ _ size scanned]
  exact DeclaredWalk.mainUsing_eq scratch e call d s (bounded e ops call d fits named) size scanned

end RegScript.CSource.BatchCursor
