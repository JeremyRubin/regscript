import RegScript.CSource.Batch.Capacity
import RegScript.CSource.Batch.Shared
import RegScript.CSource.Batch.Transfer
import RegScript.CSource.ExecRange.Declared

namespace RegScript.CSource.BatchCursor
open ReleaseControl (Directory Effects Frame Invoke)
open ReleaseReplay (Action)
open BatchScratch (restricted)
open Physical (Machine Invocation)

variable {ctx : Invocation}

private def service (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat) : ReleaseBatch.Effects σ :=
  ⟨e.debit,e.peek,e.write,e.dispatch,fun id ord => call (ord::ords) ifs id⟩

/-- The result retains the final bytes until the caller leaves the
batch. A failed capacity check has no transition. A normal rejection
has a defined transition with no successful result. -/
def replayFrame (order : Order) (e : ReleaseBatch.Effects (Machine ctx))
    (routines : Nat) (wire : Bytes) (s : Machine ctx) :
    Option (Option (BankMemmove.Memory × Machine ctx)) := do
  let (raw,_) ← ReleaseBatch.nativeRaw routines wire
  guard (raw.banks.length ≤ ctx.backing.slots)
  let mem := (s.memory ctx.backing.mem).byte
  let result := replay e (transfer e order raw.banks) ctx.backing.origin
    raw.arities raw.banks.length raw.payload raw.visits mem s
  return result.map fun (m,t) => ((t.memory m).byte,t)

/-- Compare the entire resulting memory before projecting the receipt.
The same reservation supplies the cursor bound, base and bank bytes. -/
theorem replayFrame_eq (order : Order) (e : ReleaseBatch.Effects (Machine ctx))
    (ops : CellServices e.peek e.debit e.write)
    (routines : Nat) (wire : Bytes) (s : Machine ctx) {raw : ReleaseBatch.Raw} {rest : Bytes}
    (read : ReleaseBatch.nativeRaw routines wire = some (raw,rest)) (fits : raw.banks.length ≤ ctx.backing.slots)
    (named : Named raw.arities) :
    replayFrame order e routines wire s = some
      ((replay e (load e order ctx.backing.origin raw.banks) ctx.backing.origin
          raw.arities raw.banks.length raw.payload raw.visits ctx.backing.mem s).map
        fun (m,t) => ((t.memory m).byte,t)) := by
  simp only [replayFrame,read,guard,fits,if_true,pure,bind,Option.bind_some]
  rw [replay_named e (transfer_eq e ops order _ fits) _ named]
  exact congrArg some (replay_shared s e order _ _ _ fits _ _)

/-- Every visit resets all selected cursors. Their final contents
can be discarded at the frame boundary, including before another
batch with a different number of selected banks. -/
theorem leave_frame (order : Order) (e : ReleaseBatch.Effects (Machine ctx))
    (ops : CellServices e.peek e.debit e.write)
    (routines : Nat) (wire : Bytes) (s : Machine ctx) {raw : ReleaseBatch.Raw} {rest : Bytes}
    (read : ReleaseBatch.nativeRaw routines wire = some (raw,rest)) (fits : raw.banks.length ≤ ctx.backing.slots)
    (named : Named raw.arities) :
    (replayFrame order e routines wire s).map (Option.map Prod.snd) =
      some ((ReleaseBatch.replayFrame e routines wire s).map Prod.fst) := by
  rw [replayFrame_eq order e ops _ _ _ read fits named]
  simp only [Option.map_some,Option.map_map,Function.comp_def,ReleaseBatch.replayFrame,read,
    pure,bind,Option.bind_some,ReleaseBatch.nativeReplay_eq]
  rw [← replay_eq e (CellServices.bounded ops) order ctx.backing.origin _ _ _ _ ctx.backing.mem s]
  cases replay e (load e order ctx.backing.origin raw.banks) ctx.backing.origin
      raw.arities raw.banks.length raw.payload raw.visits ctx.backing.mem s <;> rfl

private def execute (order : Order) (e : Effects (Machine ctx)) (call : Invoke (Machine ctx))
    (d : Directory) (ords : List Nat) (ifs pc : Nat) (h : UInt8) (tail : Bytes) (s : Machine ctx) (f : Frame) :
    Option (Option (Action (Machine ctx))) :=
  match f with
  | .special (.batch _) _ => do
    let some paid := HeaderProgram.selected.dispatch.paid e.debit e.dispatch s | return none
    let result ← (replayFrame order (service e call ords ifs) d.routines.length (tail.drop 1) paid).map
      (Option.map Prod.snd)
    return (HeaderCompletion.execute HeaderProgram.selected.batch.result result).map .atom
  | _ => some (ReleaseExecHeader.execute e call d ords ifs pc h tail s f)

private theorem execute_eq (order : Order) (e : Effects (Machine ctx)) (ops : CellServices e.peek e.debit e.write)
    (call : Invoke (Machine ctx)) (d : Directory) (ords : List Nat) (ifs pc : Nat) (h : UInt8) (tail : Bytes)
    (s : Machine ctx) (f : Frame) {loops : Nat}
    (read : ReleaseControl.frame (restricted d ctx.backing.slots) false loops h tail = some f) :
    execute order e call d ords ifs pc h tail s f =
      some (ReleaseExecHeader.execute e call d ords ifs pc h tail s f) := by
  cases f with
  | ordinary => rfl
  | special a rest =>
    cases a <;> try rfl
    obtain ⟨raw,found,_,fits,named⟩ := BatchScratch.replay_fits read
    simp only [execute,ReleaseExecHeader.execute]
    cases HeaderProgram.selected.dispatch.paid e.debit e.dispatch s with
    | none => rfl
    | some paid =>
      simp only [bind,Option.bind_some,leave_frame order (service e call ords ifs) ops _ _ paid found fits named]
      let out := HeaderCompletion.execute HeaderProgram.selected.batch.result
        ((ReleaseBatch.replayFrame (service e call ords ifs) d.routines.length
          (tail.drop 1) paid).map Prod.fst)
      change some (out.map Action.atom) = some (out.bind fun s => some (.atom s))
      cases out <;> rfl

private def header (order : Order) (e : Effects (Machine ctx)) (call : Invoke (Machine ctx))
    (d : Directory) (s : Step.State (Machine ctx)) : Option (Driver.Status × Step.State (Machine ctx)) := do
  let ords ← ReleaseExecHeader.activeOrds [] s
  let r := ScanEngine.window s
  let (h,after) ← Reader.byte? d.main r
  let f ← ReleaseHeader.operands d false s.loops.toNat h d.main after
  let action ← execute order e call d ords (s.depth-s.loops).toNat r.pos h
    (after.unread d.main) s.payload f
  match action.bind (ReleaseExecHeader.materialize s (after.unread d.main) f) with
  | none => return (.invalid,s)
  | some t => return (.complete,t)

def step (order : Order) (e : Effects (Machine ctx)) (call : Invoke (Machine ctx)) (d : Directory) :=
  ReleaseExecHeader.stepWith (header order e call d)

private theorem ordinary (d : Directory) (slots : Nat) (e : Effects (Machine ctx)) (call : Invoke (Machine ctx)) :
    ExecRange.OnFrame e call (restricted d slots) false [] d.main
      (ReleaseExecHeader.header e call d false [] d.main) := by
  intro a h tail f live bytes read
  have full := BatchScratch.frame_read read
  unfold ReleaseExecHeader.header
  simp only [ReleaseExecHeader.observe_eq _ _ _ _ _ _ _ _ _ _ live (by decide),bytes,read,full]

private theorem bounded (order : Order) (e : Effects (Machine ctx)) (ops : CellServices e.peek e.debit e.write)
    (call : Invoke (Machine ctx)) (d : Directory) :
    ExecRange.OnFrame e call (restricted d ctx.backing.slots) false [] d.main (header order e call d) := by
  intro a h tail f live bytes read
  have full := BatchScratch.frame_read read
  apply Eq.trans _ (ordinary d ctx.backing.slots e call a h tail f live bytes read)
  have one : 1 ≤ (ScanEngine.window a).len - (ScanEngine.window a).pos := by
    rw [← Reader.unread_length live,bytes]
    simp
  have after : ((ScanEngine.window a).skip 1).unread d.main = tail := by rw [Reader.unread_skip,bytes]; rfl
  unfold header ReleaseExecHeader.header ReleaseExecHeader.observe
  cases ords : ReleaseExecHeader.activeOrds [] a with
  | none => rfl
  | some os =>
    simp only [PolicyRead.byte_step live,bytes,List.head?_cons,Option.map_some,bind,Option.bind_some,
      ReleaseHeader.operands_eq d false a.loops.toNat (Reader.skip_live live one) (by decide) h,
      after,full,execute_eq order e ops call d _ _ _ _ _ _ _ read,pure,
      List.drop_succ_cons,List.drop_zero]
    cases ReleaseExecHeader.execute e call d os (a.depth-a.loops).toNat
      (ScanEngine.window a).pos h tail a.payload f with
    | none => rfl
    | some action =>
      simp only [Option.bind_some]
      cases ReleaseExecHeader.materialize a tail f action <;> rfl

/-- Even a rejecting run has a defined trace. A failed capacity
check would leave the header without a transition and prevent this. -/
theorem returned (order : Order) (scratch : Driver.Scratch) (e : Effects (Machine ctx))
    (ops : CellServices e.peek e.debit e.write) (call : Invoke (Machine ctx)) (d : Directory) (s : Machine ctx)
    {code : List ReleaseControl.Instr} (size : d.main.length ≤ 4000000)
    (parsed : ReleaseControl.scan d false d.main = .code code)
    (fits : BatchScratch.peak code ≤ ctx.backing.slots) :
    ∃ tag t, Walk.Returned (step order e call d) (Walk.start d.main scratch s) (tag,t) := by
  obtain ⟨tag,t,path,_⟩ := ExecRange.mainWalk e call (restricted d ctx.backing.slots) d.main scratch s
    (bounded order e ops call d) size (BatchScratch.scanned parsed fits)
  exact ⟨tag,t,path⟩

noncomputable def main (order : Order) (scratch : Driver.Scratch) (e : Effects (Machine ctx))
    (call : Invoke (Machine ctx)) (d : Directory) (s : Machine ctx) : Option (Option (Machine ctx)) :=
  DeclaredWalk.mainUsing scratch d s (step order e call d)

/-- A completed preflight suffices even if execution fails in a batch.
Both readers agree on the frames admitted with the actual slot count. -/
theorem main_eq (order : Order) (scratch : Driver.Scratch) (e : Effects (Machine ctx))
    (ops : CellServices e.peek e.debit e.write) (call : Invoke (Machine ctx)) (d : Directory) (s : Machine ctx)
    {code : List ReleaseControl.Instr} (size : d.main.length ≤ 4000000)
    (parsed : ReleaseControl.scan d false d.main = .code code)
    (fits : BatchScratch.peak code ≤ ctx.backing.slots) :
    main order scratch e call d s = some (DeclaredWalk.main scratch e call d s) := by
  have scanned := BatchScratch.scanned parsed fits
  rw [DeclaredWalk.main,Walk.definition_eq]
  apply (DeclaredWalk.mainUsing_eq scratch e call (restricted d ctx.backing.slots) s
    (bounded order e ops call d) size scanned).trans
  exact congrArg (fun result => some result.join)
    (DeclaredWalk.mainUsing_eq scratch e call (restricted d ctx.backing.slots) s
      (ordinary d ctx.backing.slots e call) size scanned).symm

end RegScript.CSource.BatchCursor
