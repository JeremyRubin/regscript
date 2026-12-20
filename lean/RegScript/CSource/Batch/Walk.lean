import RegScript.CSource.Batch.Capacity
import RegScript.CSource.Batch.Replay
import RegScript.CSource.ExecRange.Declared

namespace RegScript.CSource.BatchCursor
open ReleaseControl (Directory Effects Frame Invoke)
open ReleaseReplay (Action)
open BatchScratch (restricted)

abbrev SafePeek (e : Effects σ) := ∀ id age s v, e.peek id age s = some v → age < 2^32

private def service (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat) : ReleaseBatch.Effects σ :=
  ⟨e.debit,e.peek,e.write,e.dispatch,fun id ord => call (ord::ords) ifs id⟩

/-- The outer option checks the precondition of the C memory operations.
An ordinary failed replay still has a defined result, some none. -/
def replayFrame (storage : Storage) (order : Order) (e : ReleaseBatch.Effects σ)
    (routines : Nat) (wire : Bytes) (s : σ) : Option (Option σ) := do
  let (raw,_) ← ReleaseBatch.nativeRaw routines wire
  guard (raw.banks.length ≤ storage.slots)
  let result := replay e order storage.origin raw.arities raw.banks raw.payload raw.visits storage.mem s
  return result.map Prod.snd

theorem replayFrame_eq (storage : Storage) (order : Order) (e : ReleaseBatch.Effects σ) (safe : Bounded e)
    (routines : Nat) (wire : Bytes) (s : σ) {raw : ReleaseBatch.Raw} {rest : Bytes}
    (read : ReleaseBatch.nativeRaw routines wire = some (raw,rest)) (fits : raw.banks.length ≤ storage.slots) :
    replayFrame storage order e routines wire s =
      some ((ReleaseBatch.replayFrame e routines wire s).map Prod.fst) := by
  simp only [replayFrame,ReleaseBatch.replayFrame,read,guard,fits,if_true,pure,bind,Option.bind_some,
    ReleaseBatch.nativeReplay_eq]
  rw [← replay_eq e safe order storage.origin _ _ _ _ storage.mem s]
  cases replay e order storage.origin raw.arities raw.banks raw.payload raw.visits storage.mem s <;> rfl

private def execute (storage : Storage) (order : Order) (e : Effects σ) (call : Invoke σ)
    (d : Directory) (ords : List Nat) (ifs pc : Nat) (h : UInt8) (tail : Bytes) (s : σ) (f : Frame) :
    Option (Option (Action σ)) :=
  match f with
  | .special (.batch _) _ => do
    let some paid := HeaderDispatch.paid e.debit e.dispatch s | return none
    let result ← replayFrame storage order (service e call ords ifs) d.routines.length (tail.drop 1) paid
    return result.map .atom
  | _ => some (ReleaseExecHeader.execute e call d ords ifs pc h tail s f)

private theorem execute_eq (storage : Storage) (order : Order) (e : Effects σ) (safe : SafePeek e)
    (call : Invoke σ) (d : Directory) (ords : List Nat) (ifs pc : Nat) (h : UInt8) (tail : Bytes)
    (s : σ) (f : Frame) {loops : Nat}
    (read : ReleaseControl.frame (restricted d storage.slots) false loops h tail = some f) :
    execute storage order e call d ords ifs pc h tail s f =
      some (ReleaseExecHeader.execute e call d ords ifs pc h tail s f) := by
  cases f with
  | ordinary => rfl
  | special a rest =>
    cases a <;> try rfl
    obtain ⟨raw,found,_,fits⟩ := BatchScratch.replay_fits read
    simp only [execute,ReleaseExecHeader.execute]
    cases HeaderDispatch.paid e.debit e.dispatch s with
    | none => rfl
    | some paid =>
      simp only [bind,Option.bind_some,replayFrame_eq storage order (service e call ords ifs) safe _ _ paid found fits]
      let out := (ReleaseBatch.replayFrame (service e call ords ifs) d.routines.length
        (tail.drop 1) paid).map Prod.fst
      change some (out.map Action.atom) = some (out.bind fun s => some (.atom s))
      cases out <;> rfl

private def header (storage : Storage) (order : Order) (e : Effects σ) (call : Invoke σ)
    (d : Directory) (s : Step.State σ) : Option (Driver.Status × Step.State σ) := do
  let ords ← ReleaseExecHeader.activeOrds [] s
  let r := ScanEngine.window s
  let (h,after) ← Reader.byte? d.main r
  let f ← ReleaseHeader.operands d false s.loops.toNat h d.main after
  let action ← execute storage order e call d ords (s.depth-s.loops).toNat r.pos h
    (after.unread d.main) s.payload f
  match action.bind (ReleaseExecHeader.materialize s (after.unread d.main) f) with
  | none => return (.invalid,s)
  | some t => return (.complete,t)

def step (storage : Storage) (order : Order) (e : Effects σ) (call : Invoke σ) (d : Directory) :=
  ReleaseExecHeader.stepWith (header storage order e call d)

private theorem ordinary (d : Directory) (slots : Nat) (e : Effects σ) (call : Invoke σ) :
    ExecRange.OnFrame e call (restricted d slots) false [] d.main
      (ReleaseExecHeader.header e call d false [] d.main) := by
  intro a h tail f live bytes read
  have full := BatchScratch.frame_read read
  unfold ReleaseExecHeader.header
  simp only [ReleaseExecHeader.observe_eq _ _ _ _ _ _ _ _ _ _ live (by decide),bytes,read,full]

private theorem bounded (storage : Storage) (order : Order) (e : Effects σ) (safe : SafePeek e)
    (call : Invoke σ) (d : Directory) :
    ExecRange.OnFrame e call (restricted d storage.slots) false [] d.main (header storage order e call d) := by
  intro a h tail f live bytes read
  have full := BatchScratch.frame_read read
  apply Eq.trans _ (ordinary d storage.slots e call a h tail f live bytes read)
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
      after,full,execute_eq storage order e safe call d _ _ _ _ _ _ _ read,pure,
      List.drop_succ_cons,List.drop_zero]
    cases ReleaseExecHeader.execute e call d os (a.depth-a.loops).toNat
      (ScanEngine.window a).pos h tail a.payload f <;> rfl

/-- Even a rejecting run has a defined trace. A failed capacity
check would leave the header without a transition and prevent this. -/
theorem returned (storage : Storage) (order : Order) (scratch : Driver.Scratch) (e : Effects σ)
    (safe : SafePeek e) (call : Invoke σ) (d : Directory) (s : σ)
    {code : List ReleaseControl.Instr} (size : d.main.length ≤ 4000000)
    (parsed : ReleaseControl.scan d false d.main = .code code)
    (fits : BatchScratch.peak code ≤ storage.slots) :
    ∃ tag t, Walk.Returned (step storage order e call d) (Walk.start d.main scratch s) (tag,t) := by
  obtain ⟨tag,t,path,_⟩ := ExecRange.mainWalk e call (restricted d storage.slots) d.main scratch s
    (bounded storage order e safe call d) size (BatchScratch.scanned parsed fits)
  exact ⟨tag,t,path⟩

noncomputable def main (storage : Storage) (order : Order) (scratch : Driver.Scratch) (e : Effects σ)
    (call : Invoke σ) (d : Directory) (s : σ) : Option (Option σ) :=
  DeclaredWalk.mainUsing scratch d s (step storage order e call d)

/-- A completed preflight suffices even if execution fails in a batch.
Both readers agree on the frames admitted with the actual slot count. -/
theorem main_eq (storage : Storage) (order : Order) (scratch : Driver.Scratch) (e : Effects σ)
    (safe : SafePeek e) (call : Invoke σ) (d : Directory) (s : σ)
    {code : List ReleaseControl.Instr} (size : d.main.length ≤ 4000000)
    (parsed : ReleaseControl.scan d false d.main = .code code)
    (fits : BatchScratch.peak code ≤ storage.slots) :
    main storage order scratch e call d s = some (DeclaredWalk.main scratch e call d s) := by
  have scanned := BatchScratch.scanned parsed fits
  rw [DeclaredWalk.main,Walk.definition_eq]
  apply (DeclaredWalk.mainUsing_eq scratch e call (restricted d storage.slots) s
    (bounded storage order e safe call d) size scanned).trans
  exact congrArg (fun result => some result.join)
    (DeclaredWalk.mainUsing_eq scratch e call (restricted d storage.slots) s
      (ordinary d storage.slots e call) size scanned).symm

end RegScript.CSource.BatchCursor
