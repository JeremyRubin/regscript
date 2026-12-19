import RegScript.BatchCursorReplay
import RegScript.CSourceDeclaredWalk

namespace RegScript.CSource.BatchCursor
open ReleaseControl (Directory Effects Frame Invoke)
open ReleaseReplay (Action)

abbrev SafePeek (e : Effects σ) := ∀ id age s v, e.peek id age s = some v → age < 2^32

private def service (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat) : ReleaseBatch.Effects σ :=
  ⟨e.debit,e.peek,e.write,e.dispatch,fun id ord => call (ord::ords) ifs id⟩

def scanned (storage : Storage) (order : Order) (e : ReleaseBatch.Effects σ)
    (routines banks free : Nat) (wire : Bytes) (s : σ) : Option (σ × Bytes) := do
  let (raw,rest) ← ReleaseBatch.readRaw routines wire
  guard (raw.banks.length ≤ free/4)
  guard (raw.arities.all fun b => b.toNat ≤ 15)
  guard (raw.banks.all fun b => b.toNat < banks)
  let _ ← ReleaseBatch.records raw.arities raw.banks.length raw.payload.length raw.payload
  let (_,next) ← replay e order storage.origin raw.arities raw.banks raw.payload raw.visits storage.mem s
  return (next,rest)

theorem scanned_eq (storage : Storage) (order : Order) (e : ReleaseBatch.Effects σ) (safe : Bounded e)
    (routines banks free : Nat) (wire : Bytes) (s : σ) :
    scanned storage order e routines banks free wire s = ReleaseBatch.scannedReplay e routines banks free wire s := by
  unfold scanned ReleaseBatch.scannedReplay
  simp only [ReleaseBatch.nativeRaw_eq, ReleaseBatch.nativeReplay_eq]
  congr 1
  funext raw
  obtain ⟨raw,rest⟩ := raw
  dsimp only
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  rw [← replay_eq e safe order storage.origin _ _ _ _ storage.mem s]
  cases replay e order storage.origin raw.arities raw.banks raw.payload raw.visits storage.mem s <;> rfl

/-- The BATCH arm reads the supplied workspace. Other dispatch arms use the
same execution service as the ordinary source walker. -/
private def execute (storage : Storage) (order : Order) (e : Effects σ) (call : Invoke σ)
    (d : Directory) (ords : List Nat) (ifs pc : Nat) (h : UInt8) (tail : Bytes) (s : σ) (f : Frame) :
    Option (Action σ) :=
  match f with
  | .special (.batch _) _ => do
    let paid := e.dispatch (← e.debit ReleaseHeader.dispatchCost s)
    let (s,_) ← scanned storage order (service e call ords ifs) d.routines.length d.banks.length
      (520000-d.bankBytes) (tail.drop 1) paid
    return .atom s
  | _ => ReleaseExecHeader.execute e call d ords ifs pc h tail s f

private theorem execute_eq (storage : Storage) (order : Order) (e : Effects σ) (safe : SafePeek e)
    (call : Invoke σ) (d : Directory) (ords : List Nat) (ifs pc : Nat) (h : UInt8) (tail : Bytes)
    (s : σ) (f : Frame) : execute storage order e call d ords ifs pc h tail s f =
      ReleaseExecHeader.execute e call d ords ifs pc h tail s f := by
  cases f with
  | ordinary => rfl
  | special a rest =>
    cases a <;> try rfl
    simp only [execute,ReleaseExecHeader.execute]
    congr 1
    funext paid
    rw [scanned_eq storage order (service e call ords ifs) safe]
    let out := ReleaseBatch.scannedReplay (service e call ords ifs) d.routines.length d.banks.length
      (520000-d.bankBytes) (tail.drop 1) (e.dispatch paid)
    change (out.bind (fun (s,_) => some (Action.atom s))) = ((out.map Prod.fst).bind (fun s => some (.atom s)))
    cases out <;> rfl

private def observe (storage : Storage) (order : Order) (e : Effects σ) (call : Invoke σ)
    (d : Directory) (loops : Nat) (ords : List Nat) (ifs : Nat) (r : Reader) (s : σ) := do
  let (h,after) ← Reader.byte? d.main r
  let f ← ReleaseHeader.operands d false loops h d.main after
  return (f, ← execute storage order e call d ords ifs r.pos h (after.unread d.main) s f)

private def header (storage : Storage) (order : Order) (e : Effects σ) (call : Invoke σ)
    (d : Directory) (s : Step.State σ) : Option (Driver.Status × Step.State σ) := do
  let ords ← ReleaseExecHeader.activeOrds [] s
  let r := ScanEngine.window s
  match observe storage order e call d s.loops.toNat ords (s.depth-s.loops).toNat r s.payload with
  | none => return (.invalid,s)
  | some (f,a) =>
    match ReleaseExecHeader.materialize s ((r.unread d.main).drop 1) f a with
    | none => return (.invalid,s)
    | some t => return (.complete,t)

def step (storage : Storage) (order : Order) (e : Effects σ) (call : Invoke σ) (d : Directory) :=
  Step.call ⟨false,false⟩ (Step.withSourceRepeat (fun _ => header storage order e call d))

theorem step_eq (storage : Storage) (order : Order) (e : Effects σ) (safe : SafePeek e) (call : Invoke σ)
    (d : Directory) : step storage order e call d = ReleaseExecHeader.step e call d false [] d.main := by
  have obs : ∀ loops ords ifs r s, observe storage order e call d loops ords ifs r s =
      ReleaseExecHeader.observe e call d false loops ords ifs d.main r s := by
    intro loops ords ifs r s
    simp only [observe,ReleaseExecHeader.observe,execute_eq storage order e safe]
  have eq : header storage order e call d = ReleaseExecHeader.header e call d false [] d.main := by
    funext s
    simp only [header,ReleaseExecHeader.header,obs]
    rfl
  funext s
  simp only [step,ReleaseExecHeader.step,eq]

noncomputable def main (storage : Storage) (order : Order) (scratch : Driver.Scratch) (e : Effects σ)
    (call : Invoke σ) (d : Directory) (s : σ) : Option σ :=
  DeclaredWalk.mainUsing scratch d s (step storage order e call d)

theorem main_eq (storage : Storage) (order : Order) (scratch : Driver.Scratch) (e : Effects σ)
    (safe : SafePeek e) (call : Invoke σ) (d : Directory) (s : σ) :
    main storage order scratch e call d s = DeclaredWalk.main scratch e call d s := by
  simp only [main,DeclaredWalk.main,Walk.definition_eq,step_eq storage order e safe]

end RegScript.CSource.BatchCursor
