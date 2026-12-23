import RegScript.Nano.Bank.Initialization
import RegScript.ReleaseInterpreter
import RegScript.Nano.Circuit.Layout
import RegScript.Nano.Arithmetic
import RegScript.Nano.Directory
import RegScript.Nano.Control.RecordTape
import RegScript.Nano.Control.TokenWalk

namespace RegScript.NanoBase.Control

open ReleaseControl Arithmetic

def scan (d : ReleaseControl.Directory) (definition : Bool) (wire : Bytes) : Parsed :=
  RecordTape.scan d definition wire

theorem scan_eq (d : ReleaseControl.Directory) (definition : Bool) (wire : Bytes) :
    scan d definition wire = ReleaseControl.scan d definition wire Scanner.frame :=
  RecordTape.scan_eq d definition wire

private def routine (d : ReleaseControl.Directory) (body : Bytes) : Option Routine := do
  let .code code := scan d true body | none
  return ⟨code, Layout.peaks ⟨0,0⟩ ⟨0,0⟩ code⟩

private theorem routine_eq (d : ReleaseControl.Directory) : routine d = routineUsing Scanner.frame d := by
  funext body
  simp only [routine, routineUsing, scan_eq, Layout.peaks_eq]
  cases ReleaseControl.scan d true body Scanner.frame <;> rfl

private theorem range_scanned (d : Directory) (mode : Bool) (wire : Bytes) (xs : List Instr)
    (ok : scan d mode wire=.code xs) :
    ProgramTokens.range (ProgramTokens.source d mode wire) mode wire.length 0 wire.length ⟨0,0⟩ [] = .code xs := by
  simpa only [scan,RecordTape.scan_packed,ProgramTokens.scan] using ok

private def executeBytes (e : Effects σ) (call : Invoke σ) (d : Directory) (mode : Bool) (wire : Bytes)
    (ords : List Nat) (ifs : Nat) (s : σ) := TokenWalk.execute (ProgramTokens.source d mode wire)
      e call wire.length 0 wire.length ⟨0,0⟩ ords ifs s

private theorem executeBytes_eq (e : Effects σ) (call : Invoke σ) (d : Directory) (mode : Bool) (wire : Bytes)
    (code : List Instr) (ok : scan d mode wire=.code code) (ords : List Nat) (ifs : Nat) (s : σ) :
    executeBytes e call d mode wire ords ifs s = execList e call ords ifs s code :=
  TokenWalk.execute_eq _ mode e call _ _ _ _ code (range_scanned _ _ _ _ ok) ords ifs s

private def invokeBytes (e : Effects σ) (d : Directory) (defs : List Routine) (ords : List Nat) (ifs id : Nat)
    (s : σ) : Option σ := do
  let defn ← defs[id]?
  guard (defn.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧ defn.peak.branches + ifs ≤ RoutineDepth.conditionalLimit)
  let wire ← d.routines[id]?
  executeBytes (e.callee id) (fun _ _ _ _ => none) d true wire ords ifs s

private theorem mapped (d : Directory) (xs : List Bytes) (rs : List Routine)
    (ok : xs.mapM (routine d)=some rs) (id : Nat) :
    (xs[id]?).bind (routine d) = rs[id]? := by
  induction xs generalizing rs id with
  | nil => cases ok; simp
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at ok
    rcases ok with ⟨r,head,tail,done,eqn⟩
    cases eqn
    cases id with
    | zero => simpa using head
    | succ id => simpa using ih tail done id

private theorem invokeBytes_eq (e : Effects σ) (d : Directory) (defs : List Routine)
    (parsed : d.routines.mapM (routine d)=some defs) : invokeBytes e d defs = invoke e defs := by
  funext ords ifs id s
  cases found : defs[id]? with
  | none => simp [invokeBytes,invoke,found]
  | some r =>
    have match_ := (mapped d d.routines defs parsed id).trans found
    rcases Option.bind_eq_some_iff.mp match_ with ⟨wire,raw,known⟩
    unfold routine at known
    cases framed : scan d true wire with
    | invalid | success => simp [framed] at known
    | code code =>
      simp [framed] at known
      subst r
      simp [invokeBytes,invoke,found,raw,executeBytes_eq _ _ _ _ _ _ framed]

open ReleaseMachine

def runWithEffects (services : ReleaseMachine.Host → ReleaseControl.Effects State)
    (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) : Option State := do
  let (d, cost) ← Directory.parse program
  guard (!lt remaining cost)
  let start : State := {banks := d.banks.map BankArena.fresh, stream, remaining := sub remaining cost}
  let .ready defs ← scanDefinitions (fun code => ⟨code, Layout.peaks ⟨0,0⟩ ⟨0,0⟩ code⟩) (scan d true) d.routines | some start
  match scan d false d.main with
  | .invalid => none
  | .success => some start
  | .code _ =>
    let e := (services {host with program}).located d
    let result ← executeBytes e (invokeBytes e d defs) d false d.main [] 0 start
    guard result.stream.isEmpty
    return result

theorem runWithEffects_eq (services : ReleaseMachine.Host → ReleaseControl.Effects State) :
    runWithEffects services = ReleaseInterpreter.runWithEffects services Scanner.frame := by
  funext host program stream remaining
  unfold runWithEffects ReleaseInterpreter.runWithEffects
  simp only [Directory.parse_eq,BankArena.fresh_eq]
  congr 1
  funext pair
  rcases pair with ⟨d,cost⟩
  simp only [lt_eq,sub_eq]
  have read : scan d true = fun body => ReleaseControl.scan d true body Scanner.frame := by
    funext body; exact scan_eq ..
  simp only [Layout.peaks_eq,read,definitionsUsing]
  rw [show (fun code => Routine.mk code (RoutineDepth.bounds (traceList ⟨0,0⟩ code))) = summarize from rfl]
  cases parsed : scanDefinitions summarize (fun body => ReleaseControl.scan d true body Scanner.frame) d.routines with
  | none => simp
  | some result =>
    cases result with
    | success => simp
    | ready defs =>
      have found := (ready_iff Scanner.frame d d.routines defs).mp parsed
      rw [← routine_eq] at found
      cases framed : scan d false d.main with
      | invalid | success => simp [← scan_eq,framed]
      | code main =>
        simp [← scan_eq,framed,executeBytes_eq _ _ _ _ _ _ framed,
          invokeBytes_eq _ _ _ found]

end RegScript.NanoBase.Control
