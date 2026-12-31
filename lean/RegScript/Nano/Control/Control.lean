import RegScript.Nano.Bank.Initialization
import RegScript.ReleaseInterpreter
import RegScript.DirectoryArity
import RegScript.Nano.Circuit.Layout
import RegScript.Nano.Arithmetic
import RegScript.Nano.Directory
import RegScript.Nano.Directory.Spans
import RegScript.Nano.Control.RecordTape
import RegScript.Nano.Control.TokenWalk
import RegScript.Nano.Program.ActiveScan

namespace RegScript.NanoBase.Control

open ReleaseControl Arithmetic

theorem valid {program : Bytes} {d : Directory} {cost : Nat}
    (ok : ReleaseDirectory.parse program = some (d,cost)) : BatchPolicy.Valid d := by
  have info := DirectorySpans.facts ok
  exact ⟨info.banks,info.cursors,info.routines,info.arities,info.returns,info.starts,ReleaseDirectory.arity_bound ok⟩

def scan (d : Directory) (ok : BatchPolicy.Valid d) (definition : Option Nat) (wire : Bytes) : Parsed :=
  RecordTape.scan d ok definition wire

theorem scan_eq (d : Directory) (ok : BatchPolicy.Valid d) (definition : Option Nat) (wire : Bytes) :
    scan d ok definition wire = ReleaseControl.scan d definition wire Scanner.frame :=
  RecordTape.scan_eq d ok definition wire

/-- A routine and its caller must use the same byte interpretation
during preflight and the later token walk. -/
private structure Parser where
  reader : FrameReader
  partitions : ProgramTokens.Partitions reader
  scan : ∀ d : Directory, BatchPolicy.Valid d → Option Nat → Bytes → Parsed
  scan_eq : ∀ d ok mode wire, scan d ok mode wire = ReleaseControl.scan d mode wire reader

section
variable (parser : Parser)

private def routine (d : Directory) (ok : BatchPolicy.Valid d) (body : Nat × Bytes) : Option Routine := do
  let .code code := parser.scan d ok (some body.1) body.2 | none
  return ⟨code, Layout.peaks ⟨0,0⟩ ⟨0,0⟩ code⟩

private theorem routine_eq (d : Directory) (ok : BatchPolicy.Valid d) :
    routine parser d ok = routineUsing parser.reader d := by
  funext body
  simp only [routine, routineUsing, parser.scan_eq, Layout.peaks_eq]
  cases ReleaseControl.scan d (some body.1) body.2 parser.reader <;> rfl

private def executeBytes (e : Effects σ) (call : Invoke σ) (d : Directory) (mode : Option Nat) (wire : Bytes)
    (ords : List Nat) (ifs : Nat) (s : σ) := TokenWalk.execute (ProgramTokens.sourceUsing parser.reader d mode wire)
      e call wire.length 0 wire.length ⟨0,0⟩ ords ifs s

private theorem executeBytes_eq (e : Effects σ) (call : Invoke σ) (d : Directory) (mode : Option Nat) (wire : Bytes)
    (code : List Instr) {valid : BatchPolicy.Valid d} (ok : parser.scan d valid mode wire=.code code)
    (ords : List Nat) (ifs : Nat) (s : σ) :
    executeBytes parser e call d mode wire ords ifs s = execList e call ords ifs s code := by
  apply TokenWalk.execute_eq _ mode.isSome e call _ _ _ _ code _ ords ifs s
  rw [parser.scan_eq, ← ProgramTokens.scanUsing_eq parser.partitions] at ok
  exact ok

/-- Each edge enters a strictly earlier body or triggers a scan marker.
An alias resolves to the same start as its target. -/
private def invokeBytes (e : Effects σ) (d : Directory) (defs : List Routine) : Nat → Invoke σ
  | 0, _, _, _, _ => none
  | fuel+1, ords, ifs, id, s => do
    let defn ← defs[id]?
    guard (defn.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧ defn.peak.branches + ifs ≤ RoutineDepth.conditionalLimit)
    let (pc,wire) ← (d.starts.2.zip d.routines)[id]?
    executeBytes parser (e.callee id) (invokeBytes e d defs fuel) d (some pc) wire ords ifs s

private theorem mapped (d : Directory) (valid : BatchPolicy.Valid d) (xs : List (Nat × Bytes)) (rs : List Routine)
    (ok : xs.mapM (routine parser d valid)=some rs) (id : Nat) :
    (xs[id]?).bind (routine parser d valid) = rs[id]? := by
  induction xs generalizing rs id with
  | nil => cases ok; simp
  | cons x xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at ok
    rcases ok with ⟨r,head,tail,done,eqn⟩
    cases eqn
    cases id with
    | zero => simpa using head
    | succ id => simpa using ih tail done id

private theorem invokeBytes_eq (e : Effects σ) (d : Directory) (defs : List Routine) {ok : BatchPolicy.Valid d}
    (parsed : (d.starts.2.zip d.routines).mapM (routine parser d ok)=some defs) (fuel : Nat) :
    invokeBytes parser e d defs fuel = invokeFuel e defs fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext ords ifs id s
    cases found : defs[id]? with
    | none => simp [invokeBytes,invokeFuel,found]
    | some r =>
      have match_ := (mapped parser d ok _ defs parsed id).trans found
      rcases Option.bind_eq_some_iff.mp match_ with ⟨⟨pc,wire⟩,raw,known⟩
      unfold routine at known
      cases framed : parser.scan d ok (some pc) wire with
      | invalid | success => simp [framed] at known
      | code code =>
        simp [framed] at known
        subst r
        rw [invokeBytes,invokeFuel,ih]
        simp [found,raw,executeBytes_eq parser _ _ _ _ _ _ framed]

open ReleaseMachine

private def initialBanks : List ReleaseDirectory.Bank → List Bank
  | [] => [⟨⟨520,1000,true⟩,[]⟩]
  | banks => banks.map BankArena.fresh

private theorem initial_eq : initialBanks = ReleaseInterpreter.initialBanks := by
  funext banks
  cases banks <;> simp [initialBanks,ReleaseInterpreter.initialBanks,BankArena.fresh_eq]

private def runUsing (services : ReleaseMachine.Host → ReleaseControl.Effects State)
    (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) : Option State :=
  match hit : Directory.parse program with
  | none => none
  | some (d,cost) => do
    let ok := valid (show ReleaseDirectory.parse program = some (d,cost) by rw [← Directory.parse_eq]; exact hit)
    guard (!lt remaining cost)
    let start : State := {
      banks := initialBanks d.banks
      ages := List.replicate d.cursorBanks.length 0
      stream
      remaining := sub remaining cost }
    let .ready defs ← scanDefinitions (fun code => ⟨code, Layout.peaks ⟨0,0⟩ ⟨0,0⟩ code⟩)
      (fun body => parser.scan d ok (some body.1) body.2) (d.starts.2.zip d.routines) | some start
    match parser.scan d ok none d.main with
    | .invalid => none
    | .success => some start
    | .code _ =>
      let e := (services {host with program}).located d
      let result ← executeBytes parser e (invokeBytes parser e d defs defs.length) d none d.main [] 0 start
      guard result.stream.isEmpty
      return result

private theorem runUsing_eq (services : ReleaseMachine.Host → ReleaseControl.Effects State) :
    runUsing parser services = ReleaseInterpreter.runWithEffects services parser.reader := by
  funext host program stream remaining
  unfold runUsing ReleaseInterpreter.runWithEffects
  rw [← Directory.parse_eq]
  split
  · rename_i hit; rw [hit]; rfl
  · rename_i d cost hit
    simp only [hit]
    let ok := valid (show ReleaseDirectory.parse program = some (d,cost) by rw [← Directory.parse_eq]; exact hit)
    simp only [lt_eq,sub_eq,initial_eq,Layout.peaks_eq,parser.scan_eq,definitionsUsing,bind,Option.bind_some]
    rw [show (fun code => Routine.mk code (RoutineDepth.bounds (traceList ⟨0,0⟩ code))) = summarize from rfl]
    cases parsed : scanDefinitions summarize (fun body => ReleaseControl.scan d (some body.1) body.2 parser.reader)
        (d.starts.2.zip d.routines) with
    | none => simp
    | some result =>
      cases result with
      | success => simp
      | ready defs =>
        have found := (ready_iff parser.reader d _ defs).mp parsed
        rw [← routine_eq parser d ok] at found
        rw [← parser.scan_eq d ok none d.main]
        cases framed : parser.scan d ok none d.main with
        | invalid | success => simp
        | code main =>
          simp [executeBytes_eq parser _ _ _ _ _ _ framed, invokeBytes_eq parser _ _ _ found,invoke]

end

private def baseParser : Parser where
  reader := CompiledScan.read
  partitions := by rw [CompiledScan.read_eq, Scanner.frame_eq]; exact ReleaseControl.frame_parts
  scan := scan
  scan_eq := by rw [CompiledScan.read_eq]; exact scan_eq

private def activeParser : Parser where
  reader := ActiveScan.reader
  partitions := ActiveScan.partitions
  scan d _ := ActiveScan.scan d
  scan_eq d _ := ActiveScan.scan_eq d

def runWithEffects := runUsing baseParser

theorem runWithEffects_eq (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State) :
    runWithEffects services = ReleaseInterpreter.runWithEffects services Scanner.frame := by
  rw [runWithEffects, runUsing_eq]
  exact congrArg (ReleaseInterpreter.runWithEffects services) CompiledScan.read_eq

def activeRunWithEffects := runUsing activeParser

theorem activeRunWithEffects_eq (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State) :
    activeRunWithEffects services = ReleaseInterpreter.runWithEffects services Extensions.reader := by
  rw [activeRunWithEffects, runUsing_eq]
  exact congrArg (ReleaseInterpreter.runWithEffects services) ActiveScan.reader_eq

end RegScript.NanoBase.Control
