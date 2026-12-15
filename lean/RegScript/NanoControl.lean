import RegScript.NanoBankInitialization
import RegScript.ReleaseInterpreter
import RegScript.NanoValueTest
import RegScript.NanoLayout
import RegScript.NanoBatch
import RegScript.NanoArithmetic
import RegScript.NanoDirectory
import RegScript.NanoProgramFrame

namespace RegScript.NanoBase.Control

open ReleaseControl Arithmetic

def scan (d : ReleaseControl.Directory) (definition : Bool) (wire : Bytes) : Parsed :=
  ProgramFrame.scan d definition wire

theorem scan_eq (d : ReleaseControl.Directory) (definition : Bool) (wire : Bytes) :
    scan d definition wire = ReleaseControl.scan d definition wire Scanner.frame :=
  ProgramFrame.scan_eq d definition wire

private def routine (d : ReleaseControl.Directory) (body : Bytes) : Option Routine := do
  let .code code := scan d true body | none
  return ⟨code, Layout.peaks ⟨0,0⟩ ⟨0,0⟩ code⟩

private theorem routine_eq (d : ReleaseControl.Directory) : routine d = routineUsing Scanner.frame d := by
  funext body
  simp only [routine, routineUsing, scan_eq, Layout.peaks_eq]
  cases ReleaseControl.scan d true body Scanner.frame <;> rfl

private def atom (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat)
    (offset : Nat) (s : σ) : Atom → Option σ
  | .ordinary hdr args => e.ordinary ords offset hdr args s
  | .bank dst kind id age => e.bank ords dst kind id age s
  | .call id => call ords ifs id s
  | .batch batch => Batch.execute {
      debit := e.debit, peek := e.peek, write := e.write, dispatch := e.dispatch,
      call := fun id ord => call (ord :: ords) ifs id } batch s

private theorem atom_eq (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs off : Nat) (s : σ)
    (a : Atom) : atom e call ords ifs off s a = runAtom e call ords ifs off s a := by
  cases a <;> first | rfl | apply Batch.execute_eq

mutual
  def step (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat)
      (s : σ) (i : Instr) : Option σ := do
    let s := e.dispatch (← e.debit 1 s)
    match i with
    | .atom offset a => atom e call ords ifs offset s a
    | .branch cond yes no =>
      let (value, s) ← e.source ords cond s
      let chosen ← ValueTest.choose value
      if chosen then walk e call ords (add ifs 1) s yes else walk e call ords (add ifs 1) s no
    | .loop last size body =>
      guard (lt 0 size)
      let s ← e.debit ((add size 7) / 8) s
      (List.range (add last.toNat 1)).foldlM
        (fun state ord => walk e call (ord::ords) ifs state body) s
  def walk (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat) :
      σ → List Instr → Option σ
    | s, [] => some s
    | s, i::is => do walk e call ords ifs (← step e call ords ifs s i) is
end

def invokeRoutine (e : Effects σ) (defs : List Routine) (ords : List Nat)
    (ifs id : Nat) (s : σ) : Option σ := do
  let r ← defs[id]?
  guard (!lt RoutineDepth.repeatLimit (add r.peak.loops ords.length) &&
         !lt RoutineDepth.conditionalLimit (add r.peak.branches ifs))
  walk e (fun _ _ _ _ => none) ords ifs s r.code

private theorem choose {α : Type} (v : Bytes) (yes no : Option α) :
    (do let chosen ← ValueTest.choose v; if chosen then yes else no) =
    (match v with | [] => no | [1] => yes | _ => none) := by
  rw [ValueTest.choose_eq]
  cases v with
  | nil => rfl
  | cons a as =>
    cases as with
    | nil => by_cases one : a = 1 <;> simp [ValueTest.canonical,one]
    | cons b bs => by_cases one : a = 1 <;> simp [ValueTest.canonical,one]

mutual
  theorem step_eq (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat)
      (s : σ) (i : Instr) : step e call ords ifs s i = execInstr e call ords ifs s i := by
    cases i with
    | atom off op => simp only [step, execInstr, atom_eq]
    | branch cond yes no =>
      simp only [step, execInstr, add_eq, walk_eq _ _ _ _ _ yes, walk_eq _ _ _ _ _ no]
      congr 1
      funext charged
      congr 1
      funext pair
      obtain ⟨v,s⟩ := pair
      exact choose v _ _
    | loop last size body =>
      simp [step, execInstr, walk_eq _ _ _ _ _ body]
  theorem walk_eq (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat)
      (s : σ) (code : List Instr) : walk e call ords ifs s code = execList e call ords ifs s code := by
    cases code with
    | nil => rfl
    | cons i is => simp only [walk, execList, step_eq _ _ _ _ _ i, walk_eq _ _ _ _ _ is]
end

theorem invoke_eq (e : Effects σ) (defs : List Routine) :
    invokeRoutine e defs = invoke e defs := by
  funext ords ifs id s
  simp [invokeRoutine, invoke, walk_eq]

open ReleaseMachine

def runWithEffects (services : ReleaseMachine.Host → ReleaseControl.Effects State)
    (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) : Option State := do
  let (d, cost) ← Directory.parse program
  guard (!lt remaining cost)
  let start : State := {banks := d.banks.map BankArena.fresh, stream, remaining := sub remaining cost}
  let defs ← d.routines.mapM (routine d)
  match scan d false d.main with
  | .invalid => none
  | .success => some start
  | .code main =>
    let siteAt := Layout.siteAt main
    let e := services {host with mainSize := d.main.length, siteAt}
    let result ← walk e (invokeRoutine e defs) [] 0 start main
    guard result.stream.isEmpty
    return result

theorem runWithEffects_eq (services : ReleaseMachine.Host → ReleaseControl.Effects State) :
    runWithEffects services = ReleaseInterpreter.runWithEffects services Scanner.frame := by
  funext host program stream remaining
  unfold runWithEffects ReleaseInterpreter.runWithEffects
  simp [Directory.parse_eq, scan_eq, routine_eq, walk_eq, invoke_eq, BankArena.fresh_eq]
  apply congrArg _
  funext pair
  obtain ⟨d,cost⟩ := pair
  cases ReleaseControl.scan d false d.main Scanner.frame with
  | invalid | success => rfl
  | code main =>
    have sites : Layout.siteAt main = fun ords pc =>
        (VM.ExecFrame.mk (layoutCode main) d.main.length ords).siteAt pc :=
      funext fun _ => funext fun _ => Layout.siteAt_eq _ _ _ _
    simp only [sites]

end RegScript.NanoBase.Control
