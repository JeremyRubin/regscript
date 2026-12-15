import RegScript.NanoBankInitialization
import RegScript.ReleaseInterpreter
import RegScript.NanoBytes
import RegScript.NanoLayout
import RegScript.NanoBatch
import RegScript.NanoArithmetic
import RegScript.NanoDirectory
import RegScript.NanoCompiledScan

namespace RegScript.NanoBase.Control

open ReleaseControl Arithmetic

def range (d : ReleaseControl.Directory) (definition : Bool) :
    Nat → Nat → Depth → Bytes → List Instr → Parsed
  | _, _, _, [], rev => .code rev.reverse
  | 0, _, _, _::_, _ => .invalid
  | fuel+1, offset, depth, header::tail, rev =>
    match CompiledScan.read d definition depth.loops header tail with
    | none => .invalid
    | some (.ordinary .success) => if definition then .invalid else .success
    | some (.special a rest) =>
      range d definition fuel (sub (add (add offset 1) tail.length) rest.length) depth rest (.atom offset a::rev)
    | some (.ordinary (.op args rest)) =>
      range d definition fuel (add (add offset 1) args.length) depth rest
        (.atom offset (.ordinary header args)::rev)
    | some (.ordinary (.loop last body rest)) =>
      if !lt depth.loops RoutineDepth.repeatLimit then .invalid else
      match range d definition fuel (add offset 3) {depth with loops := add depth.loops 1} body [] with
      | .code code => range d definition fuel (add (add offset 3) body.length) depth rest
          (.loop last body.length code::rev)
      | other => other
    | some (.ordinary (.branch cond n yes no rest)) =>
      if !lt depth.branches RoutineDepth.conditionalLimit then .invalid else
      let inner := {depth with branches := add depth.branches 1}
      match range d definition fuel (add offset n) inner yes [] with
      | .code yesCode =>
        match range d definition fuel (add (add offset n) yes.length) inner no [] with
        | .code noCode => range d definition fuel (add (add (add offset n) yes.length) no.length)
            depth rest (.branch cond yesCode noCode::rev)
        | other => other
      | other => other

def scan (d : ReleaseControl.Directory) (definition : Bool) (wire : Bytes) : Parsed :=
  range d definition wire.length 0 ⟨0,0⟩ wire []

theorem range_eq (d : ReleaseControl.Directory) (definition : Bool) (fuel offset : Nat) (depth : Depth)
    (wire : Bytes) (rev : List Instr) :
    range d definition fuel offset depth wire rev =
      ReleaseControl.scanRange d definition fuel offset depth wire rev Scanner.frame := by
  induction fuel generalizing offset depth wire rev with
  | zero => cases wire <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons h tail =>
      cases head : Scanner.frame d definition depth.loops h tail with
      | none => simp [range, ReleaseControl.scanRange, CompiledScan.read_eq, head]
      | some f =>
        cases f with
        | special a rest => simp [range, ReleaseControl.scanRange, CompiledScan.read_eq, head, ih]
        | ordinary f =>
          cases f <;> simp [range, ReleaseControl.scanRange, CompiledScan.read_eq, head, ih] <;> repeat' (first | rfl | split)

theorem scan_eq (d : ReleaseControl.Directory) (definition : Bool) (wire : Bytes) :
    scan d definition wire = ReleaseControl.scan d definition wire Scanner.frame := by
  apply range_eq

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
      if bytesEq value [] then walk e call ords (add ifs 1) s no
      else if bytesEq value [1] then walk e call ords (add ifs 1) s yes
      else none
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
    (if bytesEq v [] then no else if bytesEq v [1] then yes else none) =
    (match v with | [] => no | [1] => yes | _ => none) := by
  cases v with
  | nil => simp [bytesEq_eq]
  | cons a as =>
    cases as with
    | nil => by_cases one : a = 1 <;> simp [bytesEq_eq, one]
    | cons b bs => by_cases one : a = 1 <;> simp [bytesEq_eq, one]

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
