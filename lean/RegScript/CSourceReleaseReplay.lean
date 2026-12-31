import RegScript.CSourceReleaseBody
import RegScript.ReleaseReplayCorrect
import RegScript.CSourceDeclaredBankOps

namespace RegScript.ReleaseReplay
open ReleaseControl

/-- The cached routine summary and its immutable wire span come from one
successful scan. The proof field has no runtime representation. -/
structure Definition (d : Directory) (reader : FrameReader := frame) where
  start : Nat
  bytes : Bytes
  summary : Routine
  checked : routineUsing reader d (start, bytes) = some summary

def definition (d : Directory) (body : Nat × Bytes) (reader : FrameReader := frame) :
    Option (Definition d reader) :=
  match h : routineUsing reader d body with
  | none => none
  | some r => some ⟨body.1,body.2,r,h⟩

theorem Definition.scan_eq {d : Directory} {reader : FrameReader} (defn : Definition d reader) :
    scan d (some defn.start) defn.bytes reader = .code defn.summary.code ∧
      defn.summary.peak = RoutineDepth.bounds (traceList ⟨0,0⟩ defn.summary.code) := by
  have eq := defn.checked
  unfold routineUsing at eq
  cases parsed : scan d (some defn.start) defn.bytes reader with
  | invalid | success => rw [parsed] at eq; cases eq
  | code xs =>
    rw [parsed] at eq
    have same := Option.some.inj eq
    simp [←same]

/-- The incoming call depth bounds nested entries. Consecutive calls
in one body share the same bound and the same stored directory. -/
def invokeFuel {reader : FrameReader} (e : Effects σ) (d : Directory) (defs : List (Definition d reader)) : Nat → Invoke σ
  | 0, _, _, _, _ => none
  | fuel+1, ords, ifs, id, s => do
    let defn ← defs[id]?
    guard (defn.summary.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧
           defn.summary.peak.branches + ifs ≤ RoutineDepth.conditionalLimit)
    range d (some defn.start) (e.callee id) (invokeFuel e d defs fuel)
      defn.bytes.length 0 ⟨0,0⟩ defn.bytes ords ifs s reader

def invoke {reader : FrameReader} (e : Effects σ) (d : Directory) (defs : List (Definition d reader)) : Invoke σ :=
  invokeFuel e d defs defs.length

private theorem invokeFuel_eq {reader : FrameReader} (e : Effects σ) (d : Directory) (defs : List (Definition d reader)) (fuel : Nat) :
    invokeFuel e d defs fuel = ReleaseControl.invokeFuel e (defs.map Definition.summary) fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext ords ifs id s
    rw [invokeFuel,ReleaseControl.invokeFuel,List.getElem?_map,ih]
    cases found : defs[id]? with
    | none => rfl
    | some defn =>
      simp only [bind,Option.bind_some,Option.map_some]
      by_cases room : defn.summary.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧
                      defn.summary.peak.branches + ifs ≤ RoutineDepth.conditionalLimit
      · simp only [guard, room, pure]
        exact (range_eq d (some defn.start) (e.callee id) _ _ _ _ _ [] _
          defn.scan_eq.1 ords ifs s).symm
      · simp [guard, room, failure]

theorem invoke_eq {reader : FrameReader} (e : Effects σ) (d : Directory) (defs : List (Definition d reader)) :
    invoke e d defs = ReleaseControl.invoke e (defs.map Definition.summary) := by
  rw [invoke,ReleaseControl.invoke,List.length_map,invokeFuel_eq]

theorem project (d : Directory) (body : Nat × Bytes) (reader : FrameReader := frame) :
    (definition d body reader).map Definition.summary = routineUsing reader d body := by
  unfold definition
  split <;> symm <;> assumption

def sourceEffects (lexical : ReleaseMachine.Host) : Effects ReleaseMachine.State :=
  {ReleaseInterpreter.effects lexical with
    ordinary := ReleaseMachine.sourceOrdinary lexical
    source := fun ords sel => CSource.MemoryServices.source ords.head? sel
    write := fun dst value s => (CSource.MemoryServices.write dst value s).map Prod.snd
    bank := fun ords dst kind id age s => (CSource.DeclaredBankOps.bankOp ords.head? dst kind id age s).map Prod.snd}

private theorem sourceEffects_eq (lexical : ReleaseMachine.Host) :
    sourceEffects lexical = {ReleaseInterpreter.effects lexical with ordinary := ReleaseMachine.sourceOrdinary lexical} := by
  simp only [sourceEffects, CSource.MemoryServices.source_eq, CSource.MemoryServices.write_eq, CSource.DeclaredBankOps.bankOp_eq]
  rfl

private theorem root_range (d : Directory) (e : Effects σ) (call : Invoke σ) (code : List Instr)
    (parsed : scan d none d.main = .code code) (s : σ) :
    range d none e call d.main.length 0 ⟨0,0⟩ d.main [] 0 s = execList e call [] 0 s code :=
  (range_eq d none e call _ 0 _ _ [] code parsed [] 0 s).symm

/-- Directory charges and instruction semantics come from the translated
services. All executed ranges, including each callee selected by BATCH, are
replayed from bytes at their own absolute offsets. -/
def body (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) :
    Option ReleaseMachine.State := do
  ReleaseDirectory.withDirectory remaining program fun d left => do
    match ← ReleaseDirectory.scanRows (definition d) (ReleaseDirectory.routineMarker d)
        d left (d.starts.2.zip d.routines) with
    | .marker dir rest => return ReleaseInterpreter.initial dir stream rest
    | .ready a =>
      let start := ReleaseInterpreter.initial d stream a.remaining
      match scan d none d.main with
      | .invalid => none
      | .success => some start
      | .code _ =>
        let e := (sourceEffects {host with program}).located d
        let final ← range d none e (invoke e d a.summaries) d.main.length 0 ⟨0,0⟩ d.main [] 0 start
        guard final.stream.isEmpty
        return final

theorem body_eq (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) :
    body host program stream remaining = ReleaseInterpreter.run host program stream remaining := by
  rw [← ReleaseInterpreter.translated_eq]
  unfold body ReleaseInterpreter.translated
  rw [ReleaseDirectory.withDirectory_eq,ReleaseDirectory.programPreflight_eq]
  cases dir : ReleaseDirectory.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d, charge⟩ := pair
    by_cases room : charge ≤ remaining
    · simp only [guard, room, if_true, bind, pure, Option.bind_some]
      have rows := ReleaseDirectory.scanRows_map Definition.summary (definition d)
        (ReleaseDirectory.routineMarker d) (routine d) (ReleaseDirectory.routineMarker d)
        d (remaining-charge) (d.starts.2.zip d.routines) (fun b _ => project d b) (fun _ _ => rfl)
      rw [ReleaseDirectory.scanRows_eq] at rows
      unfold definitionsUsing
      simp only [Option.map_eq_bind, Function.comp_def] at rows
      rw [← rows]
      cases defs : ReleaseDirectory.scanRows (definition d) (ReleaseDirectory.routineMarker d)
          d (remaining-charge) (d.starts.2.zip d.routines) with
      | none => rfl
      | some admission =>
        cases admission with
        | marker => rfl
        | ready ds =>
          have dir := (ReleaseDirectory.scanRows_ready defs).1
          simp only [Option.bind_some,ReleaseDirectory.Admission.map,dir]
          cases main : scan d none d.main with
          | invalid | success => rfl
          | code code =>
            simp only [sourceEffects_eq, invoke_eq, root_range d _ _ code main]
    · simp [guard, room, failure, bind]

end RegScript.ReleaseReplay
