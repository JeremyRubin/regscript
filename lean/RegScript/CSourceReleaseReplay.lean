import RegScript.CSourceReleaseBody
import RegScript.ReleaseReplayCorrect
import RegScript.CSourceDeclaredBankOps

namespace RegScript.ReleaseReplay
open ReleaseControl

/-- The cached routine summary and its immutable wire span come from one
successful scan. The proof field has no runtime representation. -/
structure Definition where
  bytes : Bytes
  summary : Routine
  checked : scanDefinition bytes = some summary

def definition (wire : Bytes) : Option Definition :=
  match h : scanDefinition wire with
  | none => none
  | some r => some ⟨wire,r,h⟩

def invoke (e : Effects σ) (d : Directory) (defs : List Definition) : Invoke σ :=
  fun ords ifs id s => do
    let defn ← defs[id]?
    guard (defn.summary.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧
           defn.summary.peak.branches + ifs ≤ RoutineDepth.conditionalLimit)
    range d true (e.callee id) (fun _ _ _ _ => none) defn.bytes.length 0 ⟨0,0⟩ defn.bytes ords ifs s

private theorem invoke_eq (e : Effects σ) (d : Directory) (defs : List Definition) :
    invoke e d defs = ReleaseControl.invoke e (defs.map Definition.summary) := by
  funext ords ifs id s
  unfold invoke ReleaseControl.invoke
  rw [List.getElem?_map]
  cases found : defs[id]? with
  | none => rfl
  | some defn =>
    simp only [bind, Option.bind_some, Option.map_some]
    have compiled := defn.checked
    rw [← routine_independent d] at compiled
    unfold routine routineUsing at compiled
    cases code : scan d true defn.bytes with
    | invalid | success => rw [code] at compiled; cases compiled
    | code body =>
      rw [code] at compiled
      have bodyEq : body = defn.summary.code :=
        congrArg Routine.code (Option.some.inj compiled)
      by_cases room : defn.summary.peak.loops + ords.length ≤ RoutineDepth.repeatLimit ∧
                      defn.summary.peak.branches + ifs ≤ RoutineDepth.conditionalLimit
      · simp only [guard, room, pure, ← bodyEq]
        exact (range_eq d true (e.callee id) _ _ _ _ _ [] body code ords ifs s).symm
      · simp [guard, room, failure]

private theorem project (wire : Bytes) :
    (definition wire).map Definition.summary = scanDefinition wire := by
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
    (parsed : scan d false d.main = .code code) (s : σ) :
    range d false e call d.main.length 0 ⟨0,0⟩ d.main [] 0 s = execList e call [] 0 s code :=
  (range_eq d false e call _ 0 _ _ [] code parsed [] 0 s).symm

/-- Directory charges and instruction semantics come from the translated
services. All executed ranges, including each callee selected by BATCH, are
replayed from bytes at their own absolute offsets. -/
def body (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) :
    Option ReleaseMachine.State := do
  match ← ReleaseDirectory.preflight definition ReleaseDirectory.routineMarker remaining program with
  | .marker d left => return {banks := d.banks.map ReleaseInterpreter.freshBank,stream,remaining := left}
  | .ready a =>
    let d := a.directory
    let start : ReleaseMachine.State :=
      {banks := d.banks.map ReleaseInterpreter.freshBank, stream, remaining := a.remaining}
    match scan d false d.main with
    | .invalid => none
    | .success => some start
    | .code _ =>
      let e := (sourceEffects {host with program}).located d
      let final ← range d false e (invoke e d a.summaries) d.main.length 0 ⟨0,0⟩ d.main [] 0 start
      guard final.stream.isEmpty
      return final

theorem body_eq (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) :
    body host program stream remaining = ReleaseInterpreter.run host program stream remaining := by
  rw [← ReleaseInterpreter.translated_eq]
  unfold body ReleaseInterpreter.translated
  simp only [ReleaseDirectory.preflight_eq]
  cases dir : ReleaseDirectory.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d, charge⟩ := pair
    by_cases room : charge ≤ remaining
    · simp only [guard, room, if_true, bind, pure, Option.bind_some]
      rw [← ReleaseDirectory.scanRows_map Definition.summary definition ReleaseDirectory.routineMarker
        scanDefinition ReleaseDirectory.routineMarker d (remaining-charge) d.routines
        (fun b _ => project b) (fun _ _ => rfl)]
      cases defs : ReleaseDirectory.scanRows definition ReleaseDirectory.routineMarker d (remaining-charge) d.routines with
      | none => rfl
      | some admission =>
        cases admission with
        | marker => rfl
        | ready ds =>
          simp only [Option.bind_some, Option.map_some,ReleaseDirectory.Admission.map]
          cases main : scan ds.directory false ds.directory.main with
          | invalid | success => rfl
          | code code =>
            simp only [sourceEffects_eq, invoke_eq, root_range ds.directory _ _ code main]
    · simp [guard, room, failure, bind]

end RegScript.ReleaseReplay
