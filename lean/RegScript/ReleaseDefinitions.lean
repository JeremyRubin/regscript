import RegScript.ReleaseControl

namespace RegScript.ReleaseControl

/-- A marker ends preflight without constructing descriptors for the
unread suffix. Only a fully scanned directory can be used by CALL. -/
inductive Definitions where
  | success
  | ready (defs : List Routine)

def Definitions.prepend (r : Routine) : Definitions → Definitions
  | .success => .success
  | .ready rs => .ready (r::rs)

def summarize (code : List Instr) : Routine :=
  ⟨code, RoutineDepth.bounds (traceList ⟨0,0⟩ code)⟩

def scanDefinitions (compile : List Instr → Routine) (read : Nat × Bytes → Parsed) : List (Nat × Bytes) → Option Definitions
  | [] => some (.ready [])
  | body::rest =>
    match read body with
    | .invalid => none
    | .success => some .success
    | .code code =>
      (scanDefinitions compile read rest).map
        (Definitions.prepend (compile code))

def definitionsUsing (reader : FrameReader) (d : Directory) :=
  scanDefinitions summarize (fun body => scan d (some body.1) body.2 reader) (d.starts.2.zip d.routines)

def Definitions.code : Definitions → Option (List Routine)
  | .success => none
  | .ready rs => some rs

theorem definitions_code (reader : FrameReader) (d : Directory) (xs : List (Nat × Bytes)) :
    (scanDefinitions summarize (fun body => scan d (some body.1) body.2 reader) xs).bind Definitions.code =
      xs.mapM (routineUsing reader d) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scanDefinitions,List.mapM_cons,← ih]
    cases h : scan d (some x.1) x.2 reader with
    | invalid | success => simp [routineUsing,h,Definitions.code]
    | code code =>
      simp only [routineUsing,h]
      cases scanDefinitions summarize (fun body => scan d (some body.1) body.2 reader) xs with
      | none => rfl
      | some result => cases result <;> rfl

theorem ready_iff (reader : FrameReader) (d : Directory) (xs : List (Nat × Bytes)) (defs : List Routine) :
    scanDefinitions summarize (fun body => scan d (some body.1) body.2 reader) xs = some (.ready defs) ↔
      xs.mapM (routineUsing reader d) = some defs := by
  rw [← definitions_code]
  cases scanDefinitions summarize (fun body => scan d (some body.1) body.2 reader) xs with
  | none => simp
  | some result => cases result <;> simp [Definitions.code]

/-- Execute admitted directory bytes, preserving early SUCCESS without
requiring clean witness exhaustion. Ordinary completion checks the stream. -/
def run (e : Effects σ) (finish : σ → Bool) (program : Bytes) (s : σ) : Option σ := do
  let (d, cost) ← ReleaseDirectory.parse program
  let s ← e.debit cost s
  let .ready defs ← definitionsUsing frame d | some s
  match scan d none d.main with
  | .invalid => none
  | .success => some s
  | .code main =>
    let e := e.located d
    let final ← execList e (invoke e defs) [] 0 s main
    guard (finish final)
    return final

end RegScript.ReleaseControl
