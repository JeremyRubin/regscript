import RegScript.CSourceReleaseDirectory
import RegScript.ReleaseRoutineScan
import RegScript.ReleaseDefinitions

namespace RegScript.ReleaseDirectory

/-- The layout charge and spans are fixed before inspecting the first
routine. A marker leaves no callable table and skips every later body. -/
inductive Admission (α : Type) where
  | marker (directory : Directory) (remaining : Nat)
  | ready (a : Scanned α)

def Admission.complete : Admission α → Option (Scanned α)
  | .marker _ _ => none
  | .ready a => some a

def scanRows (scan : σ → Option α) (marker : σ → Bool)
    (d : Directory) (n : Nat) : List σ → Option (Admission α)
  | [] => some (.ready ⟨d,[],n⟩)
  | b::bs => match scan b with
    | none => if marker b then some (.marker d n) else none
    | some row =>
      (scanRows scan marker d n bs).map fun
        | .marker dir left => .marker dir left
        | .ready a => .ready {a with summaries := row::a.summaries}

/-- Run a directory-dependent pass after native layout admission. -/
def withDirectory (ticks : Nat) (program : Bytes) (next : Directory → Nat → Option α) :=
  (nativeAdmit (fun _ => some ()) ticks program).bind fun a => next a.directory a.remaining

theorem withDirectory_eq (ticks : Nat) (program : Bytes)
    (next : Directory → Nat → Option α) :
    withDirectory ticks program next = (do
      let (d,cost) ← parse program
      guard (cost ≤ ticks)
      next d (ticks-cost)) := by
  have unit (xs : List Bytes) : ∃ ys, xs.mapM (fun _ => some ()) = some ys := by
    induction xs with
    | nil => exact ⟨[],rfl⟩
    | cons x xs ih =>
      obtain ⟨ys,h⟩ := ih
      exact ⟨()::ys,by rw [List.mapM_cons,h];rfl⟩
  rw [withDirectory,native_admit_eq,admit]
  cases parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    obtain ⟨ys,h⟩ := unit d.routines
    simp only [bind,Option.bind_some,h]
    cases (guard (cost ≤ ticks) : Option Unit) <;> rfl

/-- The input for each routine includes its stored address, including
when the current ID names another signature for the preceding body. -/
abbrev Rows (α : Type) := Directory → Nat × Bytes → α

def preflight (scan : Rows (Option α)) (marker : Rows Bool) (ticks : Nat) (program : Bytes) :=
  withDirectory ticks program fun d n =>
    scanRows (scan d) (marker d) d n (d.starts.2.zip d.routines)

theorem preflight_eq (scan : Rows (Option α)) (marker : Rows Bool) (ticks : Nat) (program : Bytes) :
    preflight scan marker ticks program = (do
      let (d,cost) ← parse program
      guard (cost ≤ ticks)
      scanRows (scan d) (marker d) d (ticks-cost) (d.starts.2.zip d.routines)) :=
  withDirectory_eq ticks program _

def checkedRows (scan : Rows (Option α)) (ticks : Nat) (program : Bytes) : Option (Scanned α) := do
  let (d,cost) ← parse program
  guard (cost ≤ ticks)
  let defs ← (d.starts.2.zip d.routines).mapM (scan d)
  return ⟨d,defs,ticks-cost⟩

theorem complete_eq (scan : Rows (Option α)) (marker : Rows Bool) (ticks : Nat) (program : Bytes) :
    (preflight scan marker ticks program).bind Admission.complete = checkedRows scan ticks program := by
  rw [preflight_eq,checkedRows]
  cases parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    simp only [bind,Option.bind_some]
    cases (guard (cost ≤ ticks) : Option Unit) with
    | none => rfl
    | some _ =>
      simp only [Option.bind_some]
      generalize d.starts.2.zip d.routines = xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [scanRows,List.mapM_cons]
        cases scan d x with
        | none => cases marker d x <;> rfl
        | some row =>
          cases h : scanRows (scan d) (marker d) d (ticks-cost) xs with
          | none => rw [h] at ih;cases v : xs.mapM (scan d) <;> rw [v] at ih <;> first | rfl | contradiction
          | some result =>
            rw [h] at ih
            cases result <;> cases v : xs.mapM (scan d) <;> rw [v] at ih <;>
              simp [Admission.complete] at ih <;> first | rfl | subst_vars;rfl

def Admission.map (f : α → β) : Admission α → Admission β
  | .marker d n => .marker d n
  | .ready a => .ready ⟨a.directory,a.summaries.map f,a.remaining⟩

theorem scanRows_ready {scan : σ → Option α} {marker : σ → Bool} {d : Directory}
    {n : Nat} {xs : List σ} {a : Scanned α} (h : scanRows scan marker d n xs = some (.ready a)) :
    a.directory = d ∧ a.remaining = n := by
  induction xs generalizing a with
  | nil => cases h;exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [scanRows] at h
    split at h
    · split at h <;> cases h
    · obtain ⟨b,found,eq⟩ := Option.map_eq_some_iff.mp h
      cases b with
      | marker => contradiction
      | ready b => cases eq;exact ih (a := b) found

theorem scanRows_map (f : α → β) (scan : σ → Option α) (marker : σ → Bool)
    (target : σ → Option β) (stop : σ → Bool) (d : Directory) (n : Nat) (xs : List σ)
    (eq : ∀ x ∈ xs, (scan x).map f = target x) (same : ∀ x ∈ xs, marker x = stop x) :
    (scanRows scan marker d n xs).map (Admission.map f) = scanRows target stop d n xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scanRows,scanRows,← eq x (by simp),same x (by simp),
      ← ih (fun b h => eq b (by simp [h])) (fun b h => same b (by simp [h]))]
    cases scan x with
    | none => cases stop x <;> rfl
    | some row =>
      cases scanRows scan marker d n xs with
      | none => rfl
      | some a => cases a <;> rfl

def routineMarker (d : Directory) (body : Nat × Bytes)
    (reader : ReleaseControl.FrameReader := ReleaseControl.frame) :=
  match ReleaseControl.scan d (some body.1) body.2 reader with
  | .success => true
  | _ => false

def Admission.ofDefinitions (d : Directory) (n : Nat) : ReleaseControl.Definitions → Admission ReleaseControl.Routine
  | .success => .marker d n
  | .ready defs => .ready ⟨d,defs,n⟩

theorem scanRows_eq (d : Directory) (n : Nat) (xs : List (Nat × Bytes))
    (reader : ReleaseControl.FrameReader := ReleaseControl.frame) :
    scanRows (ReleaseControl.routineUsing reader d) (fun b => routineMarker d b reader) d n xs =
      (ReleaseControl.scanDefinitions ReleaseControl.summarize
        (fun b => ReleaseControl.scan d (some b.1) b.2 reader) xs).map (Admission.ofDefinitions d n) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scanRows,ReleaseControl.scanDefinitions,ih]
    unfold ReleaseControl.routineUsing routineMarker
    cases ReleaseControl.scan d (some x.1) x.2 reader with
    | invalid | success => rfl
    | code code =>
      cases ReleaseControl.scanDefinitions ReleaseControl.summarize
        (fun b => ReleaseControl.scan d (some b.1) b.2 reader) xs with
      | none => rfl
      | some result => cases result <;> rfl

/-- Nested calls use the resolved start of the stored body, including
when a second signature refers to a previous definition. -/
def programPreflight (ticks : Nat) (program : Bytes) : Option (Admission ReleaseControl.Routine) := do
  let a ← nativeAdmit (fun _ => some ()) ticks program
  let d := a.directory
  scanRows (ReleaseControl.routine d) (routineMarker d) d a.remaining (d.starts.2.zip d.routines)

theorem programPreflight_eq (ticks : Nat) (program : Bytes) :
    programPreflight ticks program = (do
      let (d,cost) ← parse program
      guard (cost ≤ ticks)
      let defs ← ReleaseControl.definitionsUsing ReleaseControl.frame d
      return Admission.ofDefinitions d (ticks-cost) defs) := by
  refine (withDirectory_eq ticks program (fun d n =>
    scanRows (ReleaseControl.routine d) (routineMarker d) d n (d.starts.2.zip d.routines))).trans ?_
  have mapped (x : Option ReleaseControl.Definitions) (d : Directory) (n : Nat) :
      x.map (Admission.ofDefinitions d n) = (do
        let defs ← x
        return Admission.ofDefinitions d n defs) := by cases x <;> rfl
  simp only [ReleaseControl.routine,scanRows_eq,ReleaseControl.definitionsUsing,mapped]

end RegScript.ReleaseDirectory
