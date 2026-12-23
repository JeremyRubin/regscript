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

def scanRows (scan : Bytes → Option α) (marker : Bytes → Bool)
    (d : Directory) (n : Nat) : List Bytes → Option (Admission α)
  | [] => some (.ready ⟨d,[],n⟩)
  | b::bs => match scan b with
    | none => if marker b then some (.marker d n) else none
    | some row =>
      (scanRows scan marker d n bs).map fun
        | .marker dir left => .marker dir left
        | .ready a => .ready {a with summaries := row::a.summaries}

def preflight (scan : Bytes → Option α) (marker : Bytes → Bool) (ticks : Nat) (program : Bytes) :
    Option (Admission α) := do
  let layout ← nativeAdmit (fun _ => some ()) ticks program
  scanRows scan marker layout.directory layout.remaining layout.directory.routines

theorem preflight_eq (scan : Bytes → Option α) (marker : Bytes → Bool) (ticks : Nat) (program : Bytes) :
    preflight scan marker ticks program = (do
      let (d,cost) ← parse program
      guard (cost ≤ ticks)
      scanRows scan marker d (ticks-cost) d.routines) := by
  have unit (xs : List Bytes) : ∃ ys, xs.mapM (fun _ => some ()) = some ys := by
    induction xs with
    | nil => exact ⟨[],rfl⟩
    | cons x xs ih =>
      obtain ⟨ys,h⟩ := ih
      exact ⟨()::ys,by rw [List.mapM_cons,h];rfl⟩
  rw [preflight,native_admit_eq,admit]
  cases parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    obtain ⟨ys,h⟩ := unit d.routines
    simp only [bind,Option.bind_some,h]
    cases (guard (cost ≤ ticks) : Option Unit) <;> rfl

theorem complete_eq (scan : Bytes → Option α) (marker : Bytes → Bool) (ticks : Nat) (program : Bytes) :
    (preflight scan marker ticks program).bind Admission.complete = nativeAdmit scan ticks program := by
  rw [preflight_eq,native_admit_eq,admit]
  cases parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    simp only [bind,Option.bind_some]
    cases (guard (cost ≤ ticks) : Option Unit) with
    | none => rfl
    | some _ =>
      simp only [Option.bind_some]
      generalize d.routines = xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [scanRows,List.mapM_cons]
        cases scan x with
        | none => cases marker x <;> rfl
        | some row =>
          cases h : scanRows scan marker d (ticks-cost) xs with
          | none => rw [h] at ih;cases v : xs.mapM scan <;> rw [v] at ih <;> first | rfl | contradiction
          | some result =>
            rw [h] at ih
            cases result <;> cases v : xs.mapM scan <;> rw [v] at ih <;>
              simp [Admission.complete] at ih <;> first | rfl | subst_vars;rfl

def Admission.map (f : α → β) : Admission α → Admission β
  | .marker d n => .marker d n
  | .ready a => .ready ⟨a.directory,a.summaries.map f,a.remaining⟩

theorem scanRows_ready {scan : Bytes → Option α} {marker : Bytes → Bool} {d : Directory}
    {n : Nat} {xs : List Bytes} {a : Scanned α} (h : scanRows scan marker d n xs = some (.ready a)) :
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

theorem scanRows_map (f : α → β) (scan : Bytes → Option α) (marker : Bytes → Bool)
    (target : Bytes → Option β) (stop : Bytes → Bool) (d : Directory) (n : Nat) (xs : List Bytes)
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

open ReleaseControl (emptyDirectory scanDefinition)

def routineMarker (wire : Bytes) :=
  match ReleaseControl.scan emptyDirectory true wire with
  | .success => true
  | _ => false

def Admission.ofDefinitions (d : Directory) (n : Nat) : ReleaseControl.Definitions → Admission ReleaseControl.Routine
  | .success => .marker d n
  | .ready defs => .ready ⟨d,defs,n⟩

theorem scanRows_eq (d : Directory) (n : Nat) (xs : List Bytes) :
    scanRows scanDefinition routineMarker d n xs =
      (ReleaseControl.scanDefinitions ReleaseControl.summarize (fun b => ReleaseControl.scan d true b) xs).map
        (Admission.ofDefinitions d n) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scanRows,ReleaseControl.scanDefinitions,ih]
    have same : ReleaseControl.scan d true x = ReleaseControl.scan emptyDirectory true x := by
      unfold ReleaseControl.scan
      exact ReleaseControl.scanRange_definition ..
    rw [same]
    unfold scanDefinition ReleaseControl.routine ReleaseControl.routineUsing routineMarker
    cases ReleaseControl.scan emptyDirectory true x with
    | invalid | success => rfl
    | code code =>
      cases ReleaseControl.scanDefinitions ReleaseControl.summarize (fun b => ReleaseControl.scan d true b) xs with
      | none => rfl
      | some result => cases result <;> rfl

end RegScript.ReleaseDirectory
