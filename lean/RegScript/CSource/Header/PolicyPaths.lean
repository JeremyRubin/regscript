import RegScript.CSource.Header.PolicyEval
import RegScript.CSource.Header.PolicySwitch

namespace RegScript.CSource.PolicyScan
open PolicyRead (Outcome)
open RestrictedC.Verifier (Stmt)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Keep the surrounding translation unit out of symbolic execution.
The kernel checks all extracted statements against the selected table. -/
private def paths : List (List Stmt) := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (Lean.toExpr table.paths)

private theorem paths_eq : table.paths = paths := rfl

def arm (svc : Services) (format : Nat) (r : Reader) :=
  table.paths[slot format]?.bind fun body => run svc body { reader := r }

theorem literal (svc : Services) (r : Reader) :
    arm svc 4 r =
      match svc.compact r with
      | none => some none
      | some (n,next) => (svc.literal n next).map (·.map Outcome.complete) := by
  rw [arm,paths_eq]
  cases read : svc.compact r with
  | none => simp [paths,slot,run,finish,status,test,call,number,reply,read]
  | some pair =>
    obtain ⟨n,next⟩ := pair
    cases used : svc.literal n next with
    | none => simp [paths,slot,run,finish,status,test,call,number,reply,read,used]
    | some out =>
      cases out <;> simp [paths,slot,run,finish,status,test,call,number,reply,read,used]

theorem marker (svc : Services) (r : Reader) : arm svc 8 r = some (some (.marker r)) := by
  rw [arm,paths_eq]
  rfl

theorem fixed (svc : Services) (n : Nat) (small : n < 4) (r : Reader) :
    arm svc n r = some ((svc.take n r).map Outcome.complete) := by
  rw [arm,paths_eq]
  have four : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  cases used : svc.take n r <;> rcases four with rfl | rfl | rfl | rfl <;>
    simp [paths,slot,run,finish,status,test,call,number,reply,used]

theorem site (svc : Services) (r : Reader) :
    arm svc 7 r = some (do
      let (sel,next) ← svc.byte r
      if sel.toNat != save then return .complete next
      (svc.take 1 next).map Outcome.complete) := by
  rw [arm,paths_eq]
  cases read : svc.byte r with
  | none => simp [paths,slot,run,finish,status,test,call,number,reply,read]
  | some pair =>
    obtain ⟨sel,next⟩ := pair
    by_cases saved : sel.toNat = save
    · cases used : svc.take 1 next <;>
        simp [paths,slot,run,finish,status,test,call,number,reply,read,saved,used]
    · simp [paths,slot,run,finish,status,test,call,number,reply,read,saved]

theorem curve (svc : Services) (r : Reader) :
    arm svc 6 r = some (do
      let (width,next) ← svc.byte r
      if width != 0 then (svc.take (6 * width.toNat) next).map Outcome.complete
      else (svc.compact next).map fun (id,last) =>
        if id ≤ 1 then Outcome.complete last else Outcome.marker last) := by
  rw [arm,paths_eq]
  cases read : svc.byte r with
  | none => simp [paths,slot,run,finish,status,test,call,number,reply,read]
  | some pair =>
    obtain ⟨width,next⟩ := pair
    by_cases zero : width = 0
    · subst width
      cases got : svc.compact next with
      | none => simp [paths,slot,run,finish,status,test,call,number,reply,read,got]
      | some result =>
        obtain ⟨id,last⟩ := result
        by_cases known : id ≤ 1 <;>
          simp [paths,slot,run,finish,status,test,call,number,reply,read,got,known]
    · have nz : width.toNat ≠ 0 := fun h => zero (UInt8.toNat_inj.mp h)
      have bound : 6 * width.toNat < 2^32 := by have := width.toNat_lt; omega
      cases used : svc.take (6 * width.toNat) next <;>
        simp [paths,slot,run,finish,status,test,call,number,reply,read,zero,nz,
          Nat.mod_eq_of_lt bound,used]

end RegScript.CSource.PolicyScan
