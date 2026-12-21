import RegScript.Nano.Directory.Position
import RegScript.ReleaseInterpreter

namespace RegScript.NanoBase.MountedRelease
open ReleaseControl ReleaseMachine DirectorySpans

/-- The release host's lexical site query is computed from the entire
main layout after definition admission, including untaken branches. -/
def effects (host : Host) (d : Directory) : Effects State :=
  let main := match scan d false d.main with | .code c => c | _ => []
  let code := layoutCode main
  let siteAt := fun ords pc => (VM.ExecFrame.mk code d.main.length ords).siteAt pc
  ReleaseInterpreter.effects {host with mainSize := d.main.length,siteAt}

def afterDirectory (e : Effects State) (d : Directory) (s : State) : Option State := do
  let defs ← d.routines.mapM (routine d)
  match scan d false d.main with
  | .invalid => none
  | .success => some s
  | .code main =>
    let out ← execList e (invoke e defs) [] 0 s main
    guard out.stream.isEmpty
    return out

theorem release (host : Host) (live stream : Bytes) (p : Plan) (cost remaining : Nat)
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (p,cost)) (budget : cost≤remaining) :
    let d := p.materialize (live.map UInt8.toFin)
    afterDirectory (effects host d) d {banks:=p.banks.map ReleaseInterpreter.freshBank,stream,remaining:=remaining-cost} =
      ReleaseInterpreter.run host live stream remaining := by
  let d := p.materialize (live.map UInt8.toFin)
  have source : ReleaseDirectory.parse live=some (d,cost) := by
    rw [DirectoryPosition.parse_eq] at parsed
    have eq := DirectorySpans.parse_eq (live.map UInt8.toFin)
    rw [parsed] at eq;exact eq.symm
  change _ = (ReleaseDirectory.parse live).bind _
  rw [source,Option.bind_some]
  have debit : (guard (cost≤remaining) : Option Unit)=some () := by simp [guard,budget]
  change _=(guard (cost≤remaining) : Option Unit).bind _
  rw [debit,Option.bind_some]
  change (d.routines.mapM (routine d)).bind _=(d.routines.mapM (routine d)).bind _
  apply congrArg ((d.routines.mapM (routine d)).bind)
  funext defs
  cases main : scan d false d.main with
  | invalid | success => rfl
  | code c => dsimp only [d] at main; simp only [effects,main];rfl
end RegScript.NanoBase.MountedRelease
