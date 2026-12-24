import RegScript.Nano.Directory.Position
import RegScript.ReleaseInterpreter

namespace RegScript.NanoBase.MountedRelease
open ReleaseControl ReleaseMachine DirectorySpans

def effects (host : Host) (d : Directory) : Effects State :=
  (ReleaseInterpreter.effects host).located d

def atBase (host : Host) (d : Directory) (base : Nat) : Effects State :=
  {effects host d with ordinary := fun os pc => ReleaseMachine.ordinary host os (base+pc)}

theorem callee_eq (host : Host) (d : Directory) (p : Plan) (wire : ReleaseDirectory.Wire)
    (value : d=p.materialize wire) (id : Nat) (live : id<p.routines.length) :
    (effects host d).callee id = atBase host d p.routines[id].start := by
  have addr : d.starts.2[id]?.getD 0 = p.routines[id].start := by
    simp [value,Plan.materialize,List.getElem?_eq_getElem live]
  unfold atBase Effects.callee
  simp only [effects, Effects.located, addr]
  <;> rfl

def afterDirectory (e : Effects State) (d : Directory) (s : State) : Option State := do
  let .ready defs ← definitionsUsing frame d | some s
  match scan d none d.main with
  | .invalid => none
  | .success => some s
  | .code main =>
    let out ← execList e (invoke e defs) [] 0 s main
    guard out.stream.isEmpty
    return out

theorem release (host : Host) (live stream : Bytes) (p : Plan) (cost remaining : Nat)
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (p,cost)) (budget : cost≤remaining) :
    let d := p.materialize (live.map UInt8.toFin)
    afterDirectory (effects {host with program := live} d) d {banks := ReleaseInterpreter.initialBanks p.banks, ages := List.replicate d.cursorBanks.length 0, stream, remaining := remaining-cost} =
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
  change (definitionsUsing frame d).bind _=(definitionsUsing frame d).bind _
  apply congrArg ((definitionsUsing frame d).bind)
  funext result
  cases result with
  | success => rfl
  | ready defs => cases scan d none d.main <;> rfl

end RegScript.NanoBase.MountedRelease
