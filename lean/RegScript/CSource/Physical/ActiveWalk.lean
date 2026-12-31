import RegScript.CSource.Physical.ActiveHeader

namespace RegScript.CSource.Physical.ActiveWalk
open ReleaseControl (Directory Effects Instr scan scanBytes scanBytes_eq execList)
open DeclaredBody (Def)
variable {ctx : Invocation}

/-- The outer option distinguishes a missing transition from INVALID.
Calls and batch records borrow the same slots as their caller. -/
noncomputable def main (scratch : Driver.Scratch) (e : Effects (Machine ctx))
    (d : Directory) (defs : List Def) (s : Machine ctx) : Option (Option (Machine ctx)) :=
  let call := DeclaredWalk.call scratch e d defs header
  let step := ReleaseExecHeader.stepWith (header e call d none [] d.main)
  DeclaredWalk.mainUsing scratch d s step

/-- All successful preflights produce a defined native main walk. The
callee stack, including the depth check when an entry fails, projects
to the same effects as traversing the corresponding scanned ranges. -/
theorem main_eq (scratch : Driver.Scratch) (e : Effects (Machine ctx))
    (ops : BatchCursor.CellServices e.move e.peek e.debit e.write) (d : Directory)
    (defs : List (ReleaseReplay.Definition d Extensions.reader)) (s : Machine ctx)
    (bounded : ∀ x ∈ defs, x.bytes.length ≤ 4000000)
    (size : d.main.length ≤ 4000000) {code : List Instr}
    (scanned : scan d none d.main Extensions.reader = .code code)
    (fits : d.cursorBanks.length ≤ ctx.backing.slots)
    (named : BatchCursor.Named (ReleaseControl.arities d)) :
    main scratch e d (defs.map Def.ofChecked) s =
      some (execList e (ReleaseControl.invoke e (defs.map ReleaseReplay.Definition.summary)) [] 0 s code) := by
  have status := scanBytes_eq d none d.main.length ⟨0,0⟩ 0 d.main [] Extensions.reader
  change _ = (scan d none d.main Extensions.reader).status at status
  rw [scanned] at status
  have callees : DeclaredWalk.CalleeFrames Extensions.reader e d header :=
    fun id nested start ords wire =>
      onFrame (e.callee id) ops nested d (some start) ords wire fits named
  rw [main,DeclaredWalk.call_eq _ _ _ _ bounded header callees,ReleaseReplay.invoke_eq]
  rw [DeclaredWalk.mainUsing_eq scratch e _ d s (onFrame e ops _ d none [] d.main fits named) size status]
  exact congrArg some (ReleaseReplay.range_eq d none e _ _ _ _ _ [] _ scanned [] 0 s).symm

end RegScript.CSource.Physical.ActiveWalk
