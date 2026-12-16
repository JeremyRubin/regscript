import RegScript.NanoBase
import RegScript.BoundedFold
import Std.Data.HashMap.Lemmas

namespace RegScript.NanoBase.SparseFrame

/-- The input can span very large public regions. Store just the gates
that have written a bit, retaining the original frame for other reads. -/
private abbrev Writes := Std.HashMap Nat Bool

private def read (input : Frame n) (written : Writes) (pin : Fin n) :=
  match written[pin.val]? with
  | some bit => bit
  | none => input pin

private theorem write_read (input : Frame n) (written : Writes) (pin : Fin n) (bit : Bool) :
    read input (written.insert pin.val bit) = fun i => if i=pin then bit else read input written i := by
  funext i
  by_cases h : i=pin
  · subst i
    simp [read]
  · have diff : pin.val ≠ i.val := fun eq => h (Fin.ext eq.symm)
    simp [read, Std.HashMap.getElem?_insert, diff, h]

private def execute (input : Frame n) (code : Body n) (written : Writes) : Option Writes :=
  match code with
  | .skip => some written
  | .reject => none
  | .literal dst bit => some (written.insert dst.val bit)
  | .nand dst a b => some (written.insert dst.val (!(read input written a && read input written b)))
  | .seq a b => (execute input a written).bind (execute input b)
  | .branch i yes no => if read input written i then execute input yes written else execute input no written
  | .repeatN count body => count.foldM (fun _ _ w => execute input body w) written

private theorem execute_eq (input : Frame n) (code : Body n) (w : Writes) :
    (execute input code w).map (read input) = run code (read input w) := by
  induction code generalizing w with
  | skip | reject => rfl
  | literal dst value => exact congrArg some (write_read ..)
  | nand dst a b => exact congrArg some (write_read ..)
  | seq a b ha hb =>
    rw [execute, run, ←ha]
    cases execute input a w with
    | none => rfl
    | some next => exact hb next
  | branch i yes no hy hn => cases h : read input w i <;> simp [execute,run,h,hy,hn]
  | repeatN count body ih => exact foldM_map (read input) _ _ ih count w

def evaluate (code : Body n) (input : Frame n) : Option (Frame n) :=
  (execute input code {}).map (read input)

@[csimp] theorem run_sparse : @run = @evaluate := by
  funext n code input
  have empty : read input {} = input := by funext i; simp [read]
  rw [evaluate,execute_eq,empty]

end RegScript.NanoBase.SparseFrame
