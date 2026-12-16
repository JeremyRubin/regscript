import RegScript.NanoBase
import RegScript.BoundedFold
import Std.Data.HashMap.Lemmas

namespace RegScript.NanoBase.SparseFrame

/-- The input can span very large public regions. Store just the gates
that have written a bit, retaining the original frame for other reads. -/
private structure Writes where
  bits : Std.HashMap Nat Bool
  low : Nat
  high : Nat
  bounds : ∀ k ∈ bits, low ≤ k ∧ k ≤ high

private def empty (width : Nat) : Writes := ⟨∅, width, 0, by simp⟩

private def Writes.insert (w : Writes) (k : Nat) (v : Bool) : Writes where
  bits := w.bits.insert k v
  low := min w.low k
  high := max w.high k
  bounds j mem := by
    rw [Std.HashMap.mem_insert] at mem
    rcases mem with eq | prev
    · have : k = j := by simpa using eq
      omega
    · have := w.bounds j prev
      omega

private def read (input : Frame n) (written : Writes) (pin : Fin n) :=
  match written.bits[pin.val]? with
  | some bit => bit
  | none => input pin

private theorem write_read (input : Frame n) (written : Writes) (pin : Fin n) (bit : Bool) :
    read input (written.insert pin.val bit) = fun i => if i=pin then bit else read input written i := by
  funext i
  by_cases h : i=pin
  · subst i
    simp [read, Writes.insert]
  · have diff : pin.val ≠ i.val := fun eq => h (Fin.ext eq.symm)
    simp [read, Writes.insert, Std.HashMap.getElem?_insert, diff, h]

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

/-- Most reads of a completed gate frame belong to other workspaces. -/
private def overlay (input : Frame n) (w : Writes) : Frame n := fun pin =>
  if w.low ≤ pin.val ∧ pin.val ≤ w.high then read input w pin else input pin

private theorem overlay_eq (input : Frame n) (w : Writes) : overlay input w = read input w := by
  funext i
  unfold overlay
  split
  · rfl
  · rename_i miss
    have absent : i.val ∉ w.bits := fun mem => miss (w.bounds _ mem)
    simp [read, Std.HashMap.getElem?_eq_none absent]

def evaluate (code : Body n) (input : Frame n) : Option (Frame n) :=
  (execute input code (empty n)).map (overlay input)

@[csimp] theorem run_sparse : @run = @evaluate := by
  funext n code input
  have initial : read input (empty n) = input := by funext i; simp [read, empty]
  rw [evaluate, show overlay input = read input from funext (overlay_eq input), execute_eq, initial]

end RegScript.NanoBase.SparseFrame
