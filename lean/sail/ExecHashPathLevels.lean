import Execution.Audit
import RegScript.Base

/-! The sibling block is read once and indexed by the linked loop.
  Relate that traversal to the VM's stream semantics at every depth. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def pathRows (ctx : VM.Context) (pre : Bytes) (width size level index : Nat) :
    Nat → Bytes → Bytes → Option Bytes
  | 0, node, _ => some node
  | depth+1, node, siblings => do
    let sibling := siblings.take size
    let left := if index%2 = 0 then node else sibling
    let right := if index%2 = 0 then sibling else node
    let parent ← VM.hashN ctx size
      [pre,VM.bigEndian (level+1) width,VM.bigEndian (index/2) width,left,right].flatten
    pathRows ctx pre width size (level+1) (index/2) depth parent (siblings.drop size)

/-- The one-shot read can be replaced by successive fixed-size reads.
    On success the suffix and all other machine fields are unchanged. -/
theorem pathLevels_rows_append (ctx : VM.Context) (pre : Bytes) (width size level index depth : Nat)
    (node siblings : Bytes) (st : VM.Machine) (bound : size ≤ 520)
    (len : siblings.length = depth*size) :
    VM.pathLevels ctx pre width size level index depth node {st with stream := siblings++st.stream} =
      (pathRows ctx pre width size level index depth node siblings).map fun root => (root,st) := by
  induction depth generalizing level index node siblings with
  | zero =>
    have empty : siblings = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst siblings
    rfl
  | succ depth ih =>
    rw [Nat.succ_mul] at len
    have enough : size ≤ siblings.length := by omega
    have tail : (siblings.drop size).length = depth*size := by rw [List.length_drop]; omega
    have read : VM.Machine.read {st with stream := siblings++st.stream} size =
        some (siblings.take size,{st with stream := siblings.drop size++st.stream}) := by
      simp only [VM.Machine.read,List.length_append,if_pos (And.intro bound
        (show size ≤ siblings.length+st.stream.length by omega)),List.take_append_of_le_length enough,
        List.drop_append_of_le_length enough]
    rw [VM.pathLevels,read,pathRows]
    simp only [bind,Option.bind_some]
    have order :
        pre ++ VM.bigEndian (level+1) width ++ VM.bigEndian (index/2) width ++
          (if index%2 == 0 then node ++ siblings.take size else siblings.take size ++ node) =
        [pre,VM.bigEndian (level+1) width,VM.bigEndian (index/2) width,
          if index%2 = 0 then node else siblings.take size,
          if index%2 = 0 then siblings.take size else node].flatten := by
      by_cases even : index%2 = 0 <;> simp [even]
    rw [order]
    cases VM.hashN ctx size _ with
    | none => rfl
    | some parent => exact ih _ _ parent _ tail

theorem pathLevels_rows (ctx : VM.Context) (pre : Bytes) (width size level index depth : Nat)
    (node siblings : Bytes) (bound : size ≤ 520) (len : siblings.length = depth*size) :
    VM.pathLevels ctx pre width size level index depth node {stream := siblings} =
      (pathRows ctx pre width size level index depth node siblings).map fun root => (root,{}) := by
  simpa only [List.append_nil] using
    pathLevels_rows_append ctx pre width size level index depth node siblings {} bound len

end

run_cmd auditExecution

end RegScript.RV64.SailProof.HashOp
