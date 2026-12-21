import RegScript.Nano.Base
import RegScript.BoundedFold

namespace RegScript.NanoBase

/-- Store intermediate bits in an indexed array. Every NAND reads and
writes once, including when many later gates use the same result. -/
def runVector (code : Body n) (s : Vector Bool n) : Option (Vector Bool n) :=
  match code with
  | .skip => some s
  | .reject => none
  | .literal dst bit => some (s.set dst.val bit dst.isLt)
  | .nand dst a b => some (s.set dst.val (!(s[a] && s[b])) dst.isLt)
  | .seq a b => (runVector a s).bind (runVector b)
  | .branch i yes no => if s[i] then runVector yes s else runVector no s
  | .repeatN count body => count.foldM (fun _ _ f => runVector body f) s

def readVector (s : Vector Bool n) : Frame n := fun i => s[i]

private theorem set_eq (s : Vector Bool n) (i : Fin n) (bit : Bool) :
    readVector (s.set i.val bit i.isLt) = fun j => if j = i then bit else readVector s j := by
  funext j
  simp [readVector, Vector.getElem_set, Fin.ext_iff, eq_comm]

private theorem bind_eq (s : Option (Vector Bool n)) (f : Vector Bool n → Option (Vector Bool n))
    (g : Frame n → Option (Frame n)) (h : ∀ v, (f v).map readVector = g (readVector v)) :
    (s.bind f).map readVector = (s.map readVector).bind g := by
  cases s <;> simp [h]


theorem runVector_eq (code : Body n) (s : Vector Bool n) :
    (runVector code s).map readVector = run code (readVector s) := by
  induction code generalizing s with
  | skip | reject => rfl
  | literal dst bit => simp [runVector, run, set_eq]
  | nand dst a b => simp [runVector, run, set_eq, readVector]
  | seq a b ha hb => rw [runVector, run, bind_eq _ _ _ hb, ha]
  | branch i yes no hy hn => cases h : s[i] <;> simp [runVector, run, readVector, h, hy, hn]
  | repeatN count body ih =>
    exact foldM_map readVector _ _ ih count s

end RegScript.NanoBase
