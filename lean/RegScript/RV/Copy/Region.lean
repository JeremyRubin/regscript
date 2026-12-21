import RegScript.RV.Copy.Image

namespace RegScript.RVCopyLiterals
open RV64

/-- Execute a half-open instruction range, passing the PC, registers and
remaining instruction budget to the enclosing decoder at every exit. -/
def runRegion (first stop : Nat) (m : Alu) (exit : Nat → Nat → Registers → Trace) :
    Nat → Nat → Registers → Trace
  | 0, _, _ => .fault
  | k+1, pc, s =>
    if first ≤ pc ∧ pc < stop then
      match code[pc]? with
      | none => .fault
      | some i => linkedStep m code.length i pc s (runRegion first stop m exit k)
    else exit (k+1) pc s

/-- Both inlined copies share this Huffman symbol loop. -/
abbrev region := runRegion 69 141

/-- The contiguous copy also shares stream selection and advancement. -/
abbrev streamRegion := runRegion 55 153

/-- The paged copy changes register allocation at the stream trailer. -/
abbrev trailerRegion := runRegion 141 153

theorem runRegion_code (first stop : Nat) (m : Alu) :
    runRegion first stop m (execute m code) = execute m code := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    funext pc s
    rw [runRegion, ih]
    split
    · rw [execute]
      cases code[pc]? <;> rfl
    · rfl

theorem region_code (m : Alu) : region m (execute m code) = execute m code :=
  runRegion_code 69 141 m

theorem streamRegion_code (m : Alu) : streamRegion m (execute m code) = execute m code :=
  runRegion_code 55 153 m

theorem trailerRegion_code (m : Alu) : trailerRegion m (execute m code) = execute m code :=
  runRegion_code 141 153 m

end RegScript.RVCopyLiterals
