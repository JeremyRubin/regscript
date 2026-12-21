import RegScript.CSource.Memory.Cursor
import RegScript.CSource.Memory.CursorIR
import RegScript.CSource.Memory.Imports

namespace RegScript.CSource.CursorIR
open RestrictedC (CursorOp rsByte rsTake runByte runSpan)

theorem read_iff {p : RestrictedC.Verifier.Program} {source : Tree} {ops : List (CursorOp k)}
    (found : Clang.read source = some p) (exactOps : Cursor.read k source = some ops) (t : Tree) :
    Clang.read t = some p ↔ Cursor.read k t = some ops := by
  rw [Cursor.read_iff,← (Cursor.read_iff ..).mp exactOps]
  exact ⟨fun h => (Clang.sound h).trans (Clang.sound found).symm, fun h => h.symm ▸ found⟩

def byteCode := Clang.Helpers.memory[1].program
def spanCode := Clang.Helpers.memory[0].program

set_option maxRecDepth 4096

theorem byte_eq (memory : Bytes) (r : Reader) (out : UInt8) :
    byte memory r out byteCode = runByte memory rsByte r out := by
  change (if (r.pos == r.len) then some (false,r,out) else do
    let (next,b) ← (do
      let some base := r.data | none
      let v ← memory[base + r.pos]?
      return (r.skip 1,v))
    return (true,next,b)) = _
  simp only [beq_iff_eq,rsByte,runByte]
  split
  · rfl
  · cases r.data <;> simp
    rename_i base
    cases memory[base + r.pos]? <;> rfl

theorem span_eq (n : Nat) (r : Reader) (out : Option Span) :
    span n r out spanCode = some (runSpan n rsTake r out) := by
  change (if decide (n > r.len - r.pos) then some (false,r,out) else do
    let (t,s) ← (if out.isNone then some (r,none) else do
      let ptr ← (if r.data.isSome then do
        let some base := r.data | none
        return some (base+r.pos)
      else some none)
      return (r,some (Span.mk ptr n)))
    return (true,t.skip n,s)) = _
  simp only [decide_eq_true_eq,rsTake,runSpan]
  split
  · rfl
  · cases out <;> cases r.data <;> rfl

end RegScript.CSource.CursorIR
