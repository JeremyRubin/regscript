import RegScript.Nano.Symbolic.Value
import RegScript.Nano.Encoding.ByteOutput
import RegScript.ReleaseSliceExecution

namespace RegScript.NanoBase.Symbolic
open ShaMessage Std.Tactic.BVDecide

theorem pack_eq (v : Value) (a : BVExpr.Assignment) :
    ((ByteOutput.pack v).eval a).toNat = VM.unsigned (v.map (byte a)).reverse := by
  let word := ByteOutput.pack v
  have decoded : (encode v.length word).map (byte a) = (v.map (byte a)).reverse := by
    rw [← ByteOutput.read_eq v a]
    simp only [encode,List.map_reverse]
    apply congrArg List.reverse
    apply List.ext_getElem
    · simp [ByteOutput.read]
    · intro i h₁ h₂
      simp only [List.getElem_map,List.getElem_range,ByteOutput.read,List.getElem_ofFn]
      rfl
  rw [← decoded,encode_eq,VM.unsigned_bigEndian_mod]
  have bound := (word.eval a).isLt
  rw [Nat.pow_mul] at bound
  exact (Nat.mod_eq_of_lt bound).symm

theorem extract_eq (a : Value) (offset width : Nat) (env : BVExpr.Assignment) :
    ((BVExpr.extract (8*a.length-(offset+width)) width
      (ByteOutput.pack a.reverse)).eval env).toNat =
    VM.field (VM.unsigned (a.map (byte env))) (8*a.length) offset width := by
  simp only [BVExpr.eval_extract,BitVec.extractLsb',BitVec.toNat_ofNat,pack_eq,
    List.map_reverse,List.reverse_reverse,VM.field]

def sliceOut (v : Value) (bytes : Bool) (start len out : Nat) : Option Value := do
  let unit := if bytes then 8 else 1
  let i := start * unit
  let bits := len * unit
  guard (out > 0 ∧ bits ≤ 8*out ∧ i+bits ≤ 8*v.length)
  return encode out (.extract (8*v.length-(i+bits)) bits (ByteOutput.pack v.reverse))

theorem sliceOut_eq (v : Value) (bytes : Bool) (start len out : Nat)
    (env : BVExpr.Assignment) :
    (sliceOut v bytes start len out).map (List.map (byte env)) =
    ReleaseMachine.sliceOut false (v.map (byte env)) bytes start len out := by
  simp only [sliceOut, ReleaseMachine.sliceOut, guard, List.length_map,
    Bool.false_eq_true, ↓reduceIte]
  generalize (if bytes then 8 else 1 : Nat) = unit
  split
  · simp only [pure, bind, Option.bind_some, Option.map_some, encode_eq, extract_eq]
  · rfl

end RegScript.NanoBase.Symbolic
