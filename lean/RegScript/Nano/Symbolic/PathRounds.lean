import RegScript.Nano.Symbolic.ChainRounds

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

def pathPair (index : BVExpr 64) (node sibling : Value) : Value :=
  selectBytes (.extract 0 1 index) (sibling ++ node) (node ++ sibling)

theorem pathPair_eq (env : BVExpr.Assignment) (index : BVExpr 64) (node sibling : Value) :
    readValue env (pathPair index node sibling) =
      if (index.eval env).toNat % 2 == 0 then readValue env node ++ readValue env sibling
      else readValue env sibling ++ readValue env node := by
  rw [pathPair, selectBytes_eq _ _ _ _ (by simp [Nat.add_comm])]
  have odd : CompiledMerkle.flag env (.extract 0 1 index) = true ↔
      (index.eval env).toNat % 2 = 1 := by
    simp [CompiledMerkle.flag, BitVec.getLsbD, Nat.testBit]
  simp only [odd, readValue, List.map_append, beq_iff_eq]
  rcases Nat.mod_two_eq_zero_or_one (index.eval env).toNat with h|h <;> simp [h]

def parentIndex (index : BVExpr 64) : BVExpr 64 := .extract 1 64 index

theorem parentIndex_eq (env : BVExpr.Assignment) (index : BVExpr 64) :
    ((parentIndex index).eval env).toNat = (index.eval env).toNat / 2 := by
  simp only [parentIndex, BVExpr.eval_extract, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (index.eval env).isLt)

def pathRounds (pre : Value) (width size : Nat) :
    Nat → BVExpr 64 → Nat → Value → Value → Value
  | _, _, 0, node, _ => node
  | level, index, depth+1, node, siblings =>
    let pair := pathPair index node (siblings.take size)
    let parent := parentIndex index
    let input := pre ++ (VM.bigEndian (level+1) width).map literal ++ encode width parent ++ pair
    pathRounds pre width size (level+1) parent depth (hashN size input) (siblings.drop size)

theorem pathRounds_eq {ctx : VM.Context} (sha : ctx.sha256 = Hash.sha256)
    (env : BVExpr.Assignment) (pre : Value) (width size level : Nat) (index : BVExpr 64)
    (depth : Nat) (node siblings : Value) (small : size ≤ 520)
    (len : siblings.length = depth*size) :
    (VM.pathLevels ctx (readValue env pre) width size level (index.eval env).toNat depth
      (readValue env node) {stream := readValue env siblings}).map Prod.fst =
      some (readValue env (pathRounds pre width size level index depth node siblings)) := by
  induction depth generalizing level index node siblings with
  | zero => rfl
  | succ depth ih =>
    rw [Nat.succ_mul] at len
    let pair := pathPair index node (siblings.take size)
    let parent := parentIndex index
    let input := pre ++ (VM.bigEndian (level+1) width).map literal ++ encode width parent ++ pair
    have bytes : readValue env input = readValue env pre ++ VM.bigEndian (level+1) width ++
        VM.bigEndian ((index.eval env).toNat / 2) width ++ readValue env pair := by
      simp only [input, readValue, List.map_append, encode_eq, parent, parentIndex_eq]
      rw [show ((VM.bigEndian (level+1) width).map literal).map (byte env) = _ from
        literal_eq env (VM.bigEndian (level+1) width)]
    have digest := hashN_eq (env := env) sha size input
    rw [bytes, pathPair_eq] at digest
    rw [VM.pathLevels, pathRounds]
    have room : size ≤ (readValue env siblings).length := by
      simp only [readValue, List.length_map]; omega
    have take : (readValue env siblings).take size = readValue env (siblings.take size) :=
      (List.map_take ..).symm
    have drop : (readValue env siblings).drop size = readValue env (siblings.drop size) :=
      (List.map_drop ..).symm
    simp only [VM.Machine.read, small, room, and_self, ↓reduceIte, bind, Option.bind_some,
      take, drop, digest]
    rw [← parentIndex_eq]
    exact ih (level+1) parent (hashN size input) (siblings.drop size)
      (by rw [List.length_drop, len]; omega)

end RegScript.NanoBase.Symbolic.Frame
