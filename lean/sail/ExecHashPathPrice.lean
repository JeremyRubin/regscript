import ExecHashPathFeeCode

/-! The fee multiplies the parent rate by the number of digest calls.
  The activity counter instead uses the shorter preimage for a leaf.
  All intermediate products fit before the two wrapping meter stores. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open WalkBatch.Preflight

variable {w : Registers} {mode : UInt8} {width size pre depth leaf total : Nat}

def pathBlocks (total size depth leaf : Nat) :=
  depth * VM.blocks total + leaf * VM.blocks (total-size)

private theorem extraSize (width size : Nat) (low : 1 ≤ width) (high : width ≤ 8) (small : size ≤ 32) :
    rv.plus (width-1) 1 = width ∧ rv.left (rv.plus size width) 1 = 2*width + 2*size := by
  refine ⟨by simp only [rv, add]; omega, ?_⟩
  rw [show rv.plus size width = size+width from Nat.mod_eq_of_lt (by omega)]
  change ((size+width) <<< 1)%2^64 = _
  rw [Nat.shiftLeft_eq]
  omega

private theorem pathSetupCost (depth : Nat) (small : depth ≤ 127) :
    rv.plus (rv.right (rv.plus depth 9) 3) 1 = 1 + (2+depth+7)/8 := by
  rw [show rv.plus depth 9 = depth+9 from Nat.mod_eq_of_lt (by omega),
    show rv.right (depth+9) 3 = (depth+9)/8 from Nat.shiftRight_eq_div_pow _ _]
  simp only [rv, add]
  omega

theorem pathMeasure.values (pool : Nat) (hi : w 21 = width-1) (amount : w 18 = size)
    (levels : w 20 = mode.toNat%128) (flags : w 22 = mode.toNat)
    (low : 1 ≤ width) (high : width ≤ 8) (small : size ≤ 32) (room : pre ≤ 520) :
    let t := pathMeasure rv w pre pool
    let total := pre + 2*width + 2*size
    t 10 = width ∧ t 11 = mode.toNat/128 ∧ t 12 = VM.blocks total ∧
      t 13 = total ∧ t 14 = pathBlocks total size (mode.toNat%128) (mode.toNat/128) ∧
      t 15 = 1 + (2+mode.toNat%128+7)/8 := by
  have fields (op : Alu) :
      let t := pathMeasure op w pre pool
      let width := op.plus (w 21) 1
      let leaf := op.right (w 22) 7
      let total := op.plus pre (op.left (op.plus (w 18) width) 1)
      let pad := op.plus total 72
      let blocks := op.right pad 6
      t 10 = width ∧ t 11 = leaf ∧ t 12 = blocks ∧ t 13 = total ∧
        t 14 = op.plus (op.mul (op.right (op.minus pad (w 18)) 6) leaf) (op.mul blocks (w 20)) ∧
        t 15 = op.plus (op.right (op.plus (w 20) 9) 3) 1 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨widthEq,leafEq,blocksEq,totalEq,logical,setup⟩ := fields rv
  have := mode.toNat_lt
  have levelBound : mode.toNat%128 ≤ 127 := by omega
  obtain ⟨plus,shift⟩ := extraSize width size low high small
  have len : rv.plus pre (2*width+2*size) = pre+2*width+2*size := by
    rw [Nat.add_assoc pre]
    exact Nat.mod_eq_of_lt (by omega)
  dsimp only
  rw [widthEq,leafEq,blocksEq,totalEq,logical,setup,hi,flags,amount,levels,plus,shift,len,
    show rv.right mode.toNat 7 = mode.toNat/128 from Nat.shiftRight_eq_div_pow _ _,
    hashReceipt.pathBlocks (by omega) (by omega) levelBound (by omega),
    hashReceipt.padding (by omega), pathSetupCost _ levelBound]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pathPrice.value (levels : w 20 = depth) (flag : w 11 = leaf)
    (blocks : w 12 = VM.blocks total) (setup : w 15 = 1 + (2+depth+7)/8)
    (small : depth ≤ 127) (single : leaf ≤ 1) (room : total ≤ 1024) :
    pathPrice rv w 12 = Compute.path total depth leaf := by
  have fields (op : Alu) : pathPrice op w 12 =
      op.plus (op.mul (op.plus (w 12) 1) (op.plus (w 11) (w 20))) (w 15) := rfl
  have top : VM.blocks total + 1 ≤ 18 := by unfold VM.blocks; omega
  have product := Nat.mul_le_mul (show depth+leaf ≤ 128 by omega) top
  rw [fields, levels, flag, blocks, setup,
    show rv.plus (VM.blocks total) 1 = VM.blocks total + 1 from Nat.mod_eq_of_lt (by omega),
    show rv.plus leaf depth = depth+leaf by simp only [rv,add]; omega]
  change (((VM.blocks total+1)*(depth+leaf))%2^64 + _) % 2^64 =
    1 + (2+depth+7)/8 + (depth+leaf)*(VM.blocks total+1)
  rw [Nat.mul_comm (VM.blocks total+1)]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
