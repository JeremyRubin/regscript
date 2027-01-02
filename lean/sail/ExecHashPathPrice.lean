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

theorem pathMeasure.values (hi : w 22 = width-1) (amount : w 18 = size)
    (low : 1 ≤ width) (high : width ≤ 8) (small : size ≤ 32) (room : pre ≤ 520) :
    let t := pathMeasure rv w pre
    t 22 = width ∧ t 11 = pre + 2*width + 2*size := by
  have fields (op : Alu) :
      let t := pathMeasure op w pre
      let width := op.plus (w 22) 1
      t 22 = width ∧ t 11 = op.plus pre (op.left (op.plus (w 18) width) 1) := ⟨rfl,rfl⟩
  obtain ⟨widthEq,totalEq⟩ := fields rv
  obtain ⟨plus,shift⟩ := extraSize width size low high small
  dsimp only
  rw [widthEq,totalEq,hi,amount,plus,shift,Nat.add_assoc pre]
  exact ⟨rfl, Nat.mod_eq_of_lt (by omega)⟩

theorem pathPrice.values (levels : w 20 = depth) (flags : w 10 = mode.toNat)
    (length : w 11 = total) (small : depth ≤ 127) (room : total ≤ 1024) (left : Nat) :
    let leaf := mode.toNat / 128
    let t := pathBalance rv (pathPrice rv w) left
    rv.right (w 10) 7 = leaf ∧ t 12 = Compute.path total depth leaf ∧
      rv.plus (w 11) 72 = total+72 ∧ rv.right (rv.plus (w 11) 72) 6 = VM.blocks total ∧
      pathPrice rv w 14 = depth+leaf := by
  have fields (op : Alu) :
      let leaf := op.right (w 10) 7
      let pad := op.plus (w 11) 72
      let rate := op.right pad 6
      let calls := op.plus leaf (w 20)
      let setup := op.right (op.plus (w 20) 9) 3
      let t := pathBalance op (pathPrice op w) left
      op.right (w 10) 7 = leaf ∧ t 12 = op.plus (op.plus setup (op.mul (op.plus rate 1) calls)) 1 ∧
        op.plus (w 11) 72 = pad ∧ op.right (op.plus (w 11) 72) 6 = rate ∧ pathPrice op w 14 = calls := ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨_,fee,_,_,calls⟩ := fields rv
  have := mode.toNat_lt
  have top : VM.blocks total + 1 ≤ 18 := by unfold VM.blocks; omega
  have product := Nat.mul_le_mul (show depth+mode.toNat/128 ≤ 128 by omega) top
  dsimp only
  rw [fee,calls,levels,flags,length,
    show rv.right mode.toNat 7 = mode.toNat/128 from Nat.shiftRight_eq_div_pow _ _,
    hashReceipt.padding (by omega),
    show rv.plus (VM.blocks total) 1 = VM.blocks total + 1 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (mode.toNat/128) depth = depth+mode.toNat/128 by simp only [rv,add]; omega]
  refine ⟨rfl,?_,Nat.mod_eq_of_lt (by omega),rfl,rfl⟩
  simp only [rv, add, mul, Nat.shiftRight_eq_div_pow, Compute.path]
  rw [Nat.mul_comm (VM.blocks total+1), show Compute.blocks total = VM.blocks total from rfl]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
