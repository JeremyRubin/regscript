import ExecSliceBitsCursor

/-! Word shifts are exact on the input bytes. The final mask is
  formed by shifting and then complementing a sign-extended word
  of all ones. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace BitsCode

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc slice fuel ptr width pad start bits n : Nat} {data : Bytes}

theorem subExact {x y : Nat} (le : y ≤ x) (small : x < 2^31) :
    rv.subWord x y = x-y := by
  simp only [rv, subw, sx]
  split <;> omega

theorem rightExact {x y : Nat} (small : x < 2^31) (width : y < 32) :
    rv.shift x y = x >>> y := by
  have := Nat.shiftRight_le x y
  simp only [rv, srlw, Nat.mod_eq_of_lt width, Nat.mod_eq_of_lt (by omega : x < 2^32), sx]
  split <;> omega

private theorem leftExact {x y : Nat} (small : x < 256) (width : y ≤ 8) :
    rv.leftWord x y = x <<< y := by
  have p : 2^y ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) width
  have := Nat.mul_le_mul (Nat.le_of_lt small) p
  simp only [rv, sllw, slli, Nat.mod_eq_of_lt (by omega : y < 32), Nat.shiftLeft_eq, sx]
  split <;> omega

theorem maskExact (bound : n ≤ 8) :
    rv.xor (rv.leftWord (2^64-1) n) (2^64-1) = (1 <<< n)-1 := by
  have table : ∀ i : Fin 9, rv.xor (rv.leftWord (2^64-1) i.val) (2^64-1) = (1 <<< i.val)-1 :=
    by decide
  exact table ⟨n, Nat.lt_succ_of_le bound⟩

variable {a : UInt8}

theorem singleExact (size : w 14 = n) (first : w 15 = a.toNat) (avail : w 17 = 8-start%8)
    (inside : n ≤ 8-start%8) :
    single rv w 15 = a.toNat >>> (8-start%8-n) := by
  have eq (op : Alu) : single op w 15 = op.shift (w 15) (op.subWord (w 17) (w 14)) := rfl
  have := a.toNat_lt
  rw [eq, avail, first, size, subExact inside (by omega), rightExact (by omega) (by omega)]

theorem spanningExact (eight : w 12 = 8) (size : w 14 = n) (first : w 15 = a.toNat)
    (avail : w 17 = 8-start%8) (bound : n ≤ 8) (cross : 8-start%8 < n) (b : UInt8) :
    let extra := n-(8-start%8)
    spanning rv w b.toNat 15 = (a.toNat <<< extra) ||| (b.toNat >>> (8-extra)) := by
  have eq (op : Alu) : spanning op w b.toNat 15 =
      let diff := op.subWord (w 14) (w 17)
      op.join (op.shift b.toNat (op.subWord (w 12) diff)) (op.leftWord (w 15) diff) := rfl
  have := b.toNat_lt
  dsimp only at eq ⊢
  rw [eq, avail, first, size, eight, subExact (Nat.le_of_lt cross) (by omega),
    subExact (by omega) (by omega), rightExact (by omega) (by omega),
    leftExact a.toNat_lt (by omega)]
  exact Nat.or_comm _ _

end BitsCode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
