import Zstd.Build.RowCode
import Zstd.Build.RowState
import ZstdFseWidthBits

/-! The counter is a halfword. Clang uses full-width shifts for the
    first three steps of the spread, combines a left and right shift
    for the fourth, and omits the fifth because no high bits remain. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def merge (x n : Nat) := x ||| (x >>> n)

private theorem merged {x : Nat} (h : x < 2^16) (n : Nat) : merge x n < 2^16 := by
  apply Nat.or_lt_two_pow h
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h

private theorem spread_eq {x n : Nat} (h : x < 2^16) (small : n < 32) :
    Fse.spread rv x n = merge x n := by
  have hi := Nat.div_le_self x (2^n)
  change x ||| srlw x n = _
  rw [srlw,Nat.mod_eq_of_lt (show x < 2^32 by omega),Nat.mod_eq_of_lt small,sx,
    if_pos (by rw [Nat.shiftRight_eq_div_pow]; omega)]
  rfl

private theorem extract {x l r n : Nat} (eq : n = l+r) (fits : x * 2^l < 2^64) :
    rv.right (rv.left x l) n = x >>> r := by
  change slli x l >>> n = _
  rw [eq,slli,Nat.mod_eq_of_lt (by rwa [Nat.shiftLeft_eq]),Nat.shiftRight_add,Nat.shiftLeft_shiftRight]

private theorem lastSpread {x : Nat} (h : x < 2^16) :
    rv.join x (rv.right (rv.left x 48) 56) = merge x 8 :=
  congrArg (rv.join x) (extract (x := x) (l := 48) (r := 8) (n := 56) rfl (by omega))

private theorem spreadWord (t : Registers) (hi : t 7 < 2^16) :
    rowSpread rv t 28 = Fse.spreadWord rv (t 7) := by
  have pair := merged hi 1
  have quad := merged pair 2
  have octet := merged quad 4
  have full := merged octet 8
  let x := merge (merge (merge (t 7) 1) 2) 4
  change rv.join x (rv.right (rv.left x 48) 56) = _
  rw [lastSpread octet,Fse.spreadWord,spread_eq (n := 1) hi (by decide),
    spread_eq (n := 2) pair (by decide),
    spread_eq (n := 4) quad (by decide),spread_eq (n := 8) octet (by decide),
    spread_eq (n := 16) full (by decide)]
  change merge x 8 = merge x 8 ||| (merge x 8 >>> 16)
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt full,Nat.or_zero]

private theorem countBits (op : Alu) (t : Registers) :
    rowPop op (rowSpread op t) 28 =
      Fse.countBits op (t 15) (t 16) (t 17) (t 6) (rowSpread op t 28) := by rfl

variable {domain : Nat → Prop} {w t : Registers} {log i state : Nat} {freq : List Int}

theorem RowState.log2 (r : RowState w t log i) (lo : 2 ≤ t 7) (hi : t 7 < 2^16) :
    rowPop rv (rowSpread rv t) 28 = (t 7).log2 := by
  rw [countBits,spreadWord t hi,r.pairs,r.quads,r.bytes,r.scale]
  exact Fse.widthBits_eq lo (by omega)

private theorem subExact {x y : Nat} (lo : y ≤ x) (hi : x < 2^31) :
    rv.subWord x y = x-y := by
  change subw _ _ = _
  unfold subw sx
  split <;> omega

private theorem shiftExact {x n : Nat} (hi : x * 2^n < 2^31) (small : n < 32) :
    rv.leftWord x n = x * 2^n := by
  change sllw _ _ = _
  rw [sllw,slli,Nat.mod_eq_of_lt small,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega),sx,if_pos hi]

private theorem rowFieldBase (op : Alu) (t : Registers) :
    rowFinish op t 7 = op.subWord (op.leftWord (t 7) (op.subWord (t 11) (t 28))) (t 14) := rfl

private theorem rowFieldWidth (op : Alu) (t : Registers) :
    rowFinish op t 28 = op.subWord (t 11) (t 28) := rfl

theorem Frame.rowFields (h : Frame domain w log freq) (r : RowState w t log i)
    (pos : 0 < state) (bound : state < 2 * 2^log) (counter : t 7 = state)
    (power : t 28 = state.log2) :
    let bits := log - state.log2
    rv.half (rowFinish rv t 7) = state * 2^bits - 2^log ∧
      rv.byte (rowFinish rv t 28) = bits := by
  have limit := h.limit
  have hi := h.valid.hi
  obtain ⟨width,low,high⟩ := Zstd.BuildFse.scaled pos bound
  rw [Nat.shiftLeft_eq] at low high
  dsimp only
  rw [rowFieldBase,rowFieldWidth,r.depth,r.size,counter,power,subExact width (by omega),
    shiftExact (x := state) (n := log-state.log2) (by omega) (by omega),subExact low (by omega)]
  exact ⟨Nat.mod_eq_of_lt (show state * 2^(log-state.log2) - 2^log < 65536 by omega),
    Nat.mod_eq_of_lt (show log-state.log2 < 256 by omega)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
