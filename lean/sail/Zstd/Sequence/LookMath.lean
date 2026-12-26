import Zstd.Sequence.LookCode

/-! Every short-path iteration slides the window down one byte. New
    bytes enter at bit 56 and never overlap the previous contents. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxHeartbeats 400000

def LookKept (u v : Registers) := ∀ i, i ∉ [5,6,7,16,17,28,29,30] → v i = u i

variable {u v w : Registers} {base n : Nat}

theorem LookKept.trans (p : LookKept u v) (q : LookKept v w) : LookKept u w :=
  fun i free => (q i free).trans (p i free)

theorem lookCount.values (small : u 15 < 2^30) :
    let v := lookCount rv u
    v 5 = 63 ∧ v 16 = u 15+7 ∧ v 17 = (u 15+7)/8 ∧ LookKept u v := by
  have add : rv.addWord (u 15) 7 = u 15+7 := by
    change addw _ _ = _
    rw [addw,Nat.mod_eq_of_lt (by omega),sx,if_pos (by omega)]
  refine ⟨rfl,add,?_,?_⟩
  · change rv.shift (rv.addWord (u 15) 7) 3 = _
    rw [add]
    change srlw _ 3 = _
    rw [srlw,Nat.mod_eq_of_lt (show u 15+7 < 2^32 by omega),Nat.shiftRight_eq_div_pow,show 3%32 = 3 from rfl,
      sx,if_pos (by omega)]
  intro i free
  simp at free
  simp only [lookCount,put,free,↓reduceIte]

theorem lookSetup.values (count : u 17 = n) (live : 0 < n) (fits : base+n < 2^64) :
    let v := lookSetup rv u base
    v 5 = base ∧ v 16 = 0 ∧ v 17 = base+n ∧ LookKept u v := by
  have endPtr : rv.plus base (u 17) = base+n := by rw [count]; exact Nat.mod_eq_of_lt fits
  refine ⟨Nat.mod_eq_of_lt (show base < 2^64 by omega),rfl,?_,?_⟩
  · change rv.plus (rv.plus base (u 17)) (rv.ltU (u 17) 1) = _
    rw [endPtr,show rv.ltU (u 17) 1 = 0 by change sltu _ _ = _; rw [sltu,if_neg (by omega)]]
    exact Nat.mod_eq_of_lt fits
  intro i free
  simp at free
  simp only [lookSetup,put,free,↓reduceIte]

theorem lookByte.values {x : Nat} (addr : u 5 = base) (fits : base+1 < 2^64)
    (word : u 16 < 2^64) (byte : x < 256) :
    let v := lookByte rv u x
    v 5 = base+1 ∧ v 16 = x * 256^7 + u 16/256 ∧ v 16 < 2^64 ∧ LookKept u v := by
  have inc : rv.plus (u 5) 1 = base+1 := by rw [addr]; exact Nat.mod_eq_of_lt fits
  have value : rv.join (rv.left x 56) (rv.right (u 16) 8) = x * 256^7 + u 16/256 := by
    change ((x <<< 56) % 2^64) ||| (u 16 >>> 8) = _
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega),
      ← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt (by omega),Nat.shiftLeft_eq]
  refine ⟨inc,value,?_,?_⟩
  · change rv.join (rv.left x 56) (rv.right (u 16) 8) < _
    rw [value]
    omega
  intro i free
  simp at free
  simp only [lookByte,put,free,↓reduceIte]

theorem lookByte.prepend (m : RAM) (p word : Nat) (short : n ≤ 7) :
    readLE m n (p+1) * 256^(8-n) + ((m p).toNat * 256^7 + word/256)/256^n =
      readLE m (n+1) p * 256^(8-(n+1)) + word/256^(n+1) := by
  have scale : (m p).toNat * 256^7 = 256^n * ((m p).toNat * 256^(7-n)) := by
    rw [Nat.mul_left_comm (256^n),← Nat.pow_add,Nat.add_sub_of_le short]
  have stride : 256^(8-n) = 256 * 256^(7-n) := by
    rw [show 8-n = 7-n+1 by omega,Nat.pow_succ,Nat.mul_comm]
  rw [scale,Nat.mul_add_div (Nat.pow_pos (by decide)),Nat.div_div_eq_div_mul,
    show 256 * 256^n = 256^(n+1) by rw [Nat.pow_succ,Nat.mul_comm],stride,
    readLE,show 8-(n+1) = 7-n by omega,Nat.add_mul,Nat.mul_assoc 256,
    Nat.mul_left_comm (readLE m n (p+1)),Nat.add_left_comm,Nat.add_assoc]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
