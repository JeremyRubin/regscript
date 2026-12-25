import ExecProductMul

/-! MULADD adds the two remaining inputs to the low half and
  accumulates both carry bits into the high half. The largest
  possible result still fits in the two output words. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open VM.CPolicyArithmetic

def accumulate (op : Alu) (w : Registers) :=
  let t := put w 20 (op.plus (w 19) (w 20))
  let t := put t 11 (op.ltU (t 20) (w 19))
  let t := put t 20 (op.plus (w 10) (t 20))
  let t := put t 11 (op.plus (w 21) (t 11))
  let t := put t 21 (op.ltU (t 20) (w 10))
  put t 21 (op.plus (t 11) (t 21))

structure AccumulateCode (code : List Insn) (product : Nat) : Prop where
  add : ∀ op w, runSegment code op 6 (product+222) w =
    .tail (address (product+228)) (accumulate op w)

variable {domain : Nat → Prop} {w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {product fuel : Nat} {x y c d : UInt64}

private theorem addFields (p : UInt64 × UInt64) (c : UInt64) :
    rv.plus c.toNat p.1.toNat = (addWord p c).1.toNat ∧
    rv.plus p.2.toNat (rv.ltU (rv.plus c.toNat p.1.toNat) c.toNat) = (addWord p c).2.toNat := by
  have low : rv.plus c.toNat p.1.toNat = (p.1+c).toNat := by
    rw [UInt64.toNat_add]
    exact congrArg (· % 2^64) (Nat.add_comm c.toNat p.1.toNat)
  refine ⟨low, ?_⟩
  rw [low]
  unfold addWord
  dsimp only
  by_cases carry : p.1+c < c
  · rw [if_pos carry]
    have bit : rv.ltU (p.1+c).toNat c.toNat = 1 := if_pos (UInt64.lt_iff_toNat_lt.mp carry)
    rw [bit, UInt64.toNat_add]
    rfl
  rw [if_neg carry]
  have bit : rv.ltU (p.1+c).toNat c.toNat = 0 := if_neg (mt UInt64.lt_iff_toNat_lt.mpr carry)
  rw [bit, UInt64.toNat_add]
  rfl

private theorem words (p : UInt64 × UInt64) :
    p.1.toNat = wide p % 2^64 ∧ p.2.toNat = wide p / 2^64 := by
  change p.1.toNat = (p.1.toNat + 2^64 * p.2.toNat) % 2^64 ∧
    p.2.toNat = (p.1.toNat + 2^64 * p.2.toNat) / 2^64
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.toNat_lt,
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt p.1.toNat_lt, Nat.zero_add]
  exact ⟨rfl, rfl⟩

private theorem accumulate.fields (op : Alu) (w : Registers) :
    let lo := op.plus (w 19) (w 20)
    let hi := op.plus (w 21) (op.ltU lo (w 19))
    let next := op.plus (w 10) lo
    accumulate op w 20 = next ∧ accumulate op w 21 = op.plus hi (op.ltU next (w 10)) := ⟨rfl, rfl⟩

theorem AccumulateCode.run (code : AccumulateCode (loadLinked text 0) product)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (product+222) w m)
    (low : w 20 = x.toNat * y.toNat % 2^64) (high : w 21 = x.toNat * y.toNat / 2^64)
    (first : w 19 = c.toNat) (second : w 10 = d.toNat) :
    ∃ t, (∀ i, i ≠ 11 → i ≠ 20 → i ≠ 21 → t i = w i) ∧
      t 20 = (x.toNat * y.toNat + c.toNat + d.toNat) % 2^64 ∧
      t 21 = (x.toNat * y.toNat + c.toNat + d.toNat) / 2^64 ∧
      Link.AtPC text domain s (fuel+6) (product+228) t m := by
  let p := (x*y, highWord x y)
  have lo : w 20 = p.1.toNat := by rw [low]; exact (UInt64.toNat_mul x y).symm
  have hi : w 21 = p.2.toNat := high.trans (highWord_correct x y).symm
  obtain ⟨l, h⟩ := accumulate.fields rv w
  rw [lo, first, second, (addFields p c).1, (addFields (addWord p c) d).1] at l
  rw [lo, hi, first, second, (addFields p c).2, (addFields p c).1,
    (addFields (addWord p c) d).2] at h
  obtain ⟨l', h'⟩ := words (addWord (addWord p c) d)
  rw [show wide (addWord (addWord p c) d) = _ from mulAdd_correct x y c d] at l' h'
  refine ⟨_, ?_, l.trans l', h.trans h', hit.then_tail image (by decide) (code.add rv w)⟩
  intro i h11 h20 h21
  simp only [accumulate, put, h11, h20, h21, ↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
