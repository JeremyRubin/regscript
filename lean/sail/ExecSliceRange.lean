import ExecSliceRangeCode

/-! Both length guards run on bit counts. The upper bounds on the
  indexed start and wire length keep the 32-bit shifts exact. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseSliceFields

namespace RangeCode

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {slice pc fuel pos size : Nat} {f : Fields}

private theorem leftThree {n : Nat} (small : n < 2^16) :
    rv.leftWord n 3 = 8*n := by
  change sx 32 (((n <<< 3) % 2^64) % 2^32) = _
  rw [Nat.shiftLeft_eq]
  unfold sx
  split <;> omega

private theorem scaled {n : Nat} (small : n < 2^16) :
    rv.leftWord n (rv.mask (rv.subWord 0 f.bytes.toNat) 3) = n * scale f := by
  unfold scale
  cases f.bytes
  · change sx 32 (((n <<< 0) % 2^64) % 2^32) = n * 1
    rw [Nat.shiftLeft_eq]
    unfold sx
    split <;> omega
  change rv.leftWord n 3 = n * 8
  exact (leftThree small).trans (Nat.mul_comm 8 n)

private theorem scaleBound (f : Fields) : scale f ≤ 8 := by
  unfold scale
  split <;> decide

private theorem padAmount {len width : Nat} (fit : len ≤ 8*width) (small : width ≤ 255) :
    rv.minus width (rv.right (rv.plus len 7) 3) = width - VM.units len := by
  rw [show rv.plus len 7 = len+7 from Nat.mod_eq_of_lt (by omega)]
  change (width + 2^64 - ((len+7) >>> 3)) % 2^64 = width - ((len+7)/8)
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem bitRegs (op : Alu) (w : Registers) (size : Nat) :
    let r := bitRange op w size
    let shift := op.mask (op.subWord 0 (w 22)) 3
    r 23 = op.leftWord (w 21) shift ∧ r 24 = op.leftWord (w 18) shift ∧
    r 11 = op.left size 3 ∧ r 12 = op.plus (r 23) (r 24) := ⟨rfl, rfl, rfl, rfl⟩

private theorem bits (length : w 18 = f.length) (start : w 21 = pos)
    (bytes : w 22 = f.bytes.toNat) (small : size ≤ 520) (bound : pos+f.length < 2^16) :
    let r := bitRange rv w size
    r 23 = pos * scale f ∧ r 24 = f.length * scale f ∧
    r 11 = 8*size ∧ r 12 = pos * scale f + f.length * scale f := by
  obtain ⟨x, n, input, sum⟩ := bitRegs rv w size
  rw [start, bytes, scaled (by omega)] at x
  rw [length, bytes, scaled (by omega)] at n
  rw [x, n] at sum
  refine ⟨x, n, input.trans ?_, sum.trans ?_⟩
  · change (size <<< 3) % 2^64 = _
    rw [Nat.shiftLeft_eq]
    omega
  have := Nat.mul_le_mul (Nat.le_of_lt bound) (scaleBound f)
  rw [Nat.add_mul] at this
  exact Nat.mod_eq_of_lt (by omega)

private theorem outputCheck (code : RangeCode (loadLinked text 0) slice)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+167) w m) (active : Active domain v w pc m)
    (width : w 20 = f.width) (length : w 18 = f.length) (start : w 21 = pos)
    (bytes : w 22 = f.bytes.toNat) (amount : w 19 = f.width) (status : w 10 = 0)
    (x : w 23 = pos*scale f) (n : w 24 = f.length*scale f)
    (max : f.width ≤ 255) :
    if f.length*scale f > 8*f.width then
      PolicyOp.Answer text domain s v pc m false
    else ∃ n t, Active domain v t pc m ∧ t 22 = f.bytes.toNat ∧ t 19 = f.width ∧
      t 20 = f.width - VM.units (f.length*scale f) ∧ t 18 = f.length ∧ t 21 = pos ∧
      t 23 = pos*scale f ∧ t 24 = f.length*scale f ∧
      Link.AtPC text domain s n (slice+172) t m := by
  let t := put w 11 (rv.leftWord (w 20) 3)
  have live : Active domain v t pc m := active.put 11 _ (by decide)
  have limit : put w 11 (rv.leftWord (w 20) 3) 11 = 8*f.width := by
    change rv.leftWord (w 20) 3 = _
    rw [width]
    exact leftThree (by omega)
  have count : put w 11 (rv.leftWord (w 20) 3) 24 = f.length*scale f := n
  have output := code.output rv w
  dsimp only at output
  rw [limit, count] at output
  by_cases tooWide : 8*f.width < f.length*scale f
  · rw [if_pos tooWide] at output
    rw [if_pos (show f.length*scale f > 8*f.width from tooWide)]
    exact live.toFrame.answer layout image (hit.then_tail image (by decide) output) status
  rw [if_neg tooWide] at output
  rw [if_neg (show ¬ f.length*scale f > 8*f.width from tooWide)]
  have next := hit.then_tail image (by decide) output
  have pad : padding rv t 20 = f.width - VM.units (f.length*scale f) := by
    have eq (op : Alu) : padding op t 20 = op.minus (t 19) (op.right (op.plus (t 24) 7) 3) := rfl
    rw [eq, show t 19 = f.width from amount, show t 24 = f.length*scale f from count]
    exact padAmount (Nat.le_of_not_gt tooWide) max
  have final : Active domain v (padding rv t) pc m := by
    unfold padding
    iterate 3 refine Active.put ?_ _ _ (by decide)
    exact live
  exact ⟨fuel+2+3, padding rv t, final, bytes, amount, pad, length, start, x, n,
    next.then_tail image (by decide) (code.pad rv t)⟩

theorem run (code : RangeCode (loadLinked text 0) slice)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+157) w m) (active : Active domain v w pc m)
    (width : w 20 = f.width) (length : w 18 = f.length) (start : w 21 = pos)
    (bytes : w 22 = f.bytes.toNat) (amount : w 19 = f.width) (status : w 10 = 1)
    (sizeSlot : readLE m 8 (base v+264) = size)
    (small : size ≤ 520) (bound : pos+f.length < 2^16)
    (_positive : 0 < f.width) (max : f.width ≤ 255) :
    if pos*scale f + f.length*scale f > 8*size ∨ f.length*scale f > 8*f.width then
      PolicyOp.Answer text domain s v pc m false
    else ∃ n t, Active domain v t pc m ∧ t 22 = f.bytes.toNat ∧ t 19 = f.width ∧
      t 20 = f.width - VM.units (f.length*scale f) ∧ t 18 = f.length ∧ t 21 = pos ∧
      t 23 = pos*scale f ∧ t 24 = f.length*scale f ∧
      Link.AtPC text domain s n (slice+172) t m := by
  let r := bitRange rv w size
  have held : Active domain v r pc m := by
    unfold r bitRange
    iterate 8 refine Active.put ?_ _ _ (by decide)
    exact active
  have check := code.source w
  rw [status, if_neg (by decide)] at check
  obtain ⟨x, n, input, sum⟩ := bits length start bytes small bound
  have step : Link.AtPC text domain s (fuel+1+9)
      (if 8*size < pos*scale f + f.length*scale f then slice+141 else slice+167) r m := by
    have := active.stack.top
    have := active.stack.fits 2
    apply (hit.then_tail image (by decide) check).then_segment image (by decide)
    rw [code.input, active.sp,
      show rv.plus (base v) 264 = base v+264 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega))
      sizeSlot ?_
    dsimp only
    rw [input, sum]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases outside : 8*size < pos*scale f + f.length*scale f
  · rw [if_pos outside] at step
    rw [if_pos (Or.inl outside)]
    exact held.toFrame.answer layout image step rfl
  rw [if_neg outside] at step
  simp only [show (pos*scale f + f.length*scale f > 8*size ∨ f.length*scale f > 8*f.width) ↔
    f.length*scale f > 8*f.width from or_iff_right outside]
  exact outputCheck code layout image step held width length start bytes amount rfl x n max

end RangeCode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
