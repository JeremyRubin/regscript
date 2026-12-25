import WalkDescriptorMaskCode

/-! Compare the signed-byte rejection and the little-endian OR sequence
  with the parser's upper bound and arithmetic mask. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel dest pc reader slot i j n value size : Nat}
  {xs ys tail : ReleaseDirectory.Wire} {b : Compute.Byte}
  {result : Option (Nat × ReleaseDirectory.Wire)} {word byte addr : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory}
  {field : ReleaseDirectory.Descriptor} {fields : List ReleaseDirectory.Descriptor}
variable {first : Bool} {part : FieldPart}
variable {lo hi : Compute.Byte}

private theorem highSign (b : Compute.Byte) :
    rv.signedKey (rv.signed 8 b.val) < rv.signedKey 0 ↔ 128 ≤ b.val :=
  (show ∀ k : Fin 256, rv.signedKey (rv.signed 8 k.val) < rv.signedKey 0 ↔
    128 ≤ k.val by decide +kernel) b

theorem MaskCode.loadHigh (code : MaskCode (loadLinked text 0) site)
    (image : Link.Image text) (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (hit : Link.AtPC text domain s fuel (FieldPart.high.resume site first) w m)
    (loaded : readLE m 1 (v 2+8) = hi.val) :
    ∃ t, Link.AtPC text domain s (fuel+2)
        (if 128 ≤ hi.val then site+135 else maskJoinPC site first) t m ∧
      Restores w t ∧ (hi.val < 128 → t 10 = hi.val) := by
  have := bounds.room
  have slot : rv.plus (w 2) 8 = v 2+8 := by
    rw [p.sp]; exact Nat.mod_eq_of_lt (by omega)
  let t := put w 10 (rv.signed 8 hi.val)
  have value : t 10 = rv.signed 8 hi.val := rfl
  refine ⟨t, ?_, fun k _ quiet => Preserved.put_reg w 10 _ rfl k quiet,
    fun ok => value.trans (if_pos ok)⟩
  apply hit.then_segment image (by decide)
  rw [code.high, slot]
  refine Link.Reaches.load (fun k l h => bounds.stack k (by omega) (by omega)) loaded ?_
  dsimp only
  simp only [show put w 10 (rv.signed 8 hi.val) 10 = rv.signed 8 hi.val from rfl, highSign]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem maskValue (lo hi : Compute.Byte) :
    rv.join (rv.left (rv.mask hi.val 255) 8) lo.val = lo.val+256*hi.val := by
  have small : rv.mask hi.val 255 = hi.val :=
    Nat.and_two_pow_sub_one_of_lt_two_pow (n := 8) hi.isLt
  have fits : hi.val <<< 8 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  rw [small]
  change ((hi.val <<< 8) % 2^64 ||| lo.val) = _
  rw [Nat.mod_eq_of_lt fits, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) lo.isLt, Nat.shiftLeft_eq]
  omega

private theorem joinFacts (op : Alu) (first : Bool) (w : Registers) (n : Nat) :
    let t := joinedRegs op first w n
    Restores w t ∧ t 10 = op.join (op.left (op.mask (w 10) 255) 8) n ∧
      t (if first then 11 else 23) = (if first then op.plus 32768 (2^64-1) else w 23) := by
  cases first <;> refine ⟨?_, rfl, rfl⟩
  all_goals
    intro k ne quiet
    have free : k ≠ 10 ∧ k ≠ 11 := by simp [volatile] at quiet; omega
    simp only [joinedRegs, joinedMask, Bool.false_eq_true, ↓reduceIte, put, free]

theorem MaskCode.combine (code : MaskCode (loadLinked text 0) site)
    (image : Link.Image text) (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (hit : Link.AtPC text domain s fuel (maskJoinPC site first) w m)
    (high : w 10 = hi.val) (low : readLE m 1 (v 2+10088) = lo.val) :
    ∃ steps t, Link.AtPC text domain s steps
        (if lo.val+256*hi.val = 32767 then maskPC site first else maskTestPC site first) t m ∧
      Restores w t ∧ t 10 = lo.val+256*hi.val := by
  have := bounds.room
  have := p.wordSlot
  have ptr : rv.plus (w 20) 360 = v 2+10088 :=
    (Nat.mod_eq_of_lt (show w 20+360 < 2^64 by omega)).trans (by omega)
  obtain ⟨same, value, limit⟩ := joinFacts rv first w lo.val
  have ceiling : (if first then rv.plus 32768 (2^64-1) else w 23) = 32767 := by
    split
    · decide
    exact (p.later (by simp_all)).2.2.1
  rw [high, maskValue] at value
  refine ⟨fuel+(if first then 7 else 5), _, ?_, same, value⟩
  apply hit.then_segment image (by cases first <;> decide)
  rw [code.join, ptr]
  refine Link.Reaches.load (fun k l h => bounds.stack k (by omega) (by omega)) low ?_
  dsimp only
  rw [value, limit, ceiling]
  split <;> exact Link.Reaches.tail _ _ _ _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
