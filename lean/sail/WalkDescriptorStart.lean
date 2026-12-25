import WalkDescriptorAdvance

/-! Recover the total count in s3 after the leading descriptor. A single
  routine skips the second loop without initializing any loop pointers. -/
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
variable {answer : Option (ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}
variable {caller : Registers} {total : Nat}

private theorem unpackFacts (op : Alu) (w : Registers) :
    FieldSaved w (unpackCount op w) ∧
      unpackCount op w 19 = op.right (op.left (w 18) 32) 32 := by
  refine ⟨?_, rfl⟩
  unfold unpackCount
  iterate 3 refine FieldSaved.write ?_ _ _ (by decide)
  exact FieldSaved.refl _

private theorem startFacts (op : Alu) (w : Registers) :
    let t := startFields op w
    FieldSaved w t ∧ t 18 = op.plus (w 19) (2^64-1) ∧ t 19 = w 19 ∧
      t 21 = op.plus (w 2) 82 ∧ t 22 = op.plus 0 15 ∧
      t 23 = op.plus 32768 (2^64-1) ∧ t 24 = op.plus 0 (2^64-1) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold startFields
  iterate 6 refine FieldSaved.write ?_ _ _ (by decide)
  exact FieldSaved.refl _

theorem DescriptorLoop.enter (code : DescriptorLoop (loadLinked text 0) site)
    (image : Link.Image text) (bounds : FieldBounds domain v origin len)
    (p : Position v w true 0) (totalReg : w 19 = n+1) (small : n+1 ≤ 255)
    (hit : Link.AtPC text domain s fuel (site+62) w m) :
    ∃ t, Link.AtPC text domain s (fuel+7) (site+75) t m ∧
      FieldSaved w t ∧ FieldIndex v t 1 n (n+1) := by
  obtain ⟨same, left, held, slot, limit, full, ones⟩ := startFacts rv w
  rw [totalReg, show rv.plus (n+1) (2^64-1) = n by
      change (n+1+(2^64-1)) % 2^64 = n
      omega] at left
  have := bounds.room
  rw [p.sp, show rv.plus (v 2) 82 = v 2+82 from Nat.mod_eq_of_lt (by omega)] at slot
  refine ⟨_, hit.then_tail image (by decide) (code.start rv w), same,
    held.trans totalReg, ?_⟩
  intro _
  refine ⟨⟨(same 2 rfl (by decide)).trans p.sp, ?_, by decide, by simp, ?_⟩, left⟩
  · rw [same 20 rfl (by decide)]
    exact p.wordSlot
  exact fun _ => ⟨slot, limit, full, ones⟩

theorem DescriptorLoop.startTail (code : DescriptorLoop (loadLinked text 0) site)
    (image : Link.Image text) (bounds : FieldBounds domain v origin len)
    (p : Position v w true 0) (count : w 18 = n+1) (test : w 21 = n+1)
    (small : n+1 ≤ 255) (hit : Link.AtPC text domain s fuel (site-70) w m) :
    ∃ steps t, Link.AtPC text domain s steps (fieldPC site n) t m ∧
      FieldSaved w t ∧ FieldIndex v t 1 n (n+1) := by
  obtain ⟨same, totalReg⟩ := unpackFacts rv w
  have recover : rv.right (rv.left (n+1) 32) 32 = n+1 := by
    change (((n+1) <<< 32) % 2^64) >>> 32 = _
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [count, recover] at totalReg
  have branch := code.count rv w
  dsimp only at branch
  rw [test, show rv.plus 0 1 = 1 by decide] at branch
  by_cases empty : n = 0
  · rw [if_neg (by omega)] at branch
    rw [fieldPC, if_pos empty]
    exact ⟨_, _, hit.then_tail image (by decide) branch, same, totalReg,
      fun more => (more empty).elim⟩
  rw [if_pos (by omega)] at branch
  have first : Position v (unpackCount rv w) true 0 :=
    ⟨(same 2 rfl (by decide)).trans p.sp,
      by rw [same 20 rfl (by decide)]; exact p.wordSlot, p.small, p.zero, by simp⟩
  obtain ⟨_, done, keep, index⟩ := code.enter image bounds first totalReg small
    (hit.then_tail image (by decide) branch)
  rw [fieldPC, if_neg empty]
  exact ⟨_, _, done, same.trans keep, index⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
