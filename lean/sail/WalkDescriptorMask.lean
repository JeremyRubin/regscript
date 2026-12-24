import WalkDescriptorJoin

/-! Match the release predicate for an explicit return mask. A contiguous
  prefix is redundant except for the mask with all fifteen bits set. -/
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

abbrev validMask (n : Nat) := n < 32768 ∧ (n = 32767 ∨ n &&& (n+1) ≠ 0)

private theorem testedFacts (op : Alu) (w : Registers) :
    Restores w (testedMask op w) ∧ testedMask op w 10 = w 10 ∧
      testedMask op w 11 = op.mask (op.plus (w 10) 1) (w 10) := by
  refine ⟨?_, rfl, rfl⟩
  intro k ne quiet
  have free : k ≠ 11 := by simp [volatile] at quiet; omega
  simp only [testedMask, put, free, ↓reduceIte]

theorem MaskCode.canonical (code : MaskCode (loadLinked text 0) site)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (maskTestPC site first) w m)
    (value : w 10 = n) (small : n < 32768) (partialMask : n ≠ 32767) :
    ∃ steps t, Link.AtPC text domain s steps
        (if validMask n then maskPC site first else site+135) t m ∧
      Restores w t ∧ t 10 = n := by
  obtain ⟨same, keep, test⟩ := testedFacts rv w
  have next : rv.plus n 1 = n+1 := Nat.mod_eq_of_lt (by omega)
  rw [value, next, show rv.mask (n+1) n = n &&& (n+1) from Nat.and_comm _ _] at test
  have branch := code.test first rv w
  dsimp only at branch
  rw [test] at branch
  by_cases ok : n &&& (n+1) ≠ 0
  · rw [if_pos ok] at branch
    rw [if_pos (show validMask n from ⟨small, .inr ok⟩)]
    exact ⟨_, _, hit.then_tail image (by decide) branch, same, keep.trans value⟩
  rw [if_neg ok] at branch
  rw [if_neg (show ¬ validMask n from fun h => ok (h.2.resolve_left partialMask))]
  have step := hit.then_tail image (by decide) branch
  cases first
  · exact ⟨_, _, step, same, keep.trans value⟩
  exact ⟨_, _, step.then_tail image (by decide) (code.fail _), same, keep.trans value⟩

theorem MaskCode.validate (code : MaskCode (loadLinked text 0) site)
    (image : Link.Image text) (bounds : FieldBounds domain v origin len) (p : Position v w first i)
    (hit : Link.AtPC text domain s fuel (FieldPart.high.resume site first) w m)
    (high : readLE m 1 (v 2+8) = hi.val) (low : readLE m 1 (v 2+10088) = lo.val) :
    let n := lo.val+256*hi.val
    ∃ steps t, Link.AtPC text domain s steps
        (if validMask n then maskPC site first else site+135) t m ∧
      Restores w t ∧ (validMask n → t 10 = n) := by
  intro n
  obtain ⟨_, ready, same, byte⟩ := code.loadHigh image bounds p hit high
  by_cases large : 128 ≤ hi.val
  · rw [if_pos large] at ready
    have reject : ¬ validMask n := fun h => by have := h.1; unfold n at *; omega
    rw [if_neg reject]
    exact ⟨_, _, ready, same, fun h => (reject h).elim⟩
  rw [if_neg large] at ready
  have limit : n < 32768 := by unfold n; omega
  obtain ⟨_, _, joined, kept, mask⟩ :=
    code.combine image bounds (p.after same) ready (byte (by omega)) low
  by_cases full : n = 32767
  · rw [if_pos full] at joined
    rw [if_pos (show validMask n from ⟨limit, .inl full⟩)]
    exact ⟨_, _, joined, composeSaved same kept, fun _ => mask⟩
  rw [if_neg full] at joined
  obtain ⟨_, _, done, saved, result⟩ := code.canonical image joined mask limit full
  exact ⟨_, _, done, composeSaved (composeSaved same kept) saved, fun _ => result⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
