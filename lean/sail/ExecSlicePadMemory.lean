import ExecSlicePadCode
import ExecSliceProgram

/-! The cleared prefix and the copied suffix occupy adjacent regions
  of the slice scratch area. The input span is borrowed before memcpy. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {v w t : Registers} {pc p pad : Nat}
  {m a : RAM} {xs : Bytes}

theorem Active.host (active : Active domain v w pc m) (regs : Restores w t)
    (same : ∀ i, base v+272 ≤ i → i < v 2 → a i = m i) : Active domain v t pc a := by
  apply (active.put 1 (t 1) (by decide)).keep _ same
  intro i quiet
  by_cases eq : i = 1
  · subst i; rfl
  exact (regs i eq quiet).trans (if_neg eq).symm

theorem Stack.zeroPrefix (stack : Stack domain v pc) (bound : pad ≤ 255) :
    SourceOp.Borrow domain (Link.fillBytes m (base v) 0 pad) (base v)
      (List.replicate pad 0) := by
  have := stack.top
  have := stack.fits 2
  refine ⟨by rw [List.length_replicate]; omega, ?_, ?_⟩
  · rw [List.length_replicate]
    exact fun i lo hi => stack.scratch i lo (by omega)
  intro i b found
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp found
  rw [List.length_replicate] at inside
  rw [readLE, Link.fillBytes, if_pos (by omega), List.getElem_replicate]
  rfl

theorem Stack.copied (stack : Stack domain v pc)
    (zeros : SourceOp.Borrow domain m (base v) (List.replicate pad 0))
    (input : SourceOp.Borrow domain m p xs) (bound : pad+xs.length ≤ 255) :
    SourceOp.Borrow domain (Link.moveBytes m (base v+pad) p xs.length)
      (base v) (List.replicate pad 0 ++ xs) := by
  have := stack.top
  have := stack.fits 2
  refine ⟨by rw [List.length_append, List.length_replicate]; omega, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate]
    exact fun i lo hi => stack.scratch i lo (by omega)
  intro i b found
  by_cases inside : i < pad
  · rw [List.getElem?_append_left (by rw [List.length_replicate]; exact inside)] at found
    rw [readLE, Link.moveBytes, if_neg (by omega)]
    exact zeros.bytes _ _ found
  rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),
    List.length_replicate] at found
  have live := (List.getElem?_eq_some_iff.mp found).choose
  rw [show base v + i = base v+pad+(i-pad) by omega, readLE, Link.moveBytes.read _ live]
  exact input.bytes _ _ found

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
