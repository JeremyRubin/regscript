import RegScript.BankPlan
import SourceBankMemory

/-! Every slot of an admitted bank lies inside the allocated
  area. The descriptor's stride accounts for both length bytes of
  variable values. An implicit bank starts empty. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseDirectory (Bank Plan)

variable {b : Bank} {banks : List Bank} {start size index storage : Nat}

structure Placement (b : Bank) (size : Nat) : Prop where
  capacity : 0 < b.capacity
  width : 0 < b.width
  stride : b.stride = b.width ∨ b.stride = b.width+2
  extent : b.offset+b.capacity*b.stride ≤ size
  limit : size ≤ 520000

private theorem planBounds (plan : Plan start banks size) : start ≤ size ∧ size ≤ 520000 := by
  induction banks generalizing start with
  | nil => exact ⟨Nat.le_of_eq plan.1, plan.2⟩
  | cons b banks ih =>
    obtain ⟨lo, hi⟩ := ih plan.2.2
    unfold ReleaseDirectory.Bank.endOffset at lo
    exact ⟨by rw [← plan.1]; omega, hi⟩

theorem Placement.declared (plan : Plan start banks size) (member : b ∈ banks) :
    Placement b size := by
  induction banks generalizing start with
  | nil => simp at member
  | cons a banks ih =>
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨positive, _, cap, stride, _⟩ := plan.2.1
      obtain ⟨endPos, limit⟩ := planBounds plan.2.2
      rw [ReleaseDirectory.Bank.endOffset, Nat.mul_comm] at endPos
      refine ⟨cap, positive, ?_, endPos, limit⟩
      simp only [ReleaseDirectory.Bank.shape, BankStorage.Shape.stride] at stride
      cases flag : b.variable <;> simp [flag] at stride <;> omega
    exact ih plan.2.2 later

theorem Placement.defaultBank : Placement ⟨0,1000,520,520,0⟩ 520000 :=
  ⟨by decide, by decide, .inl rfl, by decide, by decide⟩

theorem Placement.positive (placed : Placement b size) : 0 < b.stride := by
  have := placed.width
  have := placed.stride
  omega

theorem Placement.count (placed : Placement b size) : b.count ≤ b.capacity := by
  unfold ReleaseDirectory.Bank.count
  split
  · exact Nat.le_refl _
  exact Nat.le_of_lt placed.capacity

theorem Placement.slot (placed : Placement b size) (valid : index < b.capacity) :
    storage ≤ slotPtr storage b index ∧ slotPtr storage b index + b.stride ≤ storage+size := by
  have bound := Nat.mul_le_mul_right b.stride (show index+1 ≤ b.capacity from valid)
  rw [Nat.succ_mul] at bound
  have := placed.extent
  unfold slotPtr
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
