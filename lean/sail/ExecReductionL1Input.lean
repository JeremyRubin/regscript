import ExecReductionLoopDistance
import ExecReductionLoopBody

/-! The L1 right cursor advances by sixteen for an array and by
    zero for a pivot. In either case it supplies the next group
    or the exact prefix needed for the last iteration. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Input (domain : Nat → Prop) (m : RAM) (ptr stride : Nat) (ys : List UInt8) :=
  (stride = 16 ∧ SourceOp.Borrow domain m ptr ys) ∨
  (stride = 0 ∧ ∃ b : UInt8, ys = List.replicate ys.length b ∧
    SourceOp.Borrow domain m ptr (List.replicate 16 b))

variable {domain : Nat → Prop} {m : RAM} {p stride : Nat} {ys : List UInt8}

theorem Input.room (input : Input domain m p stride ys) :
    p + min 16 ys.length < 2^64 := by
  rcases input with ⟨_, value⟩ | ⟨_, _, _, value⟩
  · have := value.room; omega
  have := value.room
  rw [List.length_replicate] at this
  omega

theorem Input.short (input : Input domain m p stride ys) (small : ys.length < 16) :
    SourceOp.Borrow domain m p ys := by
  rcases input with ⟨_, value⟩ | ⟨_, b, eq, value⟩
  · exact value
  have prefixBytes := value.take ys.length
  rw [List.take_replicate, Nat.min_eq_left (by omega), ← eq] at prefixBytes
  exact prefixBytes

theorem Input.split (input : Input domain m p stride ys) (enough : 16 ≤ ys.length) :
    SourceOp.Borrow domain m p (ys.take 16) ∧
    Input domain m (p+stride) stride (ys.drop 16) ∧ p+stride < 2^64 := by
  rcases input with ⟨rfl, value⟩ | ⟨rfl, b, eq, value⟩
  · have := value.room
    exact ⟨value.take 16, .inl ⟨rfl, value.drop enough⟩, by omega⟩
  have := value.room
  rw [List.length_replicate] at this
  rw [eq, List.take_replicate, Nat.min_eq_left enough, List.drop_replicate]
  exact ⟨value, .inr ⟨rfl, b, by rw [List.length_replicate], value⟩, by omega⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
