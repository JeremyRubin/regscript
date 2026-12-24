import RegScript.FrameGeometry

namespace RegScript.Wire
open CPolicyFrame

theorem smallCompact (xs tail : Bytes) (n : Nat) (short : n<253) (read : VM.readCompact xs=some (n,tail)) :
    xs=n.toUInt8::tail := by
  cases xs with
  | nil => contradiction
  | cons b bs =>
    have shape := (Wire.CPolicyFrame.prefix_width b bs tail n read).1
    rw [Wire.compactWidth,if_pos short] at shape
    by_cases low : b<253
    · simp [VM.readCompact,low] at read
      obtain ⟨rfl,rfl⟩ := read
      simp
    · have long : (fieldWidth b).toNat≠0 := by
        unfold fieldWidth;rw [if_neg low];split <;> first | decide | split <;> decide
      omega

end RegScript.Wire
