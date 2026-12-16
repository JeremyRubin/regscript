import RegScript.FrameGeometry

namespace RegScript.CSource.ExecuteControl
open Wire

theorem never_fixed_loop (n : Nat) (wire : Bytes) (count : UInt8) (body rest : Bytes) :
    fixed n wire ≠ some (.loop count body rest) := by
  rw [CPolicyFrame.fixed_prefix]
  split <;> simp

theorem never_policy_loop (fmt : Nat) (kind count : UInt8) (args body rest : Bytes) :
    CPolicyFrame.framed fmt kind args ≠ some (.loop count body rest) := by
  unfold CPolicyFrame.framed
  split <;> first | exact never_fixed_loop _ _ _ _ _ | skip
  · cases VM.readCompact args <;> simp [never_fixed_loop]
  · cases args with
    | nil => simp
    | cons cond sizes => simp [Option.bind_eq_some_iff]
  · cases args with
    | nil => simp
    | cons width args =>
      dsimp only
      split
      · exact never_fixed_loop _ _ _ _ _
      · cases VM.readCompact args with
        | none => simp
        | some p =>
          obtain ⟨id, tail⟩ := p
          simp only [bind, Option.bind_some]
          split <;> simp [never_fixed_loop]
  · simp

theorem loop_operands {header count : UInt8} {tail body rest : Bytes}
    (read : frame header tail = some (.loop count body rest)) : tail.head?=some count ∧ body.length < 256 := by
  rw [← CHeader.fromAction_eq] at read
  unfold CHeader.fromAction at read
  split at read
  · contradiction
  · cases read
  · exact False.elim (never_fixed_loop _ _ _ _ _ read)
  · cases tail with
    | nil => contradiction
    | cons n t =>
      cases t with
      | nil => contradiction
      | cons len bytes =>
        simp [Option.bind_eq_some_iff] at read
        obtain ⟨ys, rest', parsed, rfl, rfl, rfl⟩ := read
        refine ⟨rfl,?_⟩
        simp [span] at parsed
        rw [← parsed.2.1]
        rw [List.length_take, parsed.1]
        exact len.toNat_lt
  · cases tail with
    | nil => contradiction
    | cons k args => exact False.elim (never_policy_loop _ _ _ _ _ _ read)

theorem loop_length {header count : UInt8} {tail body rest : Bytes}
    (read : frame header tail = some (.loop count body rest)) : body.length < 256 := (loop_operands read).2

end RegScript.CSource.ExecuteControl
