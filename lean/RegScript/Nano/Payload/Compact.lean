import RegScript.Nano.Control.ControlBranch

namespace RegScript.NanoBase.CompactSelect
open UlebSelect

/-- The CompactSize reader needs at most its tag and eight data bytes,
regardless of the length of the remaining witness or bytecode. -/
theorem prefixWidth (pins : BytePins n) (available cap : Nat) (hit : Nat → Nat → Body n) (large : Nat → Body n) :
    body pins (min available 9) cap hit large=body pins available cap hit large := by
  unfold body
  by_cases empty : available=0
  · simp [empty]
  · rw [if_neg (by omega),if_neg empty]
    apply congrArg (select (byteBits (pins 0)) 0)
    funext tag
    by_cases small : tag<253
    · simp only [if_pos small]
    · simp only [if_neg small]
      split <;> rename_i guard_
      · rw [if_pos (by omega)]
      · rw [if_neg (by
          intro enough
          apply guard_
          apply Nat.le_min.mpr
          constructor
          · exact enough
          · change 1+(if tag=253 then (2,253) else if tag=254 then (4,65536) else (8,4294967296) : Nat × Nat).1≤9
            split <;> first | decide | split <;> decide)]


end RegScript.NanoBase.CompactSelect

namespace RegScript.NanoBase.ControlBranch

theorem compactBytes (pins : UlebSelect.BytePins n) (bs : Bytes) (cap : Nat) (hit : Nat → Nat → Plan n) (large : Nat → Plan n)
    (f : Frame n) (input : UlebSelect.Encoded pins f bs) :
    eval (.compact pins bs.length cap hit large) f=(VM.readCompact bs).bind fun q =>
      let used := bs.length-q.2.length
      if cap<q.1 then eval (large used) f else eval (hit q.1 used) f := by
  rw [←correct,lower,CompactSelect.prefixWidth,CompactSelect.body_eq _ _ _ _ _ _ input]
  cases VM.readCompact bs with
  | none => rfl
  | some q => simp only [Option.bind_some];split <;> apply correct

end RegScript.NanoBase.ControlBranch
