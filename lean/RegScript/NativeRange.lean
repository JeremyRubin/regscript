import RegScript.Model

namespace RegScript.Native

def rangeBytes (wire : Bytes) (pc limit : Nat) := (wire.drop pc).take (limit - pc)

theorem rangeBytes_split (wire : Bytes) (pc limit : Nat) (a b : Bytes)
    (hpc : pc ≤ limit) (limitBound : limit ≤ wire.length) (h : rangeBytes wire pc limit = a ++ b) :
    rangeBytes wire pc (pc + a.length) = a ∧ rangeBytes wire (pc + a.length) limit = b ∧
    pc + a.length ≤ limit := by
  have lens := congrArg List.length h
  simp [rangeBytes, Nat.min_eq_left (show limit - pc ≤ wire.length - pc by omega)] at lens
  have hab : a.length ≤ limit - pc := by omega
  have left := congrArg (List.take a.length) h
  have right := congrArg (List.drop a.length) h
  simp [rangeBytes, List.take_take, Nat.min_eq_left hab] at left
  simp [rangeBytes, List.drop_take, List.drop_drop] at right
  exact ⟨by simpa [rangeBytes] using left, by simpa [rangeBytes, Nat.sub_sub] using right, by omega⟩

end RegScript.Native
