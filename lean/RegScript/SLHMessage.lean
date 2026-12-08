import RegScript.SLHSpec

namespace RegScript.SLH128s

/-- A collision in one of the two SHA-256 computations that form H_msg for
this witness. The outer MGF1 block retains its first 30 bytes. -/
def MessageHashCollision (seed header r a b : Bytes) : Prop :=
  let inputA := r ++ header ++ a
  let inputB := r ++ header ++ b
  let innerA := Hash.sha256 inputA
  let innerB := Hash.sha256 inputB
  let blockA := r ++ seed ++ innerA ++ [0,0,0,0]
  let blockB := r ++ seed ++ innerB ++ [0,0,0,0]
  (inputA ≠ inputB ∧ innerA = innerB) ∨
    (blockA ≠ blockB ∧ (Hash.sha256 blockA).take 30 = (Hash.sha256 blockB).take 30)

/-- For the same witness, two distinct messages producing the very same
30-byte H_msg exhibit a collision on explicitly identified hash inputs. -/
theorem messageDigest_binding (seed header r a b : Bytes)
    (h : messageDigest seed header r a = messageDigest seed header r b) :
    a = b ∨ MessageHashCollision seed header r a b := by
  by_cases same : a = b
  · exact Or.inl same
  right
  by_cases inner : Hash.sha256 (r ++ header ++ a) = Hash.sha256 (r ++ header ++ b)
  · exact Or.inl ⟨fun e => same (List.append_cancel_left e), inner⟩
  · exact Or.inr ⟨fun e => inner (List.append_cancel_left (List.append_cancel_right e)), h⟩

end RegScript.SLH128s
