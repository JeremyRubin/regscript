import RegScript.ReleaseEqualFields
import RegScript.CSourcePolicyRead

namespace RegScript.CSource.EqualFields
open Wire PolicyRead

private def literal (pre : Bytes) (n : Nat) (mem : Bytes) (r : Reader) : Option Frame := do
  let next ← Reader.take? n r
  return .op (pre ++ (r.unread mem).take n) (next.unread mem)

def scan (h : UInt8) (mem : Bytes) (r : Reader) : Option Frame := do
  if h = 0xcf then return .success
  let (tag,afterTag) ← Reader.byte? mem r
  if tag.toNat < 128 then return .op [tag] (afterTag.unread mem)
  if tag = 255 then
    let (n,afterLength) ← Reader.byte? mem afterTag
    if n.toNat < 127 then none else literal [255,n] n.toNat mem afterLength
  else literal [tag] (tag.toNat - 128) mem afterTag

private theorem literal_eq (pre : Bytes) (n : Nat) {mem : Bytes} {sizeMax : Nat} {r : Reader}
    (live : r.Live mem sizeMax) :
    literal pre n mem r = (do
      let (v,rest) ← span n (r.unread mem)
      return .op (pre ++ v) rest) := by
  simp only [literal,Reader.take?,Reader.take_eq,← Reader.unread_length live,
    span,List.length_take,show ∀ a b : Nat, (min a b = a) ↔ a ≤ b by intros; omega]
  split <;> simp [Reader.unread_skip]

theorem scan_eq (h : UInt8) {mem : Bytes} {sizeMax : Nat} {r : Reader}
    (live : r.Live mem sizeMax) :
    scan h mem r = ReleaseEqualFields.frame h (r.unread mem) := by
  unfold scan ReleaseEqualFields.frame
  rw [byte_step live]
  by_cases reserved : h = 0xcf
  · simp [reserved]
  simp only [reserved,if_false]
  cases wire : r.unread mem with
  | nil => rfl
  | cons tag tail =>
    have one := Reader.skip_live live (n := 1) (by rw [← Reader.unread_length live,wire]; simp)
    have rest : (r.skip 1).unread mem = tail := by rw [Reader.unread_skip,wire]; rfl
    simp only [List.head?_cons,Option.map_some,Option.bind_eq_bind,Option.bind_some,rest]
    by_cases scalar : tag.toNat < 128
    · simp [scalar]
    simp only [scalar,if_false]
    by_cases escape : tag = 255
    · simp only [escape,if_true,byte_step one,rest]
      cases tail with
      | nil => rfl
      | cons n xs =>
        have two := Reader.skip_live one (n := 1) (by rw [← Reader.unread_length one,rest]; simp)
        have suffix : ((r.skip 1).skip 1).unread mem = xs := by rw [Reader.unread_skip,rest]; rfl
        simp only [List.head?_cons,Option.map_some,Option.bind_some,literal_eq _ _ two,suffix]
        rfl
    · simp only [escape,if_false,literal_eq _ _ one,rest]
      rfl

end RegScript.CSource.EqualFields
