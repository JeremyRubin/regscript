import RegScript.ReleaseConstantFields
import RegScript.CSourcePolicyRead

namespace RegScript.CSource.ConstantFields
open Wire PolicyRead

def scan (memory : List UInt8) (r : Reader) : Option Frame := do
  let (tag,afterTag) ← Reader.byte? memory r
  if tag = 255 then
    let (id,next) ← compact? memory afterTag
    if id > ReleaseConstantFields.lastID then return .success
    return .op [255,id.toUInt8] (next.unread memory)
  let (n,_) ← compact? memory r
  let width := compactWidth n + n
  let next ← Reader.take? width r
  return .op ((r.unread memory).take width) (next.unread memory)

theorem scan_eq {memory : List UInt8} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax) :
    scan memory r = ReleaseConstantFields.frame (r.unread memory) := by
  rw [scan,byte_step live,compact_step live]
  cases wire : r.unread memory with
  | nil => rfl
  | cons tag tail =>
    simp only [ReleaseConstantFields.frame,List.head?_cons,Option.map_some,Option.bind_eq_bind,Option.bind_some]
    by_cases escape : tag = 255
    · have one := Reader.skip_live live (n := 1) (by rw [← Reader.unread_length live,wire]; simp)
      have rest : (r.skip 1).unread memory = tail := by rw [Reader.unread_skip,wire]; rfl
      simp only [escape,if_true,compact_step one,rest]
      cases parsed : VM.readCompact tail with
      | none => rfl
      | some p =>
        obtain ⟨id,suffix⟩ := p
        obtain ⟨pre,width,eq⟩ := compact_prefix _ _ _ parsed
        simp [Reader.unread_skip,wire,eq,← width]
    · simp only [escape,if_false]
      cases parsed : VM.readCompact (tag::tail) with
      | none => rfl
      | some p =>
        obtain ⟨n,suffix⟩ := p
        have len := Reader.unread_length live
        rw [wire] at len
        simp only [Option.map_some,Option.bind_some,Reader.take?,Reader.take_eq,← len,
          fixed,span,List.length_take,show ∀ a b : Nat, (min a b = a) ↔ a ≤ b by intros; omega]
        split <;> simp [Reader.unread_skip,wire]

end RegScript.CSource.ConstantFields
