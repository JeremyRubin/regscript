import RegScript.ReleaseReductionFields
import RegScript.CSourcePolicyRead

namespace RegScript.CSource.ReductionFields
open Wire PolicyRead

def scan (mem : Bytes) (r : Reader) : Option Frame := do
  let operands ← Reader.take? 2 r
  let (flags,next) ← Reader.byte? mem operands
  if (flags >>> 3 &&& 15) < 6 then
    return .op ((r.unread mem).take 3) (next.unread mem)
  return .success

private theorem mode (flags : UInt8) :
    (flags >>> 3 &&& 15) < 6 ↔ flags.toNat / 8 % 16 < 6 := by
  have all : ∀ b : Fin 256, (UInt8.ofFin b >>> 3 &&& 15) < 6 ↔ b.val / 8 % 16 < 6 := by
    decide +kernel
  exact all flags.toFin

theorem scan_eq {mem : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live mem sizeMax) :
    scan mem r = ReleaseReductionFields.frame (r.unread mem) := by
  simp only [scan,Reader.take?,Reader.take_eq]
  by_cases room : 2 ≤ r.len - r.pos
  · have step := Reader.skip_live live room
    simp only [room,if_true,bind,Option.bind_some,byte_step step,Reader.unread_skip]
    rw [← Reader.unread_length live] at room
    generalize h : r.unread mem = bs at *
    match bs with
    | [] | [_] => simp at room
    | [_,_] => rfl
    | _::_::flags::_ =>
      simp only [List.drop_succ_cons,List.drop_zero,List.head?_cons,Option.map_some,Option.bind_some,
        ReleaseReductionFields.frame,mode,Reader.unread_skip,h]
      split <;> rfl
  · rw [← Reader.unread_length live] at room
    simp only [← Reader.unread_length live,room,if_false,bind]
    generalize h : r.unread mem = bs at *
    match bs with
    | [] | [_] => rfl
    | _::_::_ => simp at room

end RegScript.CSource.ReductionFields
