import RegScript.FrameGeometry

namespace RegScript.ReleaseReductionFields
open Wire

/-- Only the mode bits reserve encodings. The reader must have consumed
both operands and the flags byte before it can report a marker. -/
def frame : Bytes → Option Frame
  | x::y::flags::rest =>
    if flags.toNat / 8 % 16 < 6 then some (.op [x,y,flags] rest) else some .success
  | _ => none

theorem scanned {wire : Bytes} {f : Frame} (hit : frame wire = some f) :
    f = .success ∨ ∃ args rest, f = .op args rest ∧ wire = args ++ rest ∧ args.length = 3 := by
  unfold frame at hit
  split at hit
  · rename_i x y flags rest
    split at hit <;> cases hit
    · exact .inr ⟨[x,y,flags],rest,rfl,rfl,rfl⟩
    · exact .inl rfl
  · contradiction

theorem partitions {wire : Bytes} {f : Frame} (hit : frame wire = some f) : f.partitions wire := by
  rcases scanned hit with rfl | ⟨_,_,rfl,eq,_⟩
  · trivial
  · exact eq

theorem width {wire args rest : Bytes} (hit : frame wire = some (.op args rest)) : args.length = 3 := by
  rcases scanned hit with bad | ⟨_,_,eq,_,size⟩
  · contradiction
  · cases eq;exact size

#guard (frame [0x80,0xf0]).isNone
#guard match frame [0xff,0xff,0xaf,0x80] with | some (.op _ [0x80]) => true | _ => false
#guard match frame [0,0,0x30] with | some .success => true | _ => false
#guard match frame [0,0,0xff] with | some .success => true | _ => false

end RegScript.ReleaseReductionFields
