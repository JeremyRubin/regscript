import RegScript.FrameGeometry

namespace RegScript.ReleaseEqualFields
open Wire

inductive Right where
  | selected (tag : UInt8) (scalar : tag.toNat < 128)
  | literal (n : UInt8) (bytes : Bytes) (width : bytes.length = n.toNat)

def Right.wire : Right → Bytes
  | .selected s _ => [s]
  | .literal n bytes _ =>
    if n.toNat < 127 then (128 + n.toNat).toUInt8 :: bytes else 255 :: n :: bytes

def frame (header : UInt8) (wire : Bytes) : Option Frame := do
  if header = 0xcf then return .success
  let tag :: tail := wire | none
  if tag.toNat < 128 then return .op [tag] tail
  if tag = 255 then
    let n :: rest := tail | none
    if n.toNat < 127 then none else
      let (v, suffix) ← span n.toNat rest
      return .op (255 :: n :: v) suffix
  else
    let (v, suffix) ← span (tag.toNat - 128) tail
    return .op (tag :: v) suffix

theorem roundtrip (h : UInt8) (assigned : h ≠ 0xcf) (rhs : Right) (rest : Bytes) :
    frame h (rhs.wire ++ rest) = some (.op rhs.wire rest) := by
  cases rhs with
  | selected s small => simp [Right.wire,frame,assigned,small]
  | literal n v width =>
    by_cases short : n.toNat < 127
    · have cast : (128 + n.toNat).toUInt8.toNat = 128 + n.toNat :=
        UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
      have a : ¬ (128 + n.toNat).toUInt8.toNat < 128 := by omega
      have b : (128 + n.toNat).toUInt8 ≠ 255 := by intro eq; rw [eq] at cast; simp at cast; omega
      have c : (128 + n.toNat).toUInt8.toNat - 128 = n.toNat := by omega
      simp only [Right.wire,short,if_true,List.cons_append,frame,assigned,if_false,a,b,c,
        span_append v rest _ width]
      rfl
    · simp [Right.wire,short,frame,assigned,span_append v rest _ width]

theorem scanned {h : UInt8} {wire : Bytes} {f : Frame} (hit : frame h wire = some f) :
    f = .success ∨ ∃ rhs : Right, ∃ rest, f = .op rhs.wire rest ∧ wire = rhs.wire ++ rest := by
  by_cases reserved : h = 0xcf
  · simp [frame,reserved] at hit
    exact .inl hit.symm
  right
  cases wire with
  | nil => simp [frame,reserved] at hit
  | cons tag tail =>
    by_cases sel : tag.toNat < 128
    · simp [frame,reserved,sel] at hit
      exact ⟨.selected tag sel,tail,hit.symm,rfl⟩
    by_cases escape : tag = 255
    · subst tag
      cases tail with
      | nil => simp [frame,reserved] at hit
      | cons n rest =>
        simp [frame,reserved,Option.bind_eq_some_iff,span] at hit
        obtain ⟨large,_,_,⟨width,rfl,rfl⟩,rfl⟩ := hit
        refine ⟨.literal n (rest.take n.toNat) (by simp [width]),rest.drop n.toNat,?_,?_⟩ <;>
          simp [Right.wire,Nat.not_lt.mpr large]
    · simp [frame,reserved,sel,escape,Option.bind_eq_some_iff,span] at hit
      obtain ⟨_,_,⟨width,rfl,rfl⟩,rfl⟩ := hit
      have limit : tag.toNat < 256 := tag.toBitVec.isLt
      let n := (tag.toNat - 128).toUInt8
      have len : n.toNat = tag.toNat - 128 := UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
      have bound : tag.toNat < 255 := by
        have ne : tag.toNat ≠ 255 := fun eq => escape (by apply UInt8.toNat_inj.mp; exact eq)
        omega
      have short : n.toNat < 127 := by omega
      have code : (128 + n.toNat).toUInt8 = tag := by
        rw [show 128 + n.toNat = tag.toNat by omega]
        simp
      refine ⟨.literal n (tail.take (tag.toNat - 128)) (by simp [len,width]),tail.drop (tag.toNat - 128),?_,?_⟩ <;>
        simp [Right.wire,short,code]

theorem partitions {h : UInt8} {wire : Bytes} {f : Frame} (hit : frame h wire = some f) :
    f.partitions wire := by
  rcases scanned hit with rfl | ⟨_,_,rfl,eq⟩
  · trivial
  · exact eq

example : frame 0xcf [] = some .success := by simp [frame]
example : frame 0xc0 [128,255] = some (.op [128] [255]) := by simp [frame,span]
example : frame 0xce (255 :: 126 :: List.replicate 126 0) = none := by simp [frame]
example : frame 0xce (255 :: 127 :: List.replicate 126 0) = none := by simp [frame,span]
example : frame 0xce [129] = none := by simp [frame,span]

end RegScript.ReleaseEqualFields
