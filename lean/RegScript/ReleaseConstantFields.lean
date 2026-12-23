import RegScript.CompactOperand

namespace RegScript.ReleaseConstantFields
open Wire

abbrev lastID : Nat := 6

theorem lastID_small : lastID < 253 := by decide

/-- Only the escape changes the meaning of a CompactSize field.
A literal's cell limit applies when the instruction executes. -/
def frame : Bytes → Option Frame
  | [] => none
  | b :: tail => do
    if b = 255 then
      let (id,rest) ← VM.readCompact tail
      if id > lastID then return .success
      return .op [255,id.toUInt8] rest
    let (n,_) ← VM.readCompact (b::tail)
    fixed (compactWidth n + n) (b::tail)

inductive Shape : Bytes → Prop where
  | constant (b : UInt8) (rest : Bytes) (plain : b ≠ 255) : Shape (b::rest)
  | special (id : UInt8) (valid : id.toNat ≤ lastID) : Shape [255,id]

theorem scanned {wire : Bytes} {f : Frame} (hit : frame wire = some f) :
    f = .success ∨ ∃ args rest, f = .op args rest ∧ wire = args ++ rest ∧ Shape args := by
  cases wire with
  | nil => contradiction
  | cons b tail =>
    by_cases escape : b = 255
    · subst b
      simp only [frame,if_true,bind,Option.bind] at hit
      cases parsed : VM.readCompact tail with
      | none => rw [parsed] at hit; contradiction
      | some pair =>
        obtain ⟨id,rest⟩ := pair
        rw [parsed] at hit
        by_cases marker : id > lastID
        · simp [marker] at hit; exact .inl hit.symm
        simp [marker] at hit
        subst f
        have small := Nat.lt_of_le_of_lt (Nat.le_of_not_gt marker) lastID_small
        refine .inr ⟨_,_,rfl,?_,.special _ ?_⟩
        · rw [smallCompact tail rest id small parsed]; rfl
        · simp; omega
    · simp [frame,escape,Option.bind_eq_some_iff,fixed,span] at hit
      obtain ⟨n,_,_,_,⟨_,rfl,rfl⟩,rfl⟩ := hit
      refine .inr ⟨_,_,rfl,(List.take_append_drop _ _).symm,?_⟩
      have positive : 0 < compactWidth n + n := by
        unfold compactWidth; repeat' first | omega | split
      cases e : compactWidth n + n with
      | zero => omega
      | succ k => exact .constant b _ escape

theorem partitions {wire : Bytes} {f : Frame} (hit : frame wire = some f) :
    f.partitions wire := by
  rcases scanned hit with rfl | ⟨_,_,rfl,eq,_⟩
  · trivial
  · exact eq

example : frame [0,255] = some (.op [0] [255]) := by rfl
example : frame [1,255,0] = some (.op [1,255] [0]) := by rfl
example : frame [255,6,42] = some (.op [255,6] [42]) := by rfl
example : frame [255,7] = some .success := by rfl
example : frame [255,253,253,0] = some .success := by rfl
example : frame [255,253,3,0] = none := by rfl
example : frame [255] = none := by rfl
example : frame [253,253,0,42] = none := by rfl

end RegScript.ReleaseConstantFields
