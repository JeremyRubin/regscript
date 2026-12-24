import RegScript.Nano.Program.PolicyShape

namespace RegScript.NanoBase.ConstantShape
open UlebSelect PolicyShape

/-- The escaped ID selector still checks the complete CompactSize
before taking the marker continuation. Assigned IDs occupy one byte. -/
def body (p : BytePins n) (len : Nat) (k : Shape → Body n) : Body n :=
  if len=0 then .reject else
  select (byteBits (p 0)) 0 fun tag =>
    if tag=255 then CompactSelect.body (offset p 1) (len-1) ReleaseConstantFields.lastID
      (fun _ _ => k (.atom 3)) (fun _ => k .marker)
    else CompactSelect.body p len len
      (fun size width => fixed len (width+size) k) (fun _ => .reject)

theorem body_eq (p : BytePins n) (bs : List UInt8) (k : Shape → Body n)
    (f : Frame n) (enc : Encoded p f bs) : run (body p bs.length k) f =
      (ReleaseConstantFields.frame bs).bind (fun w => run (k (observe w)) f) := by
  cases bs with
  | nil => rfl
  | cons b tail =>
    rw [body,if_neg (by simp),select_byte _ _ b (enc 0 (by simp)),ReleaseConstantFields.frame]
    by_cases escape : b=255
    · subst b
      have rest : Encoded (offset p 1) f tail := offset_eq p f (255::tail) enc 1
      simp only [show (255:UInt8).toNat=255 by rfl,if_true,List.length_cons,Nat.add_sub_cancel,
        CompactSelect.body_eq _ _ _ _ _ _ rest]
      cases VM.readCompact tail with
      | none => rfl
      | some pair =>
        obtain ⟨id,_⟩ := pair
        by_cases marker : ReleaseConstantFields.lastID<id <;> simp [marker,observe]
    · have plain : b.toNat≠255 := fun e => escape (UInt8.toNat_inj.mp e)
      rw [if_neg plain,if_neg escape,CompactSelect.body_eq _ _ _ _ _ _ enc]
      cases h : VM.readCompact (b::tail) with
      | none => rfl
      | some pair =>
        obtain ⟨size,rest⟩ := pair
        obtain ⟨pre,width,eq⟩ := Wire.compact_prefix _ _ _ h
        have used : (b::tail).length-rest.length = Wire.compactWidth size := by rw [eq]; simp [width]
        simp only [bind,Option.bind_some,used]
        by_cases big : (b::tail).length<size
        · simp only [big,if_true,Wire.CPolicyFrame.fixed_prefix,
            if_neg (show ¬Wire.compactWidth size+size≤(b::tail).length by omega)]
          rfl
        · rw [if_neg big]; exact fixed_eq _ _ _ _

end RegScript.NanoBase.ConstantShape
