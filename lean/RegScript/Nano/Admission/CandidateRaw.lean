import RegScript.Nano.Admission.CandidatePorts

namespace RegScript.NanoBase.CandidateRaw
open Auth Auth.DecodedFrame CandidateProbe

private def inverse (n j : Nat) : Option (Fin (8*n)) :=
  if h : 192 ≤ j ∧ (j-192)/64 < n ∧ (j-192)%64 < 8
  then some ⟨8*((j-192)/64)+(j-192)%64,by omega⟩ else none

private def dest (bytes : Nat) (cap : bytes ≤ maximum) : Layout (8*bytes) (size bytes) where
  pin i := bytePin bytes ⟨i.val/8,by have := i.isLt; omega⟩ ⟨i.val%8,by omega⟩
  localPin j := inverse bytes j.val
  read_pin i := by
    have fit := i.isLt
    simp only [bytePin_val,inverse]
    split
    · apply congrArg some; apply Fin.ext; change 8*((((3+i.val/8)*64+i.val%8)-192)/64)+((((3+i.val/8)*64+i.val%8)-192)%64)=i.val; omega
    · rename_i h; exfalso; apply h; omega
  pin_read j i h := by
    simp only [inverse] at h
    split at h
    · rename_i ok
      have eq := congrArg Fin.val (Option.some.inj h)
      change 8*((j.val-192)/64)+(j.val-192)%64 = i.val at eq
      apply Fin.ext; rw [bytePin_val]; change (3+i.val/8)*64+i.val%8=j.val; omega
    · contradiction

private def limit (bytes : Nat) : Layout 64 (size bytes) := Layout.slice 0 (by
  have := (lengthPin bytes ⟨63,by decide⟩).isLt
  simp only [lengthPin_val] at this; omega)

private theorem noOverlap (bytes : Nat) (cap : bytes ≤ maximum) (i : Fin (8*bytes)) :
    (dest bytes cap).localPin ((raw bytes).pin i) = none := by
  have h := raw_above i
  change inverse bytes _ = none
  unfold inverse; split <;> simp_all <;> omega

def body (bytes : Nat) (cap : bytes ≤ maximum) : Body (size bytes) :=
  .seq ((raw bytes).load (dest bytes cap) (fun i => .pin i) (List.finRange (8*bytes)))
    (Stream.init (limit bytes) (WordFrame.word bytes))

theorem body_eq (bytes : Nat) (cap : bytes ≤ maximum) (f : Frame (size bytes)) :
    ∃ g, run (body bytes cap) f = some g ∧ output bytes g =
      List.ofFn (fun i : Fin bytes => octet f (CandidatePorts.atByte (raw bytes) i)) := by
  let d := dest bytes cap
  let copied := d.put f ((raw bytes).get f)
  let g := (limit bytes).put copied (WordFrame.word bytes)
  have ran : run (body bytes cap) f = some g := by
    rw [body,run,Layout.load_all _ _ (noOverlap bytes cap),Option.bind_some,Stream.init_eq]
    rfl
  have word (i : Fin 64) : g (lengthPin bytes i) = WordFrame.word bytes i := by
    rw [show lengthPin bytes i = (limit bytes).pin i from Fin.ext (by simp [limit,Layout.slice])]
    exact congrFun ((limit bytes).get_put copied (WordFrame.word bytes)) i
  have len : length bytes g = bytes := by
    unfold length; simp only [word]
    exact WordFrame.number_word _ (Nat.lt_of_le_of_lt cap (by decide))
  refine ⟨g,ran,List.ext_getElem (by simp [output_length,len]) ?_⟩
  intro i _ inside
  have live : i < bytes := by simpa using inside
  let idx : Fin maximum := ⟨i,Nat.lt_of_lt_of_le live cap⟩
  simp only [List.getElem_ofFn]
  rw [← getElem!_pos (output bytes g) i (by simpa [output_length,len] using live), output_byte _ _ idx (by simpa [idx,len] using live)]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let j : Fin 8 := ⟨k,hk⟩
  let src : Fin (8*bytes) := ⟨8*i+k,by omega⟩
  rw [byte_bit _ idx j, octet_at f _ j]
  have same : d.pin src = bytePin bytes idx j := by
    apply Fin.ext; simp only [d,dest,bytePin_val,src,idx,j]; omega
  have apart : (limit bytes).localPin (d.pin src) = none := by
    rw [same]; simp [limit,Layout.slice,bytePin_val,idx]; omega
  rw [←same]
  change (limit bytes).put copied _ (d.pin src) = _
  rw [Layout.put,apart]
  exact congrFun (d.get_put f ((raw bytes).get f)) src

end RegScript.NanoBase.CandidateRaw
