import RegScript.Nano.Encoding.UlebSelect

namespace RegScript.NanoBase.UlebWidth
open UlebSelect

/-- An unrestricted uint32 operand only selects five possible subsequent
cursor positions. All continuation bytes at a given position share the
same suffix code. -/
def compile (pins : BytePins n) (available bits : Nat) (first : Bool) (next : Nat → Body n) : Nat → Body n
  | 0 => .reject
  | fuel+1 =>
    if available=0 then .reject else
    let rest := if bits≤7 then .reject else
      compile (fun i => pins (i+1)) (available-1) (bits-7) false (fun w => next (w+1)) fuel
    select (byteBits (pins 0)) 0 fun b =>
      if b<128 then (if b<2^bits ∧ (first ∨ 0<b) then next 1 else .reject) else rest

private theorem reduce (bits b : Nat) (wide : 7<bits) :
    ¬2^bits-1 < b%128+128 ∧ (2^bits-1-b%128)/128 = 2^(bits-7)-1 := by
  have p : 2^bits = 2^(bits-7)*128 := by
    rw [show (128 : Nat)=2^7 by decide, ← Nat.pow_add]; congr 1; omega
  have large : 2 ≤ 2^(bits-7) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1≤bits-7)
  rw [p]
  omega

private theorem compiled (pins : BytePins n) (bs : List UInt8) (bits : Nat) (first : Bool)
    (next : Nat → Body n) (fuel : Nat) (f : Frame n) (enc : Encoded pins f bs) :
    run (compile pins bs.length bits first next fuel) f =
      run (UlebSelect.compile pins bs.length (2^bits-1) first (fun _ => next) fuel) f := by
  induction fuel generalizing pins bs bits first next with
  | zero => rfl
  | succ fuel ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have head : ∀ i, f (pins 0 i) = b.toBitVec.getLsbD i.val := fun i => enc 0 (by simp) i
      have tail : Encoded (fun i => pins (i+1)) f bs := fun i hi bit => enc (i+1) (by simp [hi]) bit
      rw [compile,UlebSelect.compile,if_neg (by simp : (b::bs).length≠0),if_neg (by simp : (b::bs).length≠0),
        select_byte _ _ _ head,select_byte _ _ _ head]
      have pos := Nat.two_pow_pos bits
      by_cases short : b.toNat < 128
      · simp [short,show b.toNat < 2^bits ↔ b.toNat ≤ 2^bits-1 by omega]
      · by_cases small : bits≤7
        · have smallCap : 2^bits ≤ 128 := Nat.pow_le_pow_right (by decide) small
          simp [short,small,show 2^bits-1 < b.toNat%128+128 by omega]
        · have ⟨ha,hb⟩ := reduce bits b.toNat (by omega)
          simp only [short,if_false,small,ha,hb,List.length_cons,Nat.add_sub_cancel]
          apply ih _ bs _ false _ tail

theorem eq_source (pins : BytePins n) (bs : List UInt8) (next : Nat → Body n) (f : Frame n)
    (enc : Encoded pins f bs) : run (compile pins bs.length 32 true next 5) f =
      (ReleaseBatch.u32 bs).bind (fun p => run (next (bs.length-p.2.length)) f) := by
  rw [compiled _ _ _ _ _ _ _ enc]
  have h := UlebSelect.bounded_eq pins bs (2^32-1) (fun _ => next) f enc
  simp only [Nat.min_self] at h
  rw [h]
  unfold UlebSelect.bounded
  cases hs : ReleaseBatch.u32 bs with
  | none => rfl
  | some p =>
    obtain ⟨v,t⟩ := p
    have bound : v<2^32 := by
      unfold ReleaseBatch.u32 at hs
      simp [Option.filter] at hs
      split at hs <;> simp_all
      obtain ⟨good,rfl⟩ := hs
      exact good
    simp [guard,show v≤2^32-1 by omega]

/-- The operand's numeric pins are its seven data bits per consumed
byte, concatenated little endian. Only the compiled cursor selects its
width. -/
def number (bs : List UInt8) := bs.foldr (fun b v => b.toNat%128 + 128*v) 0

private theorem digits (fuel : Nat) (bs t : List UInt8) (v : Nat)
    (h : ReleaseBatch.readDigits fuel bs = some (v,t)) :
    t <:+ bs ∧ number (bs.take (bs.length-t.length)) = v ∧
      0<bs.length-t.length ∧ bs.length-t.length≤fuel := by
  induction fuel generalizing bs t v with
  | zero => contradiction
  | succ fuel ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [ReleaseBatch.readDigits] at h
      by_cases short : b.toNat<128
      · simp [short] at h; obtain ⟨rfl,rfl⟩ := h
        simp [number,List.suffix_cons,Nat.mod_eq_of_lt short]
      · simp only [short,if_false] at h
        cases hx : ReleaseBatch.readDigits fuel bs with
        | none => simp [hx] at h
        | some p =>
          obtain ⟨hi,t'⟩ := p
          by_cases positive : 0<hi
          · simp [hx,positive,guard] at h; obtain ⟨rfl,rfl⟩ := h
            obtain ⟨suff,num,consumed,bounded⟩ := ih bs t' hi hx
            have len := suff.length_le
            refine ⟨suff.trans (List.suffix_cons _ _),?_,by simp; omega,by simp; omega⟩
            rw [show (b::bs).length-t'.length = (bs.length-t'.length)+1 by simp; omega,List.take_succ_cons]
            change b.toNat%128+128*number _ = _
            rw [num]
            have := b.toNat_lt
            omega
          · simp [hx,positive,guard,failure] at h

theorem width_eq {bs t : List UInt8} {v : Nat} (h : ReleaseBatch.u32 bs = some (v,t)) :
    number (bs.take (bs.length-t.length)) = v ∧ 0<bs.length-t.length ∧ bs.length-t.length≤5 := by
  unfold ReleaseBatch.u32 at h
  cases hx : ReleaseBatch.readDigits 5 bs with
  | none => simp [hx] at h
  | some p =>
    obtain ⟨k,rest⟩ := p
    by_cases valid : k<2^32
    · simp [hx,Option.filter,valid] at h
      obtain ⟨rfl,rfl⟩ := h
      exact (digits _ _ _ _ hx).2
    · simp [hx,Option.filter,valid] at h

end RegScript.NanoBase.UlebWidth
