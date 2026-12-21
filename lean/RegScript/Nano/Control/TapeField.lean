import RegScript.Nano.Control.ControlBranch

namespace RegScript.NanoBase.TapeField
open ControlBranch

/-- A successful varint reads only its consumed prefix, even when its
physical port can address up to five bytes of a larger interval. -/
private theorem cut (fuel : Nat) (wire rest : List UInt8) (v : Nat)
    (ok : ReleaseBatch.readDigits fuel wire=some (v,rest)) :
    let used := wire.length-rest.length
    0<used ∧ used≤fuel ∧ ∀ n, used≤n → ReleaseBatch.readDigits fuel (wire.take n)=some (v,rest.take (n-used)) := by
  induction fuel generalizing wire rest v with
  | zero => contradiction
  | succ fuel ih =>
    cases wire with
    | nil => contradiction
    | cons b bs =>
      simp only [ReleaseBatch.readDigits] at ok
      by_cases short : b.toNat<128
      · rw [if_pos short] at ok
        cases ok
        simp only [List.length_cons,Nat.add_sub_cancel_left]
        refine ⟨by omega,by omega,?_⟩
        intro n room
        cases n with
        | zero => omega
        | succ n => simp [ReleaseBatch.readDigits,short]
      · rw [if_neg short] at ok
        cases tail : ReleaseBatch.readDigits fuel bs with
        | none => simp [tail] at ok
        | some pair =>
          obtain ⟨hi,after⟩ := pair
          by_cases positive : 0<hi
          · simp [tail,positive,guard] at ok
            obtain ⟨rfl,rfl⟩ := ok
            obtain ⟨pos,limit,take⟩ := ih _ _ _ tail
            have le := (ReleaseBatch.digits_suffix tail).length_le
            have size : (b::bs).length-after.length=(bs.length-after.length)+1 := by simp; omega
            rw [size]
            refine ⟨by omega,by omega,?_⟩
            intro n room
            cases n with
            | zero => omega
            | succ n =>
              simp only [List.take,ReleaseBatch.readDigits,short,if_false,take n (by omega),bind,Option.bind_some]
              simp [guard,positive]
          · simp [tail,positive,guard,failure] at ok

theorem bounded (wire rest : List UInt8) (v cap avail : Nat)
    (ok : ReleaseBatch.u32 wire=some (v,rest)) (fits : v≤cap) (room : wire.length-rest.length≤avail) :
    UlebSelect.bounded (wire.take (min avail 5)) cap=some (v,wire.length-rest.length) := by
  unfold ReleaseBatch.u32 at ok
  cases dig : ReleaseBatch.readDigits 5 wire with
  | none => simp [dig] at ok
  | some pair =>
    obtain ⟨q,after⟩ := pair
    simp only [dig,Option.filter_some] at ok
    split at ok
    · rename_i limit
      cases ok
      obtain ⟨_,width,cutAt⟩ := cut _ _ _ _ dig
      have cut' := cutAt (min avail 5) (by omega)
      have le := (ReleaseBatch.digits_suffix dig).length_le
      simp only [UlebSelect.bounded,ReleaseBatch.u32,cut',Option.filter_some,limit,if_true,bind,Option.bind_some]
      simp [guard,fits]; omega
    · contradiction

/-- Live physical read and cursor increment for an admitted field.
The caller may continue at any byte selected by the decoded value. -/
theorem select (pins : UlebSelect.BytePins m) (wire rest : List UInt8) (v cap avail : Nat) (k : Nat → Nat → Plan m)
    (f : Frame m) (ok : ReleaseBatch.u32 wire=some (v,rest)) (fits : v≤cap)
    (width : wire.length-rest.length≤avail) (room : avail≤wire.length)
    (bytes : ∀ i (h : i<avail), CandidateProbe.octet f (pins i)=wire[i]'(by omega)) :
    eval (.uleb pins avail cap k) f=eval (k v (wire.length-rest.length)) f := by
  have input : (List.ofFn fun i : Fin (min avail 5) => CandidateProbe.octet f (pins i.val)) = wire.take (min avail 5) := by
    apply List.ext_getElem (by simp;omega)
    intro i a b
    simp only [List.getElem_ofFn,List.getElem_take]
    apply bytes
    simp only [List.length_take] at b;omega
  change (UlebSelect.bounded (List.ofFn _) cap).bind _=_
  rw [input,bounded wire rest v cap avail ok fits width]
  rfl

end RegScript.NanoBase.TapeField
