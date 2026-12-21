import RegScript.Zstd.Header.Loop
import RegScript.Zstd.Build.Table

namespace RegScript.Zstd.Header.Fse
open BuildFse (Fits rare positive)
open ZstdFse (tailSlot)

/-- Each signed frequency contributes its magnitude, including the
single state assigned to a rare symbol. -/
private def mass (freq : List Int) := (freq.map Int.natAbs).sum

private theorem slots {freq : List Int} {size : Nat} (range : Fits freq size) (s : Nat) :
    (positive freq s).length + (rare freq s).length = mass freq := by
  induction freq generalizing s with
  | nil => simp [positive,rare,mass]
  | cons f fs ih =>
    have lo := (range f (by simp)).1
    have tail := ih (fun x h => range x (List.mem_cons_of_mem f h)) (s+1)
    by_cases low : f = -1 <;> simp [positive,rare,mass,low] at tail ⊢ <;> omega

private theorem normalized {input alphabet pos r freq fuel out stop size}
    (inside : freq.size ≤ alphabet) (range : Fits freq.toList size)
    (total : mass freq.toList + r = size)
    (ok : distribution bitRead input alphabet pos r freq fuel = some (out,stop)) :
    out.length ≤ alphabet ∧ Fits out size ∧ mass out = size := by
  induction fuel generalizing pos r freq with
  | zero => contradiction
  | succ fuel ih =>
    rw [distribution_step] at ok
    split at ok
    · rename_i done
      cases ok
      exact ⟨by simpa using inside,range,by omega⟩
    rename_i live
    split at ok
    · contradiction
    rename_i slot
    simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨v,next⟩,read,tail⟩ := ok
    have ⟨_,bound,debit⟩ := count_bound (by omega) read
    have fits : Fits (freq.push (Int.ofNat v - 1)).toList size := by
      intro f mem
      simp at mem
      rcases mem with prev | rfl
      · exact range f (by simpa using prev)
      · omega
    have used : mass (freq.push (Int.ofNat v - 1)).toList =
        mass freq.toList + (v-1+tailSlot v) := by
      simp [mass,tailSlot]
      split <;> omega
    dsimp only at tail
    split at tail
    · rename_i zero
      simp only [Option.bind_eq_some_iff] at tail
      obtain ⟨⟨k,stop⟩,_,_,space,done⟩ := tail
      simp [guard] at space
      refine ih (by simp; omega) ?_ ?_ done
      · intro f mem
        simp only [Array.toList_append,List.mem_append,Array.toList_replicate] at mem
        rcases mem with prev | added
        · exact fits f prev
        · simp at added
          omega
      · simp [mass] at used ⊢
        simp [zero,tailSlot] at used
        unfold mass at total
        omega
    · refine ih (by simp; omega) fits ?_ tail
      omega

/-- The final nonzero guard supplies the last builder precondition.
Normalization and the capacity bound follow from the count loop. -/
theorem builder_valid {input alphabet log freq stop}
    (cap : alphabet ≤ 53) (lo : 5 ≤ log) (hi : log ≤ 9)
    (active : 2 ≤ (freq.filter (· != 0)).length)
    (ok : distribution bitRead input alphabet 4 (2^log) #[] (alphabet+1) = some (freq,stop)) :
    BuildFse.Valid log freq := by
  obtain ⟨length,range,total⟩ := normalized (size := 2^log) (by simp)
    (by simp [Fits]) (by simp [mass]) ok
  exact ⟨lo,hi,Nat.le_trans length cap,range,active,(slots range 0).trans total⟩

end RegScript.Zstd.Header.Fse
