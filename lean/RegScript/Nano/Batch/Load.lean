import RegScript.Nano.Batch.Runtime

namespace RegScript.NanoBase.WalkBatch
open ReleaseBatch ControlBranch TapeInvocation

private def bindings (banks : List ReleaseDirectory.Bank) (first : Nat) :=
  (banks.zipIdx first).flatMap fun (b,id) => List.replicate b.cursorCount id.toUInt8

private theorem select_eq (counts : Fin 64 → Fin 32 → Fin m) (found : Nat → Plan m)
    (f : Frame m) (i fuel idx : Nat) (banks : List ReleaseDirectory.Bank) (id : UInt8)
    (room : i+fuel≤64) (fit : banks.length≤fuel) (small : (bindings banks i).length≤255)
    (declared : ∀ j : Fin 64, i≤j.val → ∀ b, banks[j.val-i]?=some b → readWord f (counts j)=b.cursorCount)
    (ok : (bindings banks i)[idx]?=some id) :
    eval (chooseBank counts found fuel i idx) f=eval (found id.toNat) f := by
  induction fuel generalizing i idx banks with
  | zero =>
    have empty : banks=[] := List.eq_nil_of_length_eq_zero (by omega)
    simp [empty,bindings] at ok
  | succ n ih =>
    have hi : i<64 := by omega
    cases banks with
    | nil => simp [bindings] at ok
    | cons b bs =>
      have current := declared ⟨i,hi⟩ (Nat.le_refl _) b (by simp)
      have block : bindings (b::bs) i =
          List.replicate b.cursorCount i.toUInt8 ++ bindings bs (i+1) := by
        simp [bindings,List.zipIdx_cons]
      rw [block] at ok small
      simp only [List.length_append,List.length_replicate] at small
      rw [chooseBank,dif_pos hi,selectWord _ _ b.cursorCount _ f current (by omega)]
      by_cases yes : idx < b.cursorCount
      · rw [List.getElem?_append_left (by simpa using yes)] at ok
        simp [yes] at ok
        simp [yes,←ok,Nat.mod_eq_of_lt (by omega : i<256)]
      rw [if_neg yes]
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt yes),List.length_replicate] at ok
      apply ih (i+1) (idx-b.cursorCount) bs (by omega) (by simp at fit;omega) (by omega) _ ok
      intro j hj row present
      apply declared j (by omega)
      rw [show j.val-i=j.val-(i+1)+1 by omega,List.getElem?_cons_succ]
      exact present

variable {p : Ports n m bs cs} {fee : Fee m} {call : Invoke m} {e : Effects σ}
  {rel : Frame m → σ → Prop} {d : ReleaseControl.Directory} {code : Bytes}

theorem Runtime.bank (model : Runtime p fee call e rel d code) (f : Frame m) (st : σ)
    (held : rel f st) (dst : Fin 15) (sel v : Nat) (idx : (sel-1)/2<d.cursorBanks.length) :
    Option.Rel rel (eval (bankArg p fee dst sel v) f)
      (load e d.cursorBanks dst.val st (.fromBank sel v)) := by
  let id := d.cursorBanks[(sel-1)/2]
  have got : d.cursorBanks[(sel-1)/2]?=some id := List.getElem?_eq_getElem idx
  rw [bankArg,select_eq _ _ f 0 64 _ d.banks id (by decide) model.valid.banks model.valid.cursors
    (fun j _ => model.counts f st held j) got,model.cursor f st sel v held idx]
  simp only [load,got,bind,Option.bind_some]
  cases moved : e.move sel v st with
  | none => exact .none
  | some pair =>
    obtain ⟨age,t⟩ := pair
    obtain ⟨small,holds⟩ := model.moved f st sel v age t held idx moved
    simp only [Option.bind_some, pure]
    exact model.copy _ _ holds dst id.toNat age small

end RegScript.NanoBase.WalkBatch
