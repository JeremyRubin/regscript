import RegScript.Nano.Batch.Context

namespace RegScript.NanoBase.BatchSchedule
open ReleaseBatch ReleaseControl UlebSelect PolicyShape BatchContext

/-- Scan complete records until a routine marker or the terminator.
An initial ff does not encode a batch. -/
def body (p : Ports m) (stop : Body m) (next : Nat → Body m) :
    Nat → BytePins m → Nat → Nat → Body m
  | 0, _, _, _ => .reject
  | fuel+1, xs, len, used =>
    if len=0 then .reject else
      select (byteBits (xs 0)) 0 fun id =>
        if id.toUInt8 = 255 then
          if used=0 then .reject else next (used+1)
        else entry p id.toUInt8 (offset xs 1) (len-1) stop fun w =>
          body p stop next fuel (offset xs w) (len-w) (used+w)

private def observe (stop : Body m) (next : Nat → Body m) (f : Frame m) (len used : Nat) :
    Result (List Call) → Option (Frame m)
  | .marker => run stop f
  | .parsed calls t =>
    if used=0 ∧ calls=[] then none else run (next (used+(len-t.length))) f

private theorem steps (p : Ports m) (xs : BytePins m) (bs : Bytes) (fuel used : Nat)
    (stop : Body m) (next : Nat → Body m) (f : Frame m) (d : Directory) (mode : Option Nat)
    (enc : Encoded xs f bs) (ready : Ready p f d mode) :
    run (body p stop next fuel xs bs.length used) f =
      (records (arities d) d.cursorBanks.length (callMarker d mode) fuel bs).bind
        (observe stop next f bs.length used) := by
  induction fuel generalizing xs bs used with
  | zero => cases bs <;> rfl
  | succ fuel ih =>
    cases bs with
    | nil => rfl
    | cons id bs =>
      have enc' : Encoded (offset xs 1) f bs := offset_eq xs f (id::bs) enc 1
      rw [body,if_neg (by simp),select_byte _ _ id (enc 0 (by simp)),show id.toNat.toUInt8=id from UInt8.ofNat_toNat,records]
      by_cases endId : id=255
      · by_cases empty : used=0 <;> simp [endId,empty,observe,run]
      rw [if_neg endId,if_neg endId]
      simp only [List.length_cons,Nat.add_sub_cancel,entry_eq _ _ _ _ _ _ _ _ _ enc' ready]
      cases h : record (arities d) d.cursorBanks.length (id::bs) with
      | none => rfl
      | some pair =>
        obtain ⟨c,t⟩ := pair
        have lt := record_short _ _ _ _ _ h
        have tail := BatchFrame.dropped xs f _ t enc (record_suffix h)
        simp only [List.length_cons] at lt tail
        by_cases mark : callMarker d mode c.id
        · simp [mark,observe]
        simp only [bind,Option.bind_some,mark,Bool.false_eq_true,if_false,show bs.length+1-(bs.length+1-t.length)=t.length by omega,
          ih _ _ _ tail]
        cases more : records (arities d) d.cursorBanks.length (callMarker d mode) fuel t with
        | none => rfl
        | some res =>
          cases res with
          | marker => rfl
          | parsed calls rest =>
            have := (records_suffix more).length_le
            have nonempty : used+(bs.length+1-t.length) ≠ 0 := by omega
            simp only [pure,Option.bind_some,observe,nonempty,prepend,List.cons_ne_nil,
              and_false,false_and,if_false]
            congr 2; omega

theorem body_eq (p : Ports m) (xs : BytePins m) (bs : Bytes)
    (stop : Body m) (next : Nat → Body m) (f : Frame m) (d : Directory) (mode : Option Nat)
    (enc : Encoded xs f bs) (ready : Ready p f d mode) :
    run (body p stop next bs.length xs bs.length 0) f =
      (ReleaseBatch.read (arities d) d.cursorBanks (callMarker d mode) bs).bind fun
        | .marker => run stop f
        | .parsed _ t => run (next (bs.length-t.length)) f := by
  rw [steps _ _ _ _ _ _ _ _ _ _ enc ready,ReleaseBatch.read]
  cases records (arities d) d.cursorBanks.length (callMarker d mode) bs.length bs with
  | none => rfl
  | some res =>
    cases res with
    | marker => rfl
    | parsed calls rest => cases calls <;> simp [observe,finish]

end RegScript.NanoBase.BatchSchedule
