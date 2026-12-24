import RegScript.Nano.Batch.Schedule

namespace RegScript.NanoBase.BatchWidth
open ReleaseBatch ReleaseControl UlebSelect PolicyShape BatchContext

def direct (p : Ports m) (xs : BytePins m) (len : Nat) (restore : Bool)
    (stop : Body m) (next : Nat → Body m) : Body m :=
  if len=0 then .reject else
  let normal := select (byteBits (xs 0)) 0 fun id =>
    entry p id.toUInt8 (offset xs 1) (len-1) stop (fun w => next (1+w))
  if restore then .branch p.definition .reject normal else normal

def batch (p : Ports m) (xs : BytePins m) (len : Nat)
    (stop : Body m) (next : Nat → Body m) : Body m :=
  BatchSchedule.body p stop (fun w => next (1+w)) len xs len 0

def shape (tail : Bytes) : ReleaseControl.Frame → Shape
  | .ordinary f => observe f
  | .special _ rest => .atom (1+(tail.length-rest.length))

theorem direct_eq (p : Ports m) (xs : BytePins m) (bs : Bytes) (restore : Bool)
    (k : Shape → Body m) (f : Frame m) (d : Directory) (mode : Option Nat)
    (enc : Encoded xs f bs) (ready : Ready p f d mode) :
    run (direct p xs bs.length restore (k .marker) (fun w => k (.atom w))) f =
      (directFrame d mode restore bs).bind (fun x => run (k (shape bs x)) f) := by
  cases bs with
  | nil => cases restore <;> cases mode <;> rfl
  | cons id bs =>
    have enc' : Encoded (offset xs 1) f bs := offset_eq xs f (id::bs) enc 1
    rw [direct,if_neg (by simp)]
    have eq := entry_eq p id _ bs (k .marker) (fun w => k (.atom (1+w))) f d mode enc' ready
    cases restore <;> cases mode <;>
      simp only [directFrame,guard,bind,pure,if_false,if_true,List.length_cons,Nat.add_sub_cancel,
        Bool.false_eq_true,Bool.not_true,Bool.not_false,Bool.true_or,Bool.false_or,Option.isNone_none,
        Option.isNone_some,Option.bind_some,run,ready.definition,Option.isSome_none,Option.isSome_some,select_byte _ _ id (enc 0 (by simp)),show id.toNat.toUInt8=id from UInt8.ofNat_toNat,eq]
    all_goals try rfl
    all_goals
      cases parsed : record (arities d) d.cursorBanks.length (id::bs) with
      | none => rfl
      | some pair =>
        obtain ⟨c,rest⟩ := pair
        have bound := record_bound parsed
        have inRange : c.id<d.routines.length := ready.routines ▸ bound
        have mask : c.id<d.returns.length := ready.returns ▸ bound
        simp only [Option.bind_some,inRange,if_true,List.getElem?_eq_getElem mask]
        split <;> rfl

theorem batch_eq (p : Ports m) (xs : BytePins m) (bs : Bytes)
    (k : Shape → Body m) (f : Frame m) (d : Directory) (mode : Option Nat)
    (enc : Encoded xs f bs) (ready : Ready p f d mode) :
    run (batch p xs bs.length (k .marker) (fun w => k (.atom w))) f =
      (batchFrame d mode bs).bind (fun x => run (k (shape bs x)) f) := by
  rw [batch,BatchSchedule.body_eq _ _ _ _ _ _ _ _ enc ready,batchFrame]
  cases ReleaseBatch.read (arities d) d.cursorBanks (callMarker d mode) bs with
  | none => rfl
  | some res => cases res <;> rfl

end RegScript.NanoBase.BatchWidth
