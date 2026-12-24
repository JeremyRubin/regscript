import RegScript.Nano.Batch.Frame

namespace RegScript.NanoBase.SpecialWidth
open UlebSelect ReleaseControl PolicyShape

private def cursor (lookup : BatchFrame.Lookup n) (id : Nat) (p : BytePins n)
    (len : Nat) (k : Nat → Body n) : Body n :=
  UlebSelect.compile p len (min 510 (2^32-1)) true (fun sel w =>
    if sel = 0 then .reject else lookup sel (fun bank =>
      if bank.toUInt8 = id.toUInt8 then
        UlebWidth.compile (offset p w) (len-w) 32 true (fun u => k (w+u)) 5
      else .reject)) 5

private theorem cursor_eq (lookup : BatchFrame.Lookup n) (id : Nat) (p : BytePins n)
    (bs banks : Bytes) (k : Nat → Body n) (f : Frame n) (enc : Encoded p f bs)
    (bound : BatchFrame.Bound lookup banks f) (small : banks.length≤255) :
    run (cursor lookup id p bs.length k) f =
      (ReleaseBatch.u32 bs).bind fun (sel,xs) =>
      (ReleaseBatch.u32 xs).bind fun (_,t) =>
        if sel ≠ 0 ∧ banks[(sel-1)/2]? = some id.toUInt8 then run (k (bs.length-t.length)) f
        else none := by
  rw [cursor,bounded_eq p bs 510 _ f enc]
  unfold bounded
  cases val : ReleaseBatch.u32 bs with
  | none => rfl
  | some pair =>
    obtain ⟨sel,xs⟩ := pair
    have suff := ReleaseBatch.u32_suffix val
    have le := suff.length_le
    have tail := BatchFrame.dropped p f bs xs enc suff
    by_cases fits : sel≤510
    · by_cases zero : sel=0
      · cases ReleaseBatch.u32 xs <;> simp [zero,guard,run]
      simp only [guard,fits,if_true,zero,if_false,bind,pure,Option.bind_some,bound _ _,
        show bs.length-(bs.length-xs.length)=xs.length by omega]
      cases b : banks[(sel-1)/2]? with
      | none => cases ReleaseBatch.u32 xs <;> simp
      | some bank =>
        by_cases same : bank=id.toUInt8
        · simp only [same,Option.bind_some,UInt8.ofNat_toNat,if_true,ne_eq,zero,not_false_eq_true,
            true_and,UlebWidth.eq_source _ _ _ _ tail]
          cases v : ReleaseBatch.u32 xs with
          | none => rfl
          | some pair =>
            obtain ⟨_,t⟩ := pair
            have := (ReleaseBatch.u32_suffix v).length_le
            simp only [Option.bind_some]
            congr 2; omega
        · cases ReleaseBatch.u32 xs <;> simp [same,run]
    · have dead : banks.length≤(sel-1)/2 := by omega
      cases ReleaseBatch.u32 xs <;> simp [guard,fits,List.getElem?_eq_none dead,failure]

private def age (lookup : BatchFrame.Lookup n) (id : Nat) (p : BytePins n)
    (base len : Nat) (k : Nat → Body n) : Body n :=
  if len=0 then .reject else select (byteBits (p 0)) 0 fun b =>
    if 240 ≤ b ∧ b ≤ 247 then (if len < 2 then .reject else k (base+2))
    else if b=248 then cursor lookup id (offset p 1) (len-1) (fun w => k (base+1+w))
    else if b=255 then UlebWidth.compile (offset p 1) (len-1) 32 true (fun w => k (base+1+w)) 5
    else k (base+1)

def width (k : Nat → Body n) (f : Frame n) (size : Nat) (x : ReleaseControl.Frame) : Option (Frame n) :=
  match x with
  | .special _ tail => run (k (1+(size+1-tail.length))) f
  | _ => none

private theorem age_eq (lookup : BatchFrame.Lookup n) (id : Nat) (p : BytePins n) (dst kind pre : Nat)
    (wire banks : Bytes) (k : Nat → Body n) (f : Frame n) (enc : Encoded p f wire)
    (bound : BatchFrame.Bound lookup banks f) (small : banks.length≤255)
    (aged : kind/16=4 ∨ kind=160 ∨ kind=166) :
    run (age lookup id p (2+pre) wire.length k) f =
      (bankBody banks dst kind id wire ReleaseBatch.u32).bind (width k f (pre+wire.length)) := by
  simp only [bankBody, Bool.or_eq_true, decide_eq_true_eq, aged, if_true]
  cases wire with
  | nil => rfl
  | cons b t =>
    have rest : Encoded (offset p 1) f t := offset_eq p f (b::t) enc 1
    rw [age,if_neg (by simp),select_byte _ _ b (enc 0 (by simp))]
    by_cases packed : 240 ≤ b.toNat ∧ b.toNat ≤ 247
    · cases t with
      | nil => simp [packed,run]
      | cons upper tail =>
        simp [packed,width, show 2+pre+2=1+(pre+(tail.length+1+1)+1-tail.length) by omega]
        rw [if_neg (by omega)]
    simp only [packed,if_false,List.length_cons,Nat.add_sub_cancel]
    by_cases cur : b=248
    · subst b
      simp only [UInt8.reduceToNat,if_true,cursor_eq _ _ _ _ _ _ _ rest bound small,bind,pure]
      cases sel : ReleaseBatch.u32 t with
      | none => rfl
      | some pair =>
        obtain ⟨s,xs⟩ := pair
        have := (ReleaseBatch.u32_suffix sel).length_le
        simp only [Option.bind_some]
        cases arg : ReleaseBatch.u32 xs with
        | none => rfl
        | some pair =>
          obtain ⟨a,tail⟩ := pair
          have := (ReleaseBatch.u32_suffix arg).length_le
          by_cases ok : s≠0 ∧ banks[(s-1)/2]?=some id.toUInt8 <;>
            simp [guard,ok,width,failure,show 2+pre+1+(t.length-tail.length)=1+(pre+(t.length+1)+1-tail.length) by omega]
    have ne : b.toNat≠248 := by simpa [←UInt8.toNat_inj] using cur
    simp only [cur,ne,if_false]
    by_cases escaped : b=255
    · subst b
      simp only [UInt8.reduceToNat,if_true,bind,pure,UlebWidth.eq_source _ _ _ _ rest]
      cases h : ReleaseBatch.u32 t with
      | none => rfl
      | some pair =>
        rcases pair with ⟨v,tail⟩
        have := (ReleaseBatch.u32_suffix h).length_le
        simp only [Option.bind_some,width]
        congr 2; omega
    · have ne : b.toNat≠255 := by simpa [←UInt8.toNat_inj] using escaped
      simp only [escaped,ne,if_false,pure,Option.bind_some,width]
      congr 2; omega

def bank (lookup : BatchFrame.Lookup n) (p : BytePins n) (dst kind len : Nat) (k : Nat → Body n) : Body n :=
  if 15≤dst then .reject else
  if 160≤kind then
    if len=0 then .reject else
    if kind/16=4 ∨ kind=160 ∨ kind=166 then
      select (byteBits (p 0)) 0 fun id => age lookup id (offset p 1) 3 (len-1) k
    else k 3
  else if kind/16=4 ∨ kind=160 ∨ kind=166 then age lookup (kind%16) p 2 len k else k 2

theorem bank_eq (lookup : BatchFrame.Lookup n) (p : BytePins n) (dst kind : Nat) (bs banks : Bytes)
    (k : Nat → Body n) (f : Frame n) (enc : Encoded p f bs) (bound : BatchFrame.Bound lookup banks f)
    (small : banks.length≤255) :
    run (bank lookup p dst kind bs.length k) f =
      (bankFrame banks dst kind bs).bind (width k f bs.length) := by
  by_cases out : 15≤dst
  · simp [bank,bankFrame,out,show ¬dst<15 by omega,guard,failure,run]
  have dstOk : dst<15 := by omega
  unfold bank bankFrame
  simp only [out,if_false,dstOk,guard,if_true,pure,bind,Option.bind_some]
  by_cases ext : 160≤kind
  · cases bs with
    | nil => simp [ext,run]
    | cons id tail =>
      have tailEnc : Encoded (offset p 1) f tail := offset_eq p f (id::tail) enc 1
      by_cases aged : kind/16=4 ∨ kind=160 ∨ kind=166
      · simp only [ext,if_true,List.length_cons,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,aged,
          select_byte _ _ id (enc 0 (by simp))]
        simpa only [Nat.add_comm 1 tail.length] using
          age_eq lookup id.toNat (offset p 1) dst kind 1 tail banks k f tailEnc bound small aged
      · simp [ext,aged,bankBody,Bool.or_eq_true,width]; congr 2; omega
  · by_cases aged : kind/16=4 ∨ kind=160 ∨ kind=166
    · simp only [ext,if_false,aged,if_true]
      simpa only [Nat.zero_add] using age_eq lookup (kind%16) p dst kind 0 bs banks k f enc bound small aged
    · simp [ext,aged,bankBody,Bool.or_eq_true,width]

end RegScript.NanoBase.SpecialWidth
