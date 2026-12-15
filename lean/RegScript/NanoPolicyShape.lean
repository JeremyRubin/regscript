import RegScript.FrameGeometry
import RegScript.NanoCompactSelect

namespace RegScript.NanoBase.PolicyShape
open UlebSelect

inductive Shape where
  | marker | atom (width : Nat) | loop (size : Nat) | branch (header yes no : Nat)
deriving Repr, DecidableEq

def observe : Wire.Frame → Shape
  | .success => .marker
  | .op a _ => .atom (1+a.length)
  | .loop _ body _ => .loop body.length
  | .branch _ h y n _ => .branch h y.length n.length

def offset (p : BytePins n) (atByte : Nat) : BytePins n := fun j => p (atByte+j)

theorem offset_eq (p : BytePins n) (f : Frame n) (bs : List UInt8) (enc : Encoded p f bs) (off : Nat) :
    Encoded (offset p off) f (bs.drop off) := by
  intro i hi b
  rw [List.getElem_drop]
  exact enc (off+i) (by simp at hi; omega) b

private def fixed (len bytes : Nat) (k : Shape → Body n) :=
  if bytes≤len then k (.atom (1+bytes)) else .reject

private theorem fixed_eq (bs : List UInt8) (bytes : Nat) (k : Shape → Body n) (f : Frame n) :
    run (fixed bs.length bytes k) f = (Wire.fixed bytes bs).bind (fun w => run (k (observe w)) f) := by
  rw [Wire.CPolicyFrame.fixed_prefix]
  by_cases ok : bytes≤bs.length
  · simp [fixed,ok,observe,Nat.min_eq_left ok]
  · simp [fixed,ok,run]

private theorem cursor {bs rest : List UInt8} {v : Nat} (p : VM.readCompact bs = some (v,rest)) :
    bs.length-rest.length = Wire.compactWidth v ∧ bs.drop (bs.length-rest.length)=rest ∧ rest.length≤bs.length := by
  obtain ⟨pre,hw,rfl⟩ := Wire.compact_prefix _ _ _ p
  simp [hw]

private def constBody (p : BytePins n) (len : Nat) (k : Shape → Body n) :=
  CompactSelect.body p len len (fun v w => fixed (1+len) (1+w+v) k) (fun _ => .reject)

private theorem const_eq (p : BytePins n) (kind : UInt8) (bs : List UInt8) (k : Shape → Body n)
    (f : Frame n) (enc : Encoded p f bs) : run (constBody p bs.length k) f =
      (Wire.CPolicyFrame.framed 4 kind bs).bind (fun w => run (k (observe w)) f) := by
  rw [constBody,CompactSelect.body_eq _ _ _ _ _ _ enc]
  cases h : VM.readCompact bs with
  | none => simp [Wire.CPolicyFrame.framed,h]
  | some pair =>
    obtain ⟨v,rest⟩ := pair
    obtain ⟨size,_,_⟩ := cursor h
    simp only [Wire.CPolicyFrame.framed,h,bind,Option.bind_some,size]
    by_cases big : bs.length<v
    · simp [big,Wire.CPolicyFrame.fixed_prefix,show ¬1+Wire.compactWidth v+v≤bs.length+1 by omega,run]
    · simpa only [big,if_false,List.length_cons,Nat.add_comm 1 bs.length] using fixed_eq (kind::bs) (1+Wire.compactWidth v+v) k f

private def curve (p : BytePins n) (len : Nat) (k : Shape → Body n) : Body n :=
  if len=0 then .reject else
  select (byteBits (p 0)) 0 fun width =>
    if width=0 then CompactSelect.body (offset p 1) (len-1) 1
      (fun _ w => fixed (1+len) (2+w) k) (fun _ => k .marker)
    else fixed (1+len) (2+6*width) k

private theorem curve_eq (p : BytePins n) (kind : UInt8) (bs : List UInt8) (k : Shape → Body n)
    (f : Frame n) (enc : Encoded p f bs) : run (curve p bs.length k) f =
      (Wire.CPolicyFrame.framed 6 kind bs).bind (fun w => run (k (observe w)) f) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    have head : ∀ i, f (p 0 i)=b.toBitVec.getLsbD i.val := enc 0 (by simp)
    have tail : Encoded (offset p 1) f bs := offset_eq p f (b::bs) enc 1
    rw [curve,if_neg (by simp),select_byte _ _ b head]
    by_cases zero : b=0
    · subst b
      simp only [UInt8.toNat_zero,if_true,List.length_cons,Nat.add_sub_cancel,CompactSelect.body_eq _ _ _ _ _ _ tail,
        Wire.CPolicyFrame.framed,bne_self_eq_false,Bool.false_eq_true,if_false]
      cases h : VM.readCompact bs with
      | none => rfl
      | some pair =>
        rcases pair with ⟨id,rest⟩
        simp only [bind,Option.bind_some,(cursor h).1]
        by_cases large : 1<id
        · simp [large,observe]
        · simp only [large,if_false]
          simpa only [List.length_cons,Nat.add_comm 1 (bs.length+1)] using fixed_eq (kind::0::bs) (2+Wire.compactWidth id) k f
    · have nz : b.toNat≠0 := fun e => zero (UInt8.toNat_inj.mp e)
      simp only [nz,if_false,Wire.CPolicyFrame.framed,bne_iff_ne,if_pos zero]
      simpa only [List.length_cons,Nat.add_comm 1 (bs.length+1)] using fixed_eq (kind::b::bs) (2+6*b.toNat) k f

private def arms (p : BytePins n) (len : Nat) (k : Shape → Body n) :=
  CompactSelect.body p len len (fun t tw =>
    CompactSelect.body (offset p tw) (len-tw) len (fun z zw =>
      if tw+zw+t+z≤len then k (.branch (3+tw+zw) t z) else .reject) (fun _ => .reject)) (fun _ => .reject)

private theorem spans (t z : Nat) (bs : List UInt8) (head : Nat) (cond : UInt8) (k : Shape → Body n) (f : Frame n) :
    ((do let (yes,rest) ← Wire.span t bs
         let (no,last) ← Wire.span z rest
         return Wire.Frame.branch cond head yes no last).bind (fun w => run (k (observe w)) f)) =
      if t+z≤bs.length then run (k (.branch head t z)) f else none := by
  by_cases first : t≤bs.length
  · simp only [Wire.span,List.length_take,Nat.min_eq_left first,if_true,bind,Option.bind_some]
    by_cases second : z≤bs.length-t
    · simp [List.length_drop,Nat.min_eq_left second,Nat.min_eq_left first,show t+z≤bs.length by omega,observe]
    · have small : min z (bs.length-t)≠z := by omega
      simp [small,show ¬t+z≤bs.length by omega]
  · have small : min t bs.length≠t := by omega
    simp [Wire.span,small,show ¬t+z≤bs.length by omega]

private theorem arms_eq (p : BytePins n) (b cond : UInt8) (sizes : List UInt8) (k : Shape → Body n)
    (f : Frame n) (enc : Encoded p f sizes) : run (arms p sizes.length k) f =
      (Wire.CPolicyFrame.framed 5 b (cond::sizes)).bind (fun w => run (k (observe w)) f) := by
  rw [arms,CompactSelect.body_eq _ _ _ _ _ _ enc]
  simp only [Wire.CPolicyFrame.framed,bind]
  cases h : VM.readCompact sizes with
  | none => rfl
  | some pair =>
    obtain ⟨t,more⟩ := pair
    obtain ⟨tw,cut,short⟩ := cursor h
    let w := sizes.length-more.length
    have enc2 : Encoded (offset p w) f more := by simpa only [w,cut] using offset_eq p f sizes enc w
    have tailLen : sizes.length-w=more.length := by dsimp [w]; omega
    cases hn : VM.readCompact more with
    | none =>
      by_cases big : sizes.length<t
      · simp [big,run,hn]
      · simp only [big,if_false,Option.bind_some,← show w=sizes.length-more.length from rfl,tailLen,
          CompactSelect.body_eq _ _ _ _ _ _ enc2,hn,Option.bind_none]
    | some pair =>
      obtain ⟨z,bodies⟩ := pair
      obtain ⟨zw,_,short2⟩ := cursor hn
      simp only [Option.bind_some,hn]
      have split := spans t z bodies (3+Wire.compactWidth t+Wire.compactWidth z) cond k f
      simp only [bind,pure] at split
      apply Eq.trans _ split.symm
      by_cases big : sizes.length<t
      · simp [big,run,show ¬t+z≤bodies.length by omega]
      · simp only [big,if_false,← show w=sizes.length-more.length from rfl,tailLen,
          CompactSelect.body_eq _ _ _ _ _ _ enc2,hn,Option.bind_some]
        by_cases high : sizes.length<z
        · simp [high,run,show ¬t+z≤bodies.length by omega]
        · have fits : w+(more.length-bodies.length)+t+z ≤ sizes.length ↔ t+z≤bodies.length := by dsimp [w]; omega
          by_cases ok : t+z≤bodies.length
          · simp only [high,if_false,if_pos (fits.mpr ok),if_pos ok]
            rw [show w=Wire.compactWidth t from tw,zw]
          · simp only [high,if_false,if_neg (mt fits.mp ok),if_neg ok,run]

/-- The eight release policy formats consume arbitrary live byte lanes.
The cursor counts the policy header and its kind in the returned extent. -/
def body (p : BytePins n) (len fmt : Nat) (k : Shape → Body n) : Body n :=
  match fmt with
  | 4 => constBody p len k
  | 5 => if len=0 then .reject else arms (offset p 1) (len-1) k
  | 6 => curve p len k
  | 7 => if len=0 then .reject else select (byteBits (p 0)) 0 fun b => fixed (1+len) (if b=254 then 3 else 2) k
  | 8 => k .marker
  | _ => fixed (1+len) (1+fmt) k

theorem body_eq (p : BytePins n) (kind : UInt8) (bs : List UInt8) (fmt : Nat) (k : Shape → Body n)
    (f : Frame n) (enc : Encoded p f bs) : run (body p bs.length fmt k) f =
      (Wire.CPolicyFrame.framed fmt kind bs).bind (fun w => run (k (observe w)) f) := by
  unfold body
  split
  · exact const_eq _ _ _ _ _ enc
  · cases bs with
    | nil => rfl
    | cons cond sizes =>
      exact arms_eq _ _ _ _ _ _ (offset_eq p f (cond::sizes) enc 1)
  · exact curve_eq _ _ _ _ _ enc
  · cases bs with
    | nil => rfl
    | cons b bs =>
      rw [if_neg (by simp),select_byte _ _ b (enc 0 (by simp))]
      by_cases eqn : b=254
      · subst b; simpa only [UInt8.reduceToNat,if_true,Wire.CPolicyFrame.framed,List.head?_cons,beq_self_eq_true,List.length_cons,Nat.add_comm 1 (bs.length+1)] using fixed_eq (kind::254::bs) 3 k f
      · have ne : b.toNat≠254 := by simpa [←UInt8.toNat_inj] using eqn
        simpa [ne,eqn,Wire.CPolicyFrame.framed,Nat.add_comm 1 (bs.length+1)] using fixed_eq (kind::b::bs) 2 k f
  · rfl
  · simp only [Wire.CPolicyFrame.framed]
    simpa only [List.length_cons,Nat.add_comm 1 bs.length] using fixed_eq (kind::bs) (1+fmt) k f

end RegScript.NanoBase.PolicyShape
