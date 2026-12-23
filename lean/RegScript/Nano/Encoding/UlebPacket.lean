import RegScript.Nano.Circuit.Compile
import RegScript.ReleaseBatch

namespace RegScript.NanoBase.Uleb.Packet
open Compile

/-- Rows zero through four are the encoded field. Row five contains the
consumed byte count. Row six supplies the presence bits for a possibly
truncated prefix. The numeric output wires are the low seven bits in
each data row; successful decoding clears every unused data row. -/
abbrev File := Fin 7 → UInt8
private def bits (s : File) : State 7 8 := fun r i => (s r).toBitVec.getLsbD i.val
private def src (i : Nat) : Fin 7 := ⟨min i 4,by omega⟩
private def idx (i : Nat) : Fin 8 := ⟨min i 4,by omega⟩
private def put (s : File) (d : Fin 7) (b : UInt8) : File := fun r => if r=d then b else s r
private def set (r : Fin 7) (b : UInt8) : Program 7 8 := .set r (.literal b.toBitVec)

private theorem set_eq (r : Fin 7) (b : UInt8) (s : File) :
    eval (set r b) (pack (bits s)) = some (pack (bits (put s r b))) := by
  simp only [set,eval,view_pack]
  congr 2
  funext q i
  change (if q=r then b.toBitVec.getLsbD i.val else (s q).toBitVec.getLsbD i.val) = _
  by_cases eq : q = r <;> simp [put,bits,eq]

private def clear : List (Fin 7) → Program 7 8
  | [] => .skip
  | r::rs => .seq (set r 0) (clear rs)

private theorem clear_eq (rs : List (Fin 7)) (s : File) :
    eval (clear rs) (pack (bits s)) = some (pack (bits (fun r => if r ∈ rs then 0 else s r))) := by
  induction rs generalizing s with
  | nil => simp [clear,eval]
  | cons r rs ih =>
    simp only [clear,eval,set_eq,Option.bind_some,ih]
    congr 3
    funext q
    by_cases inTail : q ∈ rs <;> by_cases same : q=r <;> simp [put,inTail,same]

private def after (width : Nat) := (List.finRange 7).filter fun r => width ≤ r.val && r.val < 5

private def finish (width : Nat) : Program 7 8 :=
  .seq (set 5 width.toUInt8) (clear (after width))

private def result (s : File) (width : Nat) : File := fun r =>
  if r.val < 5 then (if r.val < width then s r else 0)
  else if r=5 then width.toUInt8 else s r

private theorem finish_eq (s : File) (width : Nat) :
    eval (finish width) (pack (bits s)) = some (pack (bits (result s width))) := by
  rw [finish,eval,set_eq,Option.bind_some,clear_eq]
  congr 3
  funext r
  by_cases low : r.val < 5
  · have neq : r ≠ 5 := by intro h; subst r; contradiction
    by_cases used : r.val < width <;> simp [after,put,result,low,neq,used,Nat.not_le_of_gt,Nat.le_of_not_gt]
  · simp [after,put,result,low]

private def zero (r : Fin 7) (ys no : Program 7 8) : List (Fin 8) → Program 7 8
  | [] => ys
  | i::is => .branch (r,i) no (zero r ys no is)

private theorem zero_eq (r : Fin 7) (ys no : Program 7 8) (is : List (Fin 8)) (s : File) :
    eval (zero r ys no is) (pack (bits s)) =
      if is.all (fun i => !(s r).toBitVec.getLsbD i.val) then eval ys (pack (bits s)) else eval no (pack (bits s)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases b : (s r).toBitVec.getLsbD i.val <;>
      simp only [zero,eval,view_pack,bits,b,ih,List.all_cons,Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,if_true,Bool.false_eq_true,if_false]

private theorem byteFlags (b : UInt8) :
    (b.toBitVec.getLsbD 7 = decide (128 ≤ b.toNat)) ∧
    ((List.finRange 8).all (fun i => !b.toBitVec.getLsbD i.val) = decide (b=0)) ∧
    (([4,5,6] : List (Fin 8)).all (fun i => !b.toBitVec.getLsbD i.val) = decide (b.toNat%128 < 16)) := by
  have all : ∀ i : Fin 256,
      (i.val.toUInt8.toBitVec.getLsbD 7 = decide (128 ≤ i.val)) ∧
      ((List.finRange 8).all (fun j => !i.val.toUInt8.toBitVec.getLsbD j.val) = decide (i.val.toUInt8=0)) ∧
      (([4,5,6] : List (Fin 8)).all (fun j => !i.val.toUInt8.toBitVec.getLsbD j.val) = decide (i.val%128 < 16)) := by decide +kernel
  simpa using all b.toFin

private def digits : Nat → Nat → Program 7 8
  | 0, _ => .reject
  | fuel+1, pos =>
    let done := finish (pos+1)
    let endByte := if pos = 0 then done else zero (src pos) .reject done (List.finRange 8)
    .branch (6,idx pos) (.branch (src pos,7) (digits fuel (pos+1)) endByte) .reject

private def width : Nat → Nat → File → Option Nat
  | 0, _, _ => none
  | fuel+1, pos, s => do
    guard ((s 6).toBitVec.getLsbD (idx pos).val)
    if 128 ≤ (s (src pos)).toNat then width fuel (pos+1) s else
      if pos=0 || s (src pos) ≠ 0 then some (pos+1) else none

private theorem digits_eq (fuel pos : Nat) (s : File) :
    eval (digits fuel pos) (pack (bits s)) =
      (width fuel pos s).map fun w => pack (bits (result s w)) := by
  induction fuel generalizing pos with
  | zero => rfl
  | succ fuel ih =>
    have h := byteFlags (s (src pos))
    simp only [digits,width,eval,view_pack,bits]
    change (if (s 6).toBitVec.getLsbD (idx pos).val then
      (if (s (src pos)).toBitVec.getLsbD 7 then _ else _) else _) = _
    rw [h.1]
    cases backed : (s 6).toBitVec.getLsbD (idx pos).val <;>
      simp only [guard,Bool.false_eq_true,if_false,if_true,pure,bind,Option.bind_some,failure,Option.bind_none,Option.map_none]
    by_cases more : 128 ≤ (s (src pos)).toNat
    · simp only [more,decide_true,if_true,ih]
    · simp only [more,decide_false,Bool.false_eq_true,if_false]
      by_cases first : pos=0
      · simp only [first,if_true,decide_true,Bool.true_or,finish_eq,Option.map_some]
      · simp only [first,if_false,decide_false,Bool.false_or,zero_eq,h.2.1,decide_eq_true_eq]
        by_cases z : s (src pos)=0 <;> simp [z,eval,finish_eq]

private def payload (s : File) : Nat :=
  (List.range 5).foldr (fun i v => (s (src i)).toNat%128 + 128*v) 0

private def checked : Program 7 8 := .seq (digits 5 0) (zero 4 .skip .reject [4,5,6])

/-- The entire canonical uint32 decoder, including integer-range validation. -/
def body : Body 56 := lower checked

private def present (bs : List UInt8) : UInt8 :=
  (2^(min bs.length 5)-1).toUInt8

private def input (bs : List UInt8) : File := fun r =>
  if r.val < 5 then bs[r.val]?.getD 0 else if r=6 then present bs else 0

private theorem present_eq (bs : List UInt8) (i : Nat) (hi : i < 5) :
    (present bs).toBitVec.getLsbD i = decide (i < bs.length) := by
  have eq : ∀ k : Fin 6, ∀ j : Fin 5, ((2^k.val-1).toUInt8.toBitVec.getLsbD j.val) = decide (j.val < k.val) := by decide +kernel
  have h := eq ⟨min bs.length 5,by omega⟩ ⟨i,hi⟩
  simpa only [present,show (i < min bs.length 5) ↔ i < bs.length by omega] using h

private def size : Nat → Nat → List UInt8 → Option Nat
  | 0, _, _ | _, _, [] => none
  | fuel+1, pos, b::bs =>
    if 128 ≤ b.toNat then size fuel (pos+1) bs else
      if pos=0 || b ≠ 0 then some (pos+1) else none

private theorem width_input (fuel pos : Nat) (bs : List UInt8) (room : pos+fuel ≤ 5) :
    width fuel pos (input bs) = size fuel pos (bs.drop pos) := by
  induction fuel generalizing pos with
  | zero => rfl
  | succ fuel ih =>
    have small : pos < 5 := by omega
    have atPos : input bs (src pos) = bs[pos]?.getD 0 := by simp [src,input,Nat.min_eq_left (by omega : pos ≤ 4),small]
    have backed : (input bs 6).toBitVec.getLsbD (idx pos).val = decide (pos < bs.length) := by
      simpa [input,show ¬(6 : Fin 7).val < 5 by decide,idx,Nat.min_eq_left (by omega : pos ≤ 4)] using present_eq bs pos small
    by_cases ok : pos < bs.length
    · have head := List.drop_eq_getElem_cons ok
      simp only [width,backed,ok,decide_true,guard,if_true,pure,bind,Option.bind_some,atPos,List.getElem?_eq_getElem ok,Option.getD_some,head,size]
      by_cases more : 128 ≤ bs[pos].toNat
      · simp [more,ih (pos+1) (by omega)]
      · simp [more]
    · have out : bs.drop pos = [] := List.drop_eq_nil_of_le (by omega)
      simp only [width,backed,ok,decide_false,Bool.false_eq_true,guard,if_false,failure,bind,Option.bind_none,out,size]

private def little (bs : List UInt8) := bs.foldr (fun b v => b.toNat%128 + 128*v) 0

private theorem size_bounds (fuel pos w : Nat) (bs : List UInt8) (ok : size fuel pos bs = some w) :
    pos < w ∧ w ≤ pos+bs.length ∧ w ≤ pos+fuel := by
  induction fuel generalizing pos bs with
  | zero => contradiction
  | succ fuel ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [size] at ok
      split at ok
      · have := ih (pos+1) bs ok
        simp only [List.length_cons]; omega
      · split at ok <;> first | contradiction | cases ok; simp

private def sourceDigits (fuel pos : Nat) (bs : List UInt8) := do
  let (v,rest) ← ReleaseBatch.readDigits fuel bs
  guard (pos=0 ∨ 0<v)
  return (v,rest)

private theorem source_cons (fuel pos : Nat) (b : UInt8) (bs : List UInt8) :
    sourceDigits (fuel+1) pos (b::bs) =
      if 128 ≤ b.toNat then
        (sourceDigits fuel (pos+1) bs).map (fun p => (b.toNat%128+128*p.1,p.2))
      else if pos=0 || b≠0 then some (b.toNat,bs) else none := by
  by_cases more : 128 ≤ b.toNat
  · have low : b.toNat%128=b.toNat-128 := by have := b.toNat_lt; omega
    cases h : ReleaseBatch.readDigits fuel bs with
    | none => simp [sourceDigits, ReleaseBatch.readDigits,more,Nat.not_lt_of_ge more,h]
    | some p =>
      obtain ⟨high,rest⟩ := p
      by_cases positive : 0<high
      · have gt : 0 < b.toNat-128+128*high := by omega
        simp [sourceDigits,ReleaseBatch.readDigits,more,Nat.not_lt_of_ge more,h,positive,gt,guard,low]
      · simp [sourceDigits,ReleaseBatch.readDigits,more,Nat.not_lt_of_ge more,h,positive,guard,failure]
  · have short : b.toNat<128 := by omega
    have nz : b ≠ 0 ↔ 0 < b.toNat := by change ¬b = 0 ↔ _; simp only [← UInt8.toNat_inj]; change ¬b.toNat=0 ↔ 0<b.toNat; omega
    by_cases yes : pos=0 ∨ 0<b.toNat <;>
      simp [sourceDigits,ReleaseBatch.readDigits,more,short,nz,yes,guard,failure]

private theorem size_source (fuel pos : Nat) (bs : List UInt8) :
    (size fuel pos bs).map (fun w => (little (bs.take (w-pos)),bs.drop (w-pos))) = sourceDigits fuel pos bs := by
  induction fuel generalizing pos bs with
  | zero => rfl
  | succ fuel ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [source_cons]
      by_cases more : 128 ≤ b.toNat
      · rw [if_pos more,← ih (pos+1) bs]
        simp only [size,more,if_true]
        cases h : size fuel (pos+1) bs with
        | none => rfl
        | some w =>
          have bound := (size_bounds fuel (pos+1) w bs h).1
          simp only [Option.map_some]
          rw [show w-pos = (w-(pos+1))+1 by omega]
          simp [little]
      · simp only [size,more,if_false]
        split <;> simp [little,Nat.mod_eq_of_lt (by omega : b.toNat < 128)]

private theorem wordLimit (s : File) : (s 4).toNat%128 < 16 ↔ payload s < 2^32 := by
  change _ ↔ (s 0).toNat%128+128*((s 1).toNat%128+128*((s 2).toNat%128+
    128*((s 3).toNat%128+128*((s 4).toNat%128+128*0)))) < 4294967296
  omega

private theorem payload_eq (bs : List UInt8) (w : Nat) (hw : w ≤ 5) (fit : w ≤ bs.length) :
    payload (result (input bs) w) = little (bs.take w) := by
  let fields := (List.range 5).map fun i => result (input bs) w (src i)
  have bytes : fields = (bs.take w) ++ List.replicate (5-w) (0 : UInt8) := by
    apply List.ext_getElem (by simp [fields,Nat.min_eq_left fit]; omega)
    intro i left right
    have hi : i < 5 := by simpa [fields] using left
    by_cases take : i < w
    · have inPrefix : i < (bs.take w).length := by simp [Nat.min_eq_left fit,take]
      have inInput : i < bs.length := by omega
      rw [List.getElem_append_left inPrefix]
      simp [fields,src,result,input,hi,Nat.min_eq_left (by omega : i ≤ 4),take,List.getElem?_eq_getElem inInput]
    · have beyond : (bs.take w).length ≤ i := by simp [Nat.min_eq_left fit]; omega
      rw [List.getElem_append_right beyond]
      simp [fields,src,result,hi,Nat.min_eq_left (by omega : i ≤ 4),take]
  have padding (m : Nat) : little (List.replicate m 0) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simpa [little,List.replicate_succ] using congrArg (128*·) ih
  change little fields = _
  rw [bytes]
  simp only [little,List.foldr_append]
  rw [show (List.replicate (5-w) (0 : UInt8)).foldr (fun b v => b.toNat%128+128*v) 0 = 0 from padding _]

private def byteAt (f : Frame 56) (r : Fin 7) : UInt8 :=
  ⟨(BitVec.ofBoolListLE (List.ofFn (fun i : Fin 8 => f (wire r i)))).cast (by simp)⟩

private theorem byteAt_eq (s : File) : byteAt (pack (bits s)) = s := by
  funext r
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byteAt, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,hi,dite_true,Option.getD_some]
  change view (pack (bits s)) r (⟨i,hi⟩ : Fin 8) = _
  rw [view_pack]; rfl

def inputFrame (bs : List UInt8) : Frame 56 := pack (bits (input bs))

/-- Packed ages use all eight bits of the first row, without ULEB decoding. -/
def firstByte (f : Frame 56) := byteAt f 0

theorem firstByte_eq (bs : List UInt8) : firstByte (inputFrame bs) = bs.headD 0 := by
  rw [firstByte,inputFrame,byteAt_eq]
  cases bs <;> rfl

theorem input_pin (bs : List UInt8) (j : Fin 56) : inputFrame bs j =
    (if j.val/8 < 5 then bs[j.val/8]?.getD 0 else if j.val/8 = 6 then
      (2^(min bs.length 5)-1).toUInt8 else 0).toBitVec.getLsbD (j.val%8) := by
  change (if j.val/8 < 5 then bs[j.val/8]?.getD 0 else if (⟨j.val/8, _⟩ : Fin 7) = 6 then present bs else (0 : UInt8)).toBitVec.getLsbD _ = _
  simp only [Fin.ext_iff]; rfl

/-- The output consists of 32 payload bits and an unsigned cursor in
row five. Its top three payload overflow bits are checked by the body. -/
def output (f : Frame 56) : Nat × Nat := (payload (byteAt f), (byteAt f 5).toNat)

private def packet (bs : List UInt8) : Option (Nat × Nat) := do
  let w ← size 5 0 bs
  let v := little (bs.take w)
  guard (v < 2^32)
  return (v,w)

theorem body_eq (bs : List UInt8) : (run body (inputFrame bs)).map output = packet bs := by
  unfold body inputFrame checked packet
  rw [lower_correct,eval,digits_eq,width_input (room := by decide),List.drop_zero]
  cases h : size 5 0 bs with
  | none => rfl
  | some w =>
    obtain ⟨_,fit,hw⟩ := size_bounds 5 0 w bs h
    simp only [Nat.zero_add] at fit hw
    simp only [Option.map_some,Option.bind_some,zero_eq,(byteFlags _).2.2,decide_eq_true_eq,wordLimit,payload_eq bs w hw fit]
    by_cases valid : little (bs.take w) < 4294967296
    · simp [valid,guard,eval,output,byteAt_eq,payload_eq bs w hw fit,result,show ¬(5 : Fin 7).val < 5 by decide,
        Nat.mod_eq_of_lt (by omega : w < 256)]
    · simp [valid,eval,guard,failure]

def read (bs : List UInt8) : Option (Nat × List UInt8) :=
  ((run body (inputFrame bs)).map output).map fun p => (p.1,bs.drop p.2)

private def packed (bs : List UInt8) := (packet bs).map fun p => (p.1,bs.drop p.2)

@[csimp] private theorem read_packed : read = packed := by
  funext bs
  rw [read,body_eq,packed]

theorem read_eq : read = ReleaseBatch.u32 := by
  funext bs
  have spec := size_source 5 0 bs
  have source : sourceDigits 5 0 bs = ReleaseBatch.readDigits 5 bs := by
    cases h : ReleaseBatch.readDigits 5 bs with
    | none => simp [sourceDigits,h]
    | some p => obtain ⟨v,r⟩ := p; simp [sourceDigits,h,guard]
  rw [source] at spec
  simp only [read,body_eq,packet,ReleaseBatch.u32,← spec]
  cases h : size 5 0 bs with
  | none => rfl
  | some w => by_cases good : little (bs.take w) < 4294967296 <;> simp [Option.filter,good,guard,failure]

/-- Address of payload bit i in the normalized scalar packet. -/
def valuePin (i : Fin 35) : Fin 56 := wire (src (i.val/7)) (⟨i.val%7,by omega⟩ : Fin 8)

private theorem byteAt_pin (f : Frame 56) (r : Fin 7) (i : Fin 8) :
    (byteAt f r).toBitVec.getLsbD i.val = f (wire r i) := by
  simp only [byteAt,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,i.isLt,dite_true,Option.getD_some]

private theorem little_bit (bs : List UInt8) (i : Nat) (hi : i < 7*bs.length) :
    (little bs).testBit i = (bs[i/7]'(by omega)).toNat.testBit (i%7) := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    have low : b.toNat%128 < 2^7 := Nat.mod_lt _ (by decide)
    change (b.toNat%128+2^7*little bs).testBit i = _
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ low]
    by_cases small : i < 7
    · simp only [small,if_true,show i/7=0 by omega,Nat.mod_eq_of_lt small,List.getElem_cons_zero]
      change (b.toNat % 2^7).testBit i = _
      rw [Nat.testBit_mod_two_pow _ 7 i]
      simp [small]
    · have bound : i-7 < 7*bs.length := by simp only [List.length_cons,Nat.mul_add] at hi; omega
      have index : i/7 = (i-7)/7+1 := by omega
      simp only [small,if_false,ih (i-7) bound,index,List.getElem_cons_succ,show (i-7)%7=i%7 by omega]

theorem valuePin_eq (f : Frame 56) (i : Fin 35) :
    f (valuePin i) = (output f).1.testBit i.val := by
  let bytes := (List.range 5).map fun r => byteAt f (src r)
  have pos : i.val/7 < 5 := by omega
  have eq := little_bit bytes i.val (by simp [bytes])
  change _ = (little bytes).testBit i.val
  rw [eq]
  simp only [bytes,List.getElem_map,List.getElem_range]
  exact (byteAt_pin f (src (i.val/7)) ⟨i.val%7,by omega⟩).symm

theorem source_cursor (bs : List UInt8) : (run body (inputFrame bs)).map output =
    (ReleaseBatch.u32 bs).map (fun p => (p.1,bs.length-p.2.length)) := by
  rw [← read_eq,read,body_eq]
  cases val : packet bs with
  | none => rfl
  | some p =>
    obtain ⟨v,w⟩ := p
    simp only [Option.map_some,List.length_drop]
    have fit : w ≤ bs.length := by
      unfold packet at val
      cases h : size 5 0 bs with
      | none => simp [h] at val
      | some x =>
        obtain ⟨_,bound,_⟩ := size_bounds 5 0 x bs h
        simp [h,guard] at val
        split at val <;> simp_all [failure]
    congr 2
    omega

#guard (run body (inputFrame [128,1,255])).map output == some (128,2)
#guard (run body (inputFrame [255,255,255,255,15])).map output == some (4294967295,5)
#guard (run body (inputFrame [128,0])).isNone
#guard (run body (inputFrame [128,128,128,128,16])).isNone
#guard (run body (inputFrame [128,128,128,128,128,1])).isNone
#guard (run body (inputFrame [128])).isNone

end RegScript.NanoBase.Uleb.Packet
