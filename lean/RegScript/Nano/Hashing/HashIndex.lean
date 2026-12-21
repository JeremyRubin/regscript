import RegScript.Nano.Hashing.NodeHash
import RegScript.Nano.Control.TapeInvocation
import RegScript.CValueFields

namespace RegScript.NanoBase.WalkHashOps
open VM OperandFrame CandidateProbe ControlBranch

private def digit (r : Layout Width m) (pos : Nat) (i : Fin 8) : Fin m :=
  r.pin ⟨11+8*(pos%520)+i.val,by have := i.isLt;change _<4171;omega⟩

private theorem digit_eq (r : Layout Width m) (f : Frame m) (xs : Bytes) (value : valueOf r f=xs)
    (fit : xs.length≤520) (pos : Nat) (live : pos<xs.length) : TapeInvocation.readWord f (digit r pos)=xs[pos].toNat := by
  have room : pos<520 := by omega
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i ok
  rw [bits_at _ ⟨i,ok⟩]
  have read := WalkEqual.row_byte r f pos (value ▸ live) ⟨i,ok⟩ room
  subst xs
  simpa only [digit,Nat.mod_eq_of_lt room] using read.symm

open Classical in
private theorem noDigit (r : Layout Width m) (f : Frame m) (xs : Bytes) (value : valueOf r f=xs) (fit : xs.length≤520)
    (next : Plan m) (ix : List Nat) (valid : ∀ j∈ix,j<xs.length) :
    eval (ix.foldr (fun i tail => .word (digit r i) 0 fun _ => tail) next) f=
      if ∀ i (h : i∈ix),xs[i]'(valid _ h)=0 then eval next f else none := by
  induction ix with
  | nil => simp
  | cons i tail ih =>
    have h := valid i (by simp)
    rw [List.foldr_cons]
    change (if TapeInvocation.readWord f (digit r i)≤0 then _ else none)=_
    rw [digit_eq r f xs value fit i h]
    have joined : (∀ j (hj : j∈i::tail),xs[j]'(valid j hj)=0) ↔ xs[i]=0 ∧ (∀ j (hj : j∈tail),xs[j]'(valid j (by simp [hj]))=0) := by
      constructor
      · intro all;exact ⟨all i (by simp),fun k mem => all k (by simp [mem])⟩
      · rintro ⟨first,rest⟩ j hj;rcases List.mem_cons.mp hj with eq|used
        · subst j;exact first
        · exact rest j used
    rw [propext joined]
    by_cases zero : xs[i]=0
    · rw [zero,if_pos (by decide : (0:UInt8).toNat≤0),ih (fun j h => valid j (by simp [h]))]
      simp
    · have no : ¬xs[i].toNat≤0 := by intro bound;apply zero;apply UInt8.toNat_inj.mp;change xs[i].toNat=0;omega
      simp [no,zero]

private theorem uZero (xs : Bytes) : unsigned xs=0 ↔ ∀ i (h : i<xs.length),xs[i]=0 := by
  induction xs with
  | nil => simp [unsigned]
  | cons b tail ih =>
    rw [unsigned_cons,Nat.add_eq_zero_iff,Nat.mul_eq_zero]
    simp only [Nat.ne_of_gt (Nat.pow_pos (by decide : 0<256) (n:=tail.length)),or_false,ih]
    constructor
    · rintro ⟨b0,rest⟩ i hi
      cases i with
      | zero => exact UInt8.toNat_inj.mp b0
      | succ i => exact rest i (by simpa using hi)
    · intro all
      exact ⟨congrArg UInt8.toNat (all 0 (by simp)),fun i h => all (i+1) (by simp;omega)⟩

private theorem fitsDigits (xs : Bytes) (k : Nat) : unsigned xs<256^k ↔
    ∀ i (h : i<xs.length-k),xs[i]'(by omega)=0 := by
  let cut := xs.length-k
  let hi := xs.take cut
  let lo := xs.drop cut
  have len : hi.length=cut := by simp [hi,cut]
  have fits : lo.length≤k := by simp [lo,cut];omega
  have split : unsigned xs=unsigned hi*256^lo.length+unsigned lo := by rw [←unsigned_append,List.take_append_drop]
  have high : unsigned xs<256^k ↔ unsigned hi=0 := by
    by_cases small : xs.length≤k
    · have ok := Nat.lt_of_lt_of_le (unsigned_lt xs) (Nat.pow_le_pow_right (by decide) small)
      rw [iff_true_left ok];simp [hi,cut,Nat.sub_eq_zero_of_le small,unsigned]
    · have lower : lo.length=k := by simp [lo,cut];omega
      have low := unsigned_lt lo
      rw [lower] at low
      rw [split,lower]
      constructor
      · intro h;apply Classical.byContradiction;intro nz
        have ge := Nat.mul_le_mul_right (256^k) (show 1≤unsigned hi by omega)
        rw [Nat.one_mul] at ge;omega
      · intro h;simpa only [h,Nat.zero_mul,Nat.zero_add] using low
  rw [high,uZero]
  constructor
  · intro h i ok
    exact (List.getElem_take ..).symm.trans (h i (by rw [len];exact ok))
  · intro h i ok
    rw [List.getElem_take];exact h i (by rw [len] at ok;exact ok)

theorem allZero_eq (r : Layout Width m) (f : Frame m) (xs : Bytes) (value : valueOf r f=xs)
    (fit : xs.length≤520) (k : Nat) (next : Plan m) :
    eval (allZero r (xs.length-k) next) f=if unsigned xs<256^k then eval next f else none := by
  classical
  change eval ((List.range (xs.length-k)).foldr (fun i t => .word (digit r i) 0 fun _ => t) next) f=_
  rw [noDigit r f xs value fit next (List.range (xs.length-k)) (fun i h => by rw [List.mem_range] at h;omega)]
  simp only [List.mem_range,fitsDigits]

/-- CHAIN stores its stop counter in one byte. A wider start fails
before the first hash; leading zero padding remains acceptable. -/
theorem lowByte_eq (r : Layout Width m) (f : Frame m) (xs : Bytes) (value : valueOf r f=xs)
    (fit : xs.length≤520) (next : Nat → Plan m) :
    eval (lowByte r xs.length next) f=if unsigned xs<256 then eval (next (unsigned xs)) f else none := by
  by_cases nil : xs.length=0
  · have empty := List.length_eq_zero_iff.mp nil
    rw [empty];rfl
  · rw [lowByte,if_neg nil,allZero_eq r f xs value fit 1]
    simp only [Nat.pow_one]
    by_cases small : unsigned xs<256
    · simp only [if_pos small]
      have bound : xs.length-1<xs.length := by omega
      have last := congrArg UInt8.toNat (bigEndian_byte (unsigned xs) xs.length (xs.length-1) bound)
      simp only [bigEndian_unsigned,Nat.sub_self,Nat.mul_zero,Nat.shiftRight_zero,UInt8.toNat_ofNat',Nat.reducePow,Nat.mod_eq_of_lt small] at last
      apply TapeInvocation.selectWord
      · exact (digit_eq r f xs value fit _ bound).trans last
      · omega
    · simp only [if_neg small]

end RegScript.NanoBase.WalkHashOps
