import RegScript.Nano.Values.FieldRows

namespace RegScript.NanoBase.WalkFields
open OperandFrame CandidateProbe VM ControlBranch

theorem joined_eq (f : Frame (Width+Width)) (a b shift out : Nat)
    (asize : (valueOf left f).length=a) (bsize : (valueOf right f).length=b)
    (acap : a≤520) (bcap : b≤520) (outCap : out≤520) (fits : unsigned (valueOf right f)<2^shift) :
    (fun k => (joined a b shift out k).read f)=BankProgram.encodeValue 520
      (bigEndian (unsigned (valueOf left f)*2^shift+unsigned (valueOf right f)) out) := by
  let v := unsigned (valueOf left f)*2^shift+unsigned (valueOf right f)
  let data := fun i j => if outputNumber out i j<shift then numeric right b (outputNumber out i j)
    else numeric left a (outputNumber out i j-shift)
  have length : (bigEndian v out).length=out := by simp [bigEndian]
  rw [←length] at outCap
  have map_ := row_eq (bigEndian v out) outCap data f (by
    intro i hi j hj
    rw [outputBit v out i j (length ▸ hi) hj]
    dsimp only [data,v]
    rw [Nat.mul_comm (unsigned _) (2^shift),Nat.testBit_two_pow_mul_add _ fits]
    change Source.read f (if outputNumber out i j<shift then _ else _)=if outputNumber out i j<shift then _ else _
    by_cases low : outputNumber out i j<shift
    · simp only [if_pos low];exact numericBit _ _ _ _ bsize bcap
    · simp only [if_neg low];exact numericBit _ _ _ _ asize acap)
  rw [length] at map_;exact map_

private theorem noLiteralTrue (side : Layout Width (Width+Width)) (size bit : Nat) :
    numeric side size bit ≠ .literal true := by
  unfold numeric payload
  split
  · split <;> simp
  · simp

private theorem zeroList (t : Layout (Width+Width) m) (side : Layout Width (Width+Width)) (f : Frame m)
    (size : Nat) (bits : List Nat) (next : Plan m) (len : (valueOf side (t.get f)).length=size) (room : size≤520) :
    let check := fun i (tail : Plan m) => match numeric side size i with
      | .pin p => Plan.branch (t.pin p) WalkValue.fail tail
      | .literal _ => tail
    eval (bits.foldr check next) f=if ∀ j∈bits,(unsigned (valueOf side (t.get f))).testBit j=false then eval next f else none := by
  dsimp only
  induction bits with
  | nil => simp
  | cons bit rest ih =>
    simp only [List.foldr_cons,List.mem_cons,forall_eq_or_imp]
    let value := (unsigned (valueOf side (t.get f))).testBit bit
    have digit := numericBit side (t.get f) size bit len room
    cases h : numeric side size bit with
    | literal b =>
      have zero : b=false := by cases b with | false => rfl | true => exact False.elim (noLiteralTrue _ _ _ h)
      have num : value=false := digit.symm.trans (by rw [h];exact zero)
      rw [show (unsigned (valueOf side (t.get f))).testBit bit=false from num];simp only [true_and];exact ih
    | pin p =>
      have num : value=f (t.pin p) := digit.symm.trans (by rw [h];rfl)
      rw [show (unsigned (valueOf side (t.get f))).testBit bit=f (t.pin p) from num]
      cases flag : f (t.pin p) with
      | false => simp only [eval,flag,Bool.false_eq_true,if_false,true_and];exact ih
      | true => simp only [eval,flag,if_true,Bool.true_eq_false,false_and,if_false,WalkValue.fail,run]

theorem zeroAbove_eq (t : Layout (Width+Width) m) (side : Layout Width (Width+Width)) (f : Frame m)
    (size limit : Nat) (next : Plan m) (len : (valueOf side (t.get f)).length=size) (room : size≤520) :
    eval (zeroAbove t side size limit next) f=
      if unsigned (valueOf side (t.get f))<2^limit then eval next f else none := by
  unfold zeroAbove
  apply (zeroList t side f size ((List.range (8*size)).drop limit) next len room).trans
  let a := unsigned (valueOf side (t.get f))
  have small : a<2^(8*size) := by rw [Nat.pow_mul,←len];exact unsigned_lt _
  have mem (j : Nat) : j∈(List.range (8*size)).drop limit ↔ limit≤j ∧ j<8*size := by
    constructor
    · intro hit;obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hit
      simp at hk ⊢;omega
    · rintro ⟨lo,hi⟩
      apply List.mem_iff_getElem.mpr;refine ⟨j-limit,by simp;omega,?_⟩;simp;omega
  have bound : (∀ j∈(List.range (8*size)).drop limit,a.testBit j=false) ↔ a<2^limit := by
    constructor
    · intro all;apply Nat.lt_pow_two_of_testBit;intro j used
      by_cases fits : j<8*size
      · exact all j ((mem j).mpr ⟨used,fits⟩)
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))
    · intro fits j is_
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) ((mem j).mp is_).1))
  change (if ∀ j∈_,a.testBit j=false then _ else _)=(if a<2^limit then _ else _)
  by_cases yes : a<2^limit
  · rw [if_pos yes,if_pos (bound.mpr yes)]
  · rw [if_neg yes,if_neg (fun h => yes (bound.mp h))]

end RegScript.NanoBase.WalkFields
