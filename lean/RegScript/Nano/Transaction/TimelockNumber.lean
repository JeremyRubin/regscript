import RegScript.Nano.Transaction.TimelockCompare
import RegScript.PolicyNumberMinimal

namespace RegScript.NanoBase.TimelockCompare

/-- The final positive byte may be zero only when it protects the sign
of the preceding magnitude byte. The empty operand represents zero. -/
def magnitude (xs : Bytes) : Option Nat :=
  if xs.length≤5 then match xs.reverse with
  | [] => some 0
  | high::tail => if high.toNat<128 ∧ (high≠0 ∨ tail.head?.any (fun p => 128≤p.toNat))
      then some (VM.littleEndian xs) else none
  else none

theorem little_lt (bs : List UInt8) : VM.littleEndian bs < 2^(8*bs.length) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have := b.toNat_lt
    change b.toNat+256*VM.littleEndian bs < 2^(8*(bs.length+1))
    rw [Nat.mul_add,Nat.mul_one,Nat.pow_add]; omega

theorem little_bit (bs : List UInt8) (i : Nat) (fit : i<8*bs.length) :
    (VM.littleEndian bs).testBit i = (bs[i/8]'(by omega)).toNat.testBit (i%8) := by
  induction bs generalizing i with
  | nil => simp at fit
  | cons b bs ih =>
    change (b.toNat+2^8*VM.littleEndian bs).testBit i = _
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ b.toNat_lt]
    by_cases low : i<8
    · simp [low,Nat.div_eq_of_lt low,Nat.mod_eq_of_lt low]
    · have tail : i-8<8*bs.length := by simp at fit; omega
      have next : i/8=(i-8)/8+1 := by omega
      simp only [low,if_false,ih _ tail,next,List.getElem_cons_succ]
      congr 1; omega

private theorem order (xs : Bytes) : VM.littleEndian xs=VM.unsigned xs.reverse := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change b.toNat+256*VM.littleEndian bs=_
    rw [ih]; simp [VM.unsigned,List.reverse_cons,List.foldl_append,Nat.mul_comm,Nat.add_comm]

private theorem source (xs : Bytes) : PolicyNumber.timelockAmount xs=
    if xs.length≤5 ∧ 0≤PolicyNumber.decode xs ∧ PolicyNumber.minimal xs then some (PolicyNumber.decode xs).toNat else none := by
  by_cases short : xs.length≤5 <;> by_cases positive : 0≤PolicyNumber.decode xs <;> by_cases minimal : PolicyNumber.minimal xs <;>
    simp [PolicyNumber.timelockAmount,guard,short,positive,(PolicyNumber.minimal_iff xs).symm,minimal,failure]

theorem magnitude_eq (xs : Bytes) : magnitude xs=PolicyNumber.timelockAmount xs := by
  rw [source]
  by_cases short : xs.length≤5
  · simp only [magnitude,short,if_true,true_and]
    cases data : xs.reverse with
    | nil =>
      have empty : xs=[] := by simpa using data
      subst xs; rfl
    | cons b tail =>
      have hi : PolicyNumber.minimal xs = (b.toNat%128 != 0 || tail.head?.any fun x => 128≤x.toNat) := by simp [PolicyNumber.minimal,data]
      have mag := order xs
      simp only [VM.unsigned,data,List.foldl_cons,Nat.zero_mul,Nat.zero_add] at mag
      by_cases pos : b.toNat<128
      · have dec : PolicyNumber.decode xs=Int.ofNat (VM.littleEndian xs) := by
          simp [PolicyNumber.decode,data,Nat.mod_eq_of_lt pos,show ¬b.toNat≥128 by omega,mag]
        rw [dec,hi,Nat.mod_eq_of_lt pos]
        simp [pos,←UInt8.toNat_inj]
      · have neg : PolicyNumber.decode xs= -Int.ofNat (tail.foldl (fun n (v : UInt8) => n*256+v.toNat) (b.toNat%128)) := by
          simp [PolicyNumber.decode,data,show b.toNat≥128 by omega]
        have bad : ¬(0≤PolicyNumber.decode xs ∧ PolicyNumber.minimal xs=true) := by
          intro ⟨positive,minimal⟩
          have nonnegative : 0≤Int.ofNat (tail.foldl (fun n (v : UInt8) => n*256+v.toNat) (b.toNat%128)) := Int.natCast_nonneg _
          have zero : PolicyNumber.decode xs=0 := by rw [neg] at positive ⊢; omega
          have enc := (PolicyNumber.minimal_iff xs).mp minimal
          rw [zero,show PolicyNumber.encode 0=[] from rfl] at enc
          rw [←enc] at data; contradiction
        simp [pos,bad]
  · simp [magnitude,short]

end RegScript.NanoBase.TimelockCompare
