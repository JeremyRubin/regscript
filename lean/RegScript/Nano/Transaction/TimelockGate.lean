import RegScript.Nano.Transaction.TimelockNumber
import RegScript.Nano.Walk.Payload

namespace RegScript.NanoBase.TimelockCompare
open ControlBranch CandidateProbe

/-- Enforce the signed-magnitude boundary on the actual last two bytes.
The caller limits live width to five before entering this gate. -/
def gate (bytes : Nat → BytePins m) (n : Nat) (k : Plan m) : Plan m :=
  if n=0 then k else .word (bytes (n-1)) 127 fun high => if high≠0 then k
    else if n=1 then WalkValue.fail else .branch (bytes (n-2) 7) k WalkValue.fail

private theorem sign (b : UInt8) : b.toBitVec.getLsbD 7 = decide (128≤b.toNat) := by
  change b.toNat.testBit 7=_
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (b.toNat / 128 % 2 = 1) = _
  have := b.toNat_lt
  by_cases h : 128≤b.toNat <;> simp [h,show b.toNat/128%2=1 ↔ 128≤b.toNat by omega]

private theorem gate_last (bytes : Nat → BytePins m) (n : Nat) (high : UInt8) (prior : Bool) (k : Plan m) (f : Frame m)
    (nonempty : 0<n) (source : octet f (bytes (n-1))=high)
    (second : n≠1 → f (bytes (n-2) 7)=prior) :
    eval (gate bytes n k) f=if high.toNat<128 ∧ (high≠0 ∨ n≠1 ∧ prior) then eval k f else none := by
  rw [gate,if_neg (by omega)]
  change (if (octet f (bytes (n-1))).toNat≤127 then
    eval (if (octet f (bytes (n-1))).toNat≠0 then k else if n=1 then WalkValue.fail
      else .branch (bytes (n-2) 7) k WalkValue.fail) f else none)=_
  rw [source]
  have bound : high.toNat≤127 ↔ high.toNat<128 := by omega
  have zero : high.toNat≠0 ↔ high≠0 := by simp [←UInt8.toNat_inj]
  simp only [bound,zero]
  by_cases hi : high.toNat<128
  · by_cases nz : high≠0
    · simp [hi,nz]
    · by_cases only : n=1
      · simp [hi,nz,only]; rfl
      · simp only [hi,nz,if_true,if_false,only,true_and,false_or]
        change (if f (bytes (n-2) 7) then eval k f else none)=_
        rw [second only]; simp [only]
  · simp [hi]

private theorem gate_single (bytes : Nat → BytePins m) (b : UInt8) (k : Plan m) (f : Frame m)
    (input : octet f (bytes 0)=b) : eval (gate bytes 1 k) f=
      if (magnitude [b]).isSome then eval k f else none := by
  rw [gate_last bytes 1 b false k f (by decide) input (by simp)]
  by_cases h : b.toNat<128 ∧ b≠0 <;> simp [magnitude,h]

private theorem gate_many (bytes : Nat → BytePins m) (xs : Bytes) (top prev : UInt8) (rest : Bytes)
    (shape : xs.reverse=top::prev::rest) (short : xs.length≤5) (k : Plan m) (f : Frame m)
    (last : octet f (bytes (xs.length-1))=top) (before : octet f (bytes (xs.length-2))=prev) :
    eval (gate bytes xs.length k) f=if (magnitude xs).isSome then eval k f else none := by
  have size := congrArg List.length shape
  simp only [List.length_reverse,List.length_cons] at size
  have hi : f (bytes (xs.length-2) 7)=decide (128≤prev.toNat) :=
    (octet_at f (bytes (xs.length-2)) 7).symm.trans ((congrArg (fun b : UInt8 => b.toBitVec.getLsbD 7) before).trans (sign prev))
  rw [gate_last bytes xs.length top _ k f (by omega) last (fun _ => hi)]
  by_cases ok : top.toNat<128 ∧ (top≠0 ∨ 128≤prev.toNat) <;>
    simp [magnitude,short,shape,show xs.length≠1 by omega,ok]

theorem gate_eq (bytes : Nat → BytePins m) (xs : Bytes) (short : xs.length≤5) (k : Plan m) (f : Frame m)
    (input : ∀ i (h : i<xs.length),octet f (bytes i)=xs[i]) :
    eval (gate bytes xs.length k) f=if (PolicyNumber.timelockAmount xs).isSome then eval k f else none := by
  rw [←magnitude_eq]
  cases h : xs.reverse with
  | nil => have empty : xs=[] := by simpa using h
           subst xs; rfl
  | cons top tail =>
    cases tail with
    | nil =>
      have back := congrArg List.reverse h
      have eq : xs=[top] := by simpa using back
      subst xs; exact gate_single bytes top k f (input 0 (by simp))
    | cons prev rest =>
      have size := congrArg List.length h
      simp only [List.length_reverse,List.length_cons] at size
      have at_ (i : Nat) (ok : i<xs.reverse.length) : octet f (bytes (xs.length-1-i))=xs.reverse[i] := by
        rw [List.getElem_reverse]; exact input _ (by simp at ok; omega)
      have end_ := at_ 0 (by rw [h]; simp)
      have prior := at_ 1 (by rw [h]; simp)
      simp only [h,List.getElem_cons_zero,List.getElem_cons_succ,Nat.sub_zero] at end_ prior
      apply gate_many bytes xs top prev rest h short k f end_
      exact show octet f (bytes (xs.length-2))=prev from by simpa [Nat.sub_sub] using prior

end RegScript.NanoBase.TimelockCompare
