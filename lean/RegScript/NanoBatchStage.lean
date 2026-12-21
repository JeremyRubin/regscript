import RegScript.Nano.Batch.Visits

namespace RegScript.NanoBase.WalkBatch
open ControlBranch CandidateProbe

private theorem compareBits (slot : Layout w m) (v : Nat) (yes no : Plan m) (f : Frame m) (xs : List (Fin w)) :
    eval (xs.foldr (fun i b => if v.testBit i.val then .branch (slot.pin i) b no else .branch (slot.pin i) no b) yes) f =
      if ∀ i∈xs,f (slot.pin i)=v.testBit i.val then eval yes f else eval no f := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    cases h : v.testBit i.val <;> cases b : f (slot.pin i) <;>
      simp [List.foldr_cons,eval,h,b,ih]

theorem equalWord_eq (slot : Layout k m) (v : Nat) (yes no : Plan m) (f : Frame m) (cap : v<2^k) :
    eval (equalWord slot v yes no) f=
      if TapeInvocation.readWord f slot.pin=v then eval yes f else eval no f := by
  rw [equalWord,compareBits]
  simp only [List.mem_finRange,forall_const]
  have same : (∀ i,f (slot.pin i)=v.testBit i.val) ↔ TapeInvocation.readWord f slot.pin=v := by
    constructor
    · intro h
      have eq : bits (slot.get f)=BitVec.ofNat k v := by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        rw [bits_at _ ⟨j,hj⟩,BitVec.getLsbD_ofNat]
        simp only [hj,decide_true,Bool.true_and];exact h ⟨j,hj⟩
      change (bits (slot.get f)).toNat=_
      rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap]
    · intro h i
      rw [←h]
      exact (bits_at (slot.get f) i).symm
  simp only [same]

attribute [local irreducible] argument header

/-- A visit examines every physical byte once. Only the active cursor
can run a record or argument, and its two live nibbles select the phase. -/
theorem stage_eq (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (arities routines ids count off finish : Nat) (f : Frame m) (cap : off<2^32) :
    let curr := TapeInvocation.readWord f (byteCursor p.scratch).pin
    let argc := TapeInvocation.readWord f (argumentCount p.scratch).pin
    let dst := TapeInvocation.readWord f (destination p.scratch).pin
    eval (stage p fee call arities routines ids count off finish) f =
      if curr=off then
        if dst≤argc then
          if dst=argc then eval (header p fee call arities routines off finish) f
          else eval (argument p fee call ids count off finish dst argc) f
        else none
      else some f := by
  dsimp only
  rw [stage,equalWord_eq _ _ _ _ _ cap]
  split
  · let argc := TapeInvocation.readWord f (argumentCount p.scratch).pin
    let dst := TapeInvocation.readWord f (destination p.scratch).pin
    have fits : argc≤15 := by
      have := (bits ((argumentCount p.scratch).get f)).isLt
      change (bits ((argumentCount p.scratch).get f)).toNat≤15
      omega
    rw [TapeInvocation.selectWord _ _ argc _ _ rfl fits]
    change (if dst≤argc then eval (if dst=argc then _ else _) f else none) = _
    by_cases valid : dst≤argc
    · rw [if_pos valid,if_pos valid]
      change eval (if dst=argc then header p fee call arities routines off finish else argument p fee call ids count off finish dst argc) f =
        if dst=argc then eval (header p fee call arities routines off finish) f else eval (argument p fee call ids count off finish dst argc) f
      by_cases eq : dst=argc <;> simp only [eq,if_true,if_false] <;> rfl
    · rw [if_neg valid,if_neg valid]
  · rfl

end RegScript.NanoBase.WalkBatch
