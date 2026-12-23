import RegScript.Nano.Walk.Value
import RegScript.Nano.Segments.LiteralRow

namespace RegScript.NanoBase.WalkEqual
open OperandFrame CandidateProbe ControlBranch

private def requireSame (a b : Fin m) : Body m :=
  .branch a (.branch b .skip .reject) (.branch b .reject .skip)

private theorem requireSame_eq (a b : Fin m) (f : Frame m) :
    run (requireSame a b) f=if f a=f b then some f else none := by
  cases ha : f a <;> cases hb : f b <;> simp [requireSame,run,ha,hb]

private def comparePins (left right : Fin n → Fin m) : List (Fin n) → Body m
  | [] => .skip
  | i::is => .seq (requireSame (left i) (right i)) (comparePins left right is)

private theorem comparePins_eq (left right : Fin n → Fin m) (is : List (Fin n)) (f : Frame m) :
    run (comparePins left right is) f=if ∀ i∈is,f (left i)=f (right i) then some f else none := by
  induction is with
  | nil => simp [comparePins,run]
  | cons i is ih =>
    rw [comparePins,run,requireSame_eq]
    by_cases bit : f (left i)=f (right i)
    · simp [bit,ih]
    · simp [bit]

private def payload (r : Layout Width m) {n : Nat} (fits : n≤520) (i : Fin (8*n)) : Fin m :=
  r.pin ⟨11+i.val,by have := i.isLt;change _<4171;omega⟩

def compare (left right : Layout Width m) (n : Nat) (fits : n≤520) : Body m :=
  comparePins (payload left fits) (payload right fits) (List.finRange (8*n))

theorem row_byte (r : Layout Width m) (f : Frame m) (j : Nat) (inside : j<(valueOf r f).length)
    (k : Fin 8) (bound : j<520) :
    (valueOf r f)[j].toBitVec.getLsbD k.val = f (r.pin ⟨11+8*j+k.val,by have := k.isLt;change _<4171;omega⟩) := by
  let v := bits (r.get f)
  have eq : valueOf r f=ValueProgram.read v := (ValueProgram.read_frame _).symm
  simp only [eq,ValueProgram.read,List.getElem_ofFn,BitVec.getLsbD_extractLsb',k.isLt,decide_true,Bool.true_and]
  exact bits_at _ ⟨_,_⟩

theorem compare_eq (left right : Layout Width m) (f : Frame m) (n : Nat) (fits : n≤520)
    (lenX : (valueOf left f).length=n) (lenY : (valueOf right f).length=n) :
    run (compare left right n fits) f = if valueOf left f=valueOf right f then some f else none := by
  have equiv : (∀ i : Fin (8*n),f (payload left fits i)=f (payload right fits i)) ↔ valueOf left f=valueOf right f := by
    constructor
    · intro h
      apply List.ext_getElem (lenX.trans lenY.symm)
      intro j x y
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have room : j<520 := by omega
      rw [row_byte left f j x ⟨k,hk⟩ room,row_byte right f j y ⟨k,hk⟩ room]
      simpa only [payload,Nat.add_assoc] using h ⟨8*j+k,by omega⟩
    · intro same i
      let j := i.val/8
      let k : Fin 8 := ⟨i.val%8,Nat.mod_lt _ (by decide)⟩
      have inside : j<n := by have := i.isLt;unfold j;omega
      have address : 11+8*j+k.val=11+i.val := by dsimp [j,k];omega
      have h := congrArg (fun (b : UInt8) => b.toBitVec.getLsbD k.val)
        (show (valueOf left f)[j]'(by omega)=(valueOf right f)[j]'(by omega) from by simp [same])
      rw [row_byte left f j (by omega) k (by omega),row_byte right f j (by omega) k (by omega)] at h
      simpa only [payload,Fin.mk.injEq,address] using h
  rw [compare,comparePins_eq]
  simp only [List.mem_finRange,true_implies,equiv]

def finish (left right : Layout Width m) (fee : Nat → Body m) : Plan m :=
  .word (rowSize left.pin) 520 fun nx => .word (rowSize right.pin) 520 fun ny =>
    (Plan.action (fee (VM.units (max nx ny)))).seq
      (if fit : nx=ny ∧ nx≤520 then .action (compare left right nx fit.2) else WalkValue.fail)

theorem finish_eq (left right : Layout Width m) (fee : Nat → Body m) (f : Frame m)
    (x y : Bytes) (lx : valueOf left f=x) (ry : valueOf right f=y)
    (bx : x.length≤520) (by_ : y.length≤520)
    (keep : ∀ g,run (fee (VM.units (max x.length y.length))) f=some g →
      valueOf left g=x ∧ valueOf right g=y) :
    eval (finish left right fee) f =
      (run (fee (VM.units (max x.length y.length))) f).bind (fun g => if x=y then some g else none) := by
  have word (p : Fin 10 → Fin m) (k : Nat → Plan m) :
      eval (.word p 520 k) f=if number f p≤520 then eval (k (number f p)) f else none := rfl
  rw [finish,word,value_length,lx,if_pos bx,word,value_length,ry,if_pos by_]
  simp only [eval]
  cases paid : run (fee (VM.units (max x.length y.length))) f with
  | none => rfl
  | some g =>
    obtain ⟨leftValue,rightValue⟩ := keep g paid
    simp only [Option.bind_some]
    by_cases sizes : x.length=y.length
    · rw [dif_pos ⟨sizes,bx⟩]
      exact (compare_eq left right g x.length bx (by rw [leftValue]) (by rw [rightValue,sizes])).trans
        (by rw [leftValue,rightValue])
    · have different : x≠y := fun e => sizes (congrArg List.length e)
      rw [dif_neg (fun h => sizes h.1),if_neg different]
      rfl

/-- The low header nibble is a source. The right side is either a
second selector, a short literal, or an escaped literal of 127–255 bytes. -/
def plan (state : Layout (StoreFrame.size bs cs) m) (short : 8≤bs) (src : Layout n m) (code : UlebSelect.BytePins n)
    (left right : Layout Width m) (fee : Nat → Body m) (dst pc len : Nat) : Plan m :=
  let wire := fun pc i => src.pin (code pc i)
  let done_ := finish left right fee
  WalkValue.source state left short fee dst (.word (wire (pc+1)) 255 fun selector =>
    if selector=255 then
      if len<3 then WalkValue.fail else .word (wire (pc+2)) 255 (fun count =>
        if 3+count=len then
          (Plan.action (src.load right (LiteralRow.pins code (pc+3) count) (List.finRange Width))).seq done_
        else WalkValue.fail)
    else if selector ≥ 128 then
      if 2+(selector-128)=len then
        (Plan.action (src.load right (LiteralRow.pins code (pc+2) (selector-128)) (List.finRange Width))).seq done_
      else WalkValue.fail
    else if len=2 then WalkValue.source state right short fee selector done_ else WalkValue.fail)

end RegScript.NanoBase.WalkEqual
