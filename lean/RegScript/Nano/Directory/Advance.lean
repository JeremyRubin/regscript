import RegScript.Nano.Circuit.BitFacts
import RegScript.Nano.Storage.PinnedWord
import RegScript.Nano.Directory.Limit

namespace RegScript.NanoBase.DirectoryAdvance
open Std.Tactic.BVDecide CandidateProbe

abbrev Word := BVExpr 32
private def wide (x : Word) : BVExpr 33 := .append (.const 0#1) x rfl
private def extend (x : BVExpr 33) : BVExpr 34 := .append (.const 0#1) x rfl

/-- Advance an unsigned byte cursor by an unsigned field or routine
length. Both the addition and comparison preserve overflow. -/
def stage (pos step stop : Word) : BVExpr 33 :=
  let endPos := BVExpr.bin (wide pos) .add (wide step)
  let check := BVExpr.bin (extend (wide stop)) .add (.bin (.un .not (extend endPos)) .add (.const 1))
  .append (.un .not (.extract 33 1 check)) (.extract 0 32 endPos) rfl

def observe (v : BitVec 33) := if v.getLsbD 32 then some (v.extractLsb' 0 32).toNat else none

theorem stage_eq (pos step stop : Word) (a : BVExpr.Assignment) :
    observe ((stage pos step stop).eval a) =
      let finish := (pos.eval a).toNat+(step.eval a).toNat
      if finish ≤ (stop.eval a).toNat then some finish else none := by
  let x := pos.eval a
  let y := step.eval a
  let z := stop.eval a
  have exactSum : (((0#1 ++ x) + (0#1 ++ y)) : BitVec 33).toNat = x.toNat+y.toNat := by
    have hx := x.isLt; have hy := y.isLt
    rw [BitVec.toNat_add,BitVec.toNat_append,BitVec.toNat_append]
    simp only [show (0#1).toNat=0 by decide,Nat.zero_shiftLeft,Nat.zero_or]
    rw [Nat.mod_eq_of_lt (by omega)]
  have compare : ((stage pos step stop).eval a).getLsbD 32 =
      (((0#1 ++ x) + (0#1 ++ y)) : BitVec 33).ule (0#1 ++ z) := by
    simp only [stage,wide,extend,BVExpr.eval_append,BVExpr.eval_const,BVExpr.eval_un,BVExpr.eval_extract,
      BVExpr.eval_bin,BVBinOp.eval_add,BVUnOp.eval_not,x,y,z]
    rw [BitVec.getLsbD_append, if_neg (by decide), Nat.sub_self]
    exact BitFacts.noBorrow _ _
  change observe ((stage pos step stop).eval a) = if x.toNat+y.toNat≤z.toNat then _ else _
  unfold observe
  rw [compare]
  have isLE : (((0#1 ++ x) + (0#1 ++ y)) : BitVec 33).ule (0#1 ++ z) =
      decide (x.toNat+y.toNat≤z.toNat) := by
    change decide (_ ≤ _) = _
    rw [exactSum,BitVec.toNat_append]
    simp
  rw [isLE]
  split
  · rename_i ok
    have room := z.isLt
    simp only [decide_eq_true_eq] at ok
    rw [if_pos ok]
    simp only [stage,BVExpr.eval_append,BitVec.extractLsb'_append_eq_right,BVExpr.eval_extract,wide,
      BVExpr.eval_bin,BVBinOp.eval_add,BVExpr.eval_const,BitVec.extractLsb'_toNat]
    change some ((((0#1 ++ x) + (0#1 ++ y)) : BitVec 33).toNat >>> 0 % 2^32) = _ 
    rw [exactSum]
    simp only [Nat.shiftRight_zero,Nat.mod_eq_of_lt (by omega : x.toNat+y.toNat<2^32)]
    rfl
  · rename_i no; simp only [decide_eq_true_eq] at no; rw [if_neg no]

structure Ports (n : Nat) where
  position : Fin 32 → Fin n
  amount : Fin 32 → Fin n
  limit : Fin 32 → Fin n

private def pin (p : Ports n) (i : Fin 96) : Fin n :=
  if low : i.val < 32 then p.position ⟨i.val,low⟩
  else if mid : i.val < 64 then p.amount ⟨i.val-32,by omega⟩
  else p.limit ⟨i.val-64,by have := i.isLt; omega⟩

private def arg (offset : Nat) : Word := .extract offset 32 (.var (w:=96) 0)
def expression := stage (arg 0) (arg 32) (arg 64)

def body (p : Ports n) (src : Layout n frame) (scratch : Layout (Circuit.wordProgram expression).size frame)
    (out : Layout 33 frame) := PinnedWord.body (pin p) expression src scratch out

theorem body_eq (p : Ports n) (src : Layout n frame) (scratch : Layout (Circuit.wordProgram expression).size frame)
    (out : Layout 33 frame) (f : Frame frame)
    (apart : ∀ i, scratch.localPin (src.pin i) = none) (offOut : ∀ i, out.localPin (scratch.pin i) = none) :
    let read := fun pins : Fin 32 → Fin n => (PinnedWord.value pins (src.get f)).toNat
    let finish := read p.position+read p.amount
    ∃ g, run (body p src scratch out) f = some g ∧
      observe (bits (out.get g)) = (if finish ≤ read p.limit then some finish else none) ∧
      ∀ j, out.localPin j = none → scratch.localPin j = none → g j = f j := by
  let a : BVExpr.Assignment := .leaf ⟨PinnedWord.value (pin p) (src.get f)⟩
  have lane (k : Nat) (fit : k+32≤96) (i : Fin 32) :
      ((arg k).eval a).getLsbD i.val = src.get f (pin p ⟨k+i.val,by have := i.isLt; omega⟩) := by
    change ((bits (fun j => src.get f (pin p j))).extractLsb' k 32).getLsbD i.val = _
    rw [BitVec.getLsbD_extractLsb',bits_at _ ⟨_,by have := i.isLt; omega⟩]
    simp [i.isLt]
  have field (k : Nat) (fit : k+32≤96) (w : Fin 32 → Fin n)
      (same : ∀ i : Fin 32, pin p ⟨k+i.val,by have := i.isLt; omega⟩ = w i) :
      (arg k).eval a = PinnedWord.value w (src.get f) :=
    BitVec.eq_of_getLsbD_eq fun j hj =>
      (lane k fit ⟨j,hj⟩).trans ((congrArg (src.get f) (same ⟨j,hj⟩)).trans ((bits_at (fun i => src.get f (w i)) ⟨j,hj⟩).symm))
  have low := field 0 (by decide) p.position fun i => by simp [pin,i.isLt]
  have middle := field 32 (by decide) p.amount fun i => by
    have := i.isLt
    simp [pin,show ¬32+i.val<32 by omega,show 32+i.val<64 by omega]
  have high := field 64 (by decide) p.limit fun i => by
    have := i.isLt
    simp [pin,show ¬64+i.val<32 by omega,show ¬64+i.val<64 by omega]
  obtain ⟨g,ran,val,rest⟩ := PinnedWord.body_eq (pin p) expression src scratch out f apart offOut
  refine ⟨g,ran,?_,rest⟩
  change bits (out.get g) = (stage _ _ _).eval a at val
  rw [val,stage_eq,low,middle,high]

end RegScript.NanoBase.DirectoryAdvance
