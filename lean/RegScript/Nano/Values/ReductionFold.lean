import RegScript.Nano.Values.ReductionCircuit
import RegScript.Nano.Walk.Bank

namespace RegScript.NanoBase.WalkReduction
open CandidateProbe OperandFrame ReleaseReduction

private def bytePins (imm : Option UInt8) (i : Nat) (k : Fin 8) : Source Width :=
  match imm with
  | some b => .literal (b.toBitVec.getLsbD k.val)
  | none => if fit : 11+8*i+k.val<Width then .pin ⟨11+8*i+k.val,fit⟩ else .literal false

private def byteAt (row : Layout Width m) (imm : Option UInt8) (i : Nat) (f : Frame m) :=
  match imm with
  | some b => some b
  | none => (valueOf row f)[i]?

private def load (row : Layout Width m) (w : Layout width m) (side : Bool)
    (imm : Option UInt8) (i : Nat) :=
  row.load (lane w side) (bytePins imm i) (List.finRange 8)

private theorem load_eq (row : Layout Width m) (w : Layout width m) (side : Bool)
    (imm : Option UInt8) (i : Nat) (f : Frame m) (b : UInt8) (free : before row w)
    (bound : i < 520) (got : byteAt row imm i f = some b) :
    ∃ g, run (load row w side imm i) f = some g ∧ bits ((lane w side).get g) = b.toBitVec ∧
      ∀ j, (lane w side).localPin j = none → g j = f j := by
  have apart : before row (lane w side) := outside_embedding _ _ _ (outside_embedding _ _ _ free)
  let word := fun k => (bytePins imm i k).read (row.get f)
  refine ⟨(lane w side).put f word,Layout.load_all _ _ apart _ _,?_,?_⟩
  · rw [Layout.get_put]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [bits_at _ ⟨j,hj⟩]
    cases imm with
    | some c => cases got; rfl
    | none =>
      change (valueOf row f)[i]? = some b at got
      have inside : i < (valueOf row f).length := by
        by_cases ok : i < (valueOf row f).length
        · exact ok
        · rw [List.getElem?_eq_none (by omega)] at got; contradiction
      have eq := (List.getElem?_eq_getElem inside).symm.trans got
      have pos : 11+8*i+j<Width := by change _<4171; omega
      rw [← Option.some.inj eq,WalkEqual.row_byte row f i inside ⟨j,hj⟩ bound]
      simp [word,bytePins,pos,Source.read,Layout.get]
  · intro j off; simp [Layout.put,off]

def one (left right : Layout Width m) (w : Layout width m) (mode : Mode)
    (imm : Option UInt8) (i : Nat) :=
  (load left w false none i).seq ((load right w true imm i).seq (update w mode))

private theorem stable (row : Layout Width m) (w : Layout width m) (f g : Frame m)
    (apart : before row w) (keep : ∀ j, w.localPin j = none → g j = f j)
    (imm : Option UInt8) (i : Nat) : byteAt row imm i g = byteAt row imm i f := by
  have eq : row.get g = row.get f := funext fun j => keep _ (apart j)
  simp only [byteAt,valueOf,eq]

private theorem sequence (a b : Body m) (f : Frame m) :
    run (.seq a b) f = (run a f).bind (run b) := by rfl

private theorem one_eq (left right : Layout Width m) (w : Layout width m) (mode : Mode)
    (imm : Option UInt8) (i : Nat) (f : Frame m) (x y : UInt8) (acc : Nat)
    (a : before left w) (b : before right w) (bound : i < 520)
    (lhs : byteAt left none i f = some x) (rhs : byteAt right imm i f = some y)
    (prev : (bits ((sum w).get f)).toNat = acc) (room : step mode acc (x,y) < 2^32) :
    ∃ g, run (one left right w mode imm i) f = some g ∧
      (bits ((sum w).get g)).toNat = step mode acc (x,y) ∧
      ∀ j, w.localPin j = none → g j = f j := by
  obtain ⟨u,readX,xval,savedX⟩ := load_eq left w false none i f x a bound lhs
  have keepX : ∀ j, w.localPin j = none → u j = f j := by
    intro j off;apply savedX;simp [lane,packet,Layout.inside,off]
  obtain ⟨v,readY,yval,savedY⟩ := load_eq right w true imm i u y b bound
    ((stable right w f u b keepX imm i).trans rhs)
  have first : before (lane w false) (lane w true) :=
    embedding_before (packet w) _ _ (by intro j;have := j.isLt;simp [Layout.slice] <;> omega)
  have low (side : Bool) : before (sum w) (lane w side) :=
    embedding_before (packet w) _ _ (by intro j;have := j.isLt;cases side <;> simp [Layout.slice] <;> omega)
  have accEq : (sum w).get v = (sum w).get f :=
    funext fun j => (savedY _ (low true j)).trans (savedX _ (low false j))
  have xEq : (lane w false).get v = (lane w false).get u := funext fun j => savedY _ (first j)
  obtain ⟨g,ran,total,keep⟩ := update_eq w mode v acc x y (by rw [accEq,prev]) (by rw [xEq,xval]) yval room
  refine ⟨g,?_,total,?_⟩
  · rw [one,sequence,readX,Option.bind_some,sequence,readY,Option.bind_some,ran]
  · intro j off
    exact (keep j off).trans ((savedY _ (by simp [lane,packet,Layout.inside,off])).trans (keepX j off))

def loop (left right : Layout Width m) (w : Layout width m) (mode : Mode)
    (imm : Option UInt8) (start len : Nat) : Body m :=
  (List.range' start len).foldr (fun i tail => (one left right w mode imm i).seq tail) .skip

private theorem fold_eq (left right : Layout Width m) (w : Layout width m) (mode : Mode)
    (imm : Option UInt8) (a : before left w) (b : before right w)
    (pairs : List (UInt8 × UInt8)) (start acc : Nat) (f : Frame m)
    (prev : (bits ((sum w).get f)).toNat = acc) (bound : acc ≤ limit start mode)
    (size : start+pairs.length ≤ 520)
    (input : ∀ i x y, pairs[i]? = some (x,y) →
      byteAt left none (start+i) f = some x ∧ byteAt right imm (start+i) f = some y) :
    ∃ g, run (loop left right w mode imm start pairs.length) f = some g ∧
      (bits ((sum w).get g)).toNat = pairs.foldl (step mode) acc ∧
      ∀ j, w.localPin j = none → g j = f j := by
  induction pairs generalizing start acc f with
  | nil => exact ⟨f,rfl,prev,fun _ _ => rfl⟩
  | cons pair pairs ih =>
    obtain ⟨x,y⟩ := pair
    rw [List.length_cons] at size
    have next : step mode acc (x,y) ≤ limit (start+1) mode :=
      fold_bound mode [(x,y)] start acc bound
    have room : step mode acc (x,y) < 2^32 := by
      apply Nat.lt_of_le_of_lt next
      cases mode <;> simp only [limit] <;> omega
    obtain ⟨lhs,rhs⟩ := input 0 x y rfl
    obtain ⟨u,ran,total,keep⟩ := one_eq left right w mode imm start f x y acc a b
      (by omega) lhs rhs prev room
    have rest : ∀ i x y, pairs[i]? = some (x,y) →
        byteAt left none (start+1+i) u = some x ∧ byteAt right imm (start+1+i) u = some y := by
      intro i x y pair
      rw [stable left w f u a keep,stable right w f u b keep,show start+1+i=start+(i+1) by omega]
      exact input (i+1) x y pair
    obtain ⟨g,done_,result,saved⟩ := ih (start+1) _ u total next (by omega) rest
    refine ⟨g,?_,result,fun j off => (saved j off).trans (keep j off)⟩
    rw [loop,List.length_cons,List.range'_succ,List.foldr_cons]
    rw [sequence,ran,Option.bind_some]
    exact done_

def accumulate (left right : Layout Width m) (w : Layout width m) (mode : Mode)
    (imm : Option UInt8) (len : Nat) :=
  (WalkBank.setWord (sum w) 0).seq (loop left right w mode imm 0 len)

/-- A broadcast immediate needs no materialized row. Both operand
layouts remain unchanged throughout the loop. -/
theorem accumulate_eq (left right : Layout Width m) (w : Layout width m) (mode : Mode)
    (imm : Option UInt8) (a : before left w) (b : before right w) (f : Frame m)
    (xs ys : List UInt8) (lhs : valueOf left f = xs)
    (rhs : ys = match imm with
      | none => valueOf right f
      | some byte => List.replicate xs.length byte)
    (same : ys.length = xs.length) (small : xs.length ≤ 520) :
    ∃ g, run (accumulate left right w mode imm xs.length) f = some g ∧
      reduce mode xs ys = some (bits ((sum w).get g)).toNat ∧
      ∀ j, w.localPin j = none → g j = f j := by
  let init := (sum w).put f (fun j => (0:Nat).testBit j.val)
  have clear : run (WalkBank.setWord (sum w) 0) f = some init := by
    rw [WalkBank.setWord,Layout.link_eq,Product.constant_eq];rfl
  have keep : ∀ j, w.localPin j = none → init j = f j := by
    intro j off; simp [init,Layout.put,sum,packet,Layout.inside,off]
  have zero : (bits ((sum w).get init)).toNat = 0 := by
    rw [show (sum w).get init = _ from Layout.get_put ..]
    have val : bits (fun j : Fin 32 => (0:Nat).testBit j.val) = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [bits_at _ ⟨j,hj⟩];simp
    rw [val];rfl
  have len : (xs.zip ys).length = xs.length := by simp [same]
  have input : ∀ i x y, (xs.zip ys)[i]? = some (x,y) →
      byteAt left none (0+i) init = some x ∧ byteAt right imm (0+i) init = some y := by
    intro i x y hit
    obtain ⟨l,r⟩ := List.getElem?_zip_eq_some.mp hit
    rw [Nat.zero_add,stable left w f init a keep,stable right w f init b keep]
    refine ⟨by simpa only [byteAt,lhs] using l,?_⟩
    cases imm with
    | none => rw [rhs] at r; exact r
    | some byte =>
      rw [rhs] at r
      simp only [List.getElem?_replicate] at r
      split at r <;> first | contradiction | exact r
  obtain ⟨g,ran,result,saved⟩ := fold_eq left right w mode imm a b (xs.zip ys) 0 0 init zero
    (Nat.zero_le _) (by omega) input
  refine ⟨g,?_,?_,fun j off => (saved j off).trans (keep j off)⟩
  · rw [accumulate,sequence,clear,Option.bind_some]
    rw [len] at ran;exact ran
  · rw [result];simp [reduce,guard,small,same]

end RegScript.NanoBase.WalkReduction
