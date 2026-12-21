import RegScript.Nano.Circuit.Product
import RegScript.Nano.Circuit.Compile
import RegScript.Nano.Encoding.UlebSelect
import RegScript.ReleaseBatch

namespace RegScript.NanoBase.BatchPolicy
open Compile ReleaseBatch

/-! BATCH's arity table, selected bank ids, directory bank count and
available storage enter one read-only scalar frame. -/

private def ge (pins : Fin w → Fin n) (floor : Nat) : (k : Nat) → k≤w → Body n
  | 0, _ => .skip
  | k+1, bound =>
    let next := ge pins floor k (by omega)
    .branch (pins ⟨k,by omega⟩) (if floor.testBit k then next else .skip)
      (if floor.testBit k then .reject else next)

private theorem ge_eq (pins : Fin w → Fin n) (floor k : Nat) (bound : k≤w) (f : Frame n)
    (x : Nat) (enc : ∀ i, f (pins i) = x.testBit i.val) :
    run (ge pins floor k bound) f = if floor%2^k ≤ x%2^k then some f else none := by
  induction k with
  | zero => simp [ge,run,Nat.mod_one]
  | succ k ih =>
    have hx := Nat.mod_lt x (Nat.two_pow_pos k)
    have hy := Nat.mod_lt floor (Nat.two_pow_pos k)
    rcases Nat.mod_two_eq_zero_or_one (x/2^k) with xbit|xbit <;>
      rcases Nat.mod_two_eq_zero_or_one (floor/2^k) with ybit|ybit
    all_goals
      rw [ge,run]
      simp [enc,Nat.testBit_eq_decide_div_mod_eq,ybit,xbit,run,ih (by omega)]
      rw [Nat.mod_pow_succ (x := x),Nat.mod_pow_succ (x := floor)]
      simp [xbit,ybit] <;> omega

private def budget (m : Nat) := (4*m).log2+1
private abbrev inputs (a m : Nat) := a*8 + m*8
private abbrev bounds (m : Nat) := 9+budget m
private abbrev width (a m : Nat) := inputs a m + bounds m

private def arityPin (a m : Nat) (r : Fin a) (b : Fin 8) : Fin (width a m) :=
  (Product.left _ (bounds m)).pin ((Product.left _ (m*8)).pin (wire r b))

private def idPin (a m : Nat) (r : Fin m) (b : Fin 8) : Fin (width a m) :=
  (Product.left _ (bounds m)).pin ((Product.right (a*8) _).pin (wire r b))

private def banksPin (a m : Nat) (b : Fin 9) : Fin (width a m) :=
  (Product.right (inputs a m) _).pin ((Product.left _ (budget m)).pin b)

private def freePin (a m : Nat) (b : Fin (budget m)) : Fin (width a m) :=
  (Product.right (inputs a m) _).pin ((Product.right 9 _).pin b)

private def bytes (xs : Bytes) : Frame (xs.length*8) :=
  pack fun r i => (xs.get r).toBitVec.getLsbD i.val

private def saturate (w x : Nat) := min x (2^w-1)

def inputFrame (as ids : Bytes) (banks free : Nat) : Frame (width as.length ids.length) :=
  Product.pack (Product.pack (bytes as) (bytes ids))
    (Product.pack (fun i => (saturate 9 banks).testBit i.val)
      (fun i => (saturate (budget ids.length) free).testBit i.val))

private def steps (next : Fin m → Body n) : List (Fin m) → Body n
  | [] => .skip
  | x::xs => .seq (next x) (steps next xs)

private theorem steps_eq (next : Fin m → Body n) (p : Fin m → Bool) (f : Frame n)
    (runNext : ∀ i, run (next i) f = if p i then some f else none) (xs : List (Fin m)) :
    run (steps next xs) f = if xs.all p then some f else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases ok : p x <;> simp [steps,run,runNext,ok,ih]

private def arity (a m : Nat) (r : Fin a) : Body (width a m) :=
  select (byteBits (arityPin a m r)) 0 fun v => if v≤15 then .skip else .reject

private def bank (a m : Nat) (r : Fin m) : Body (width a m) :=
  select (byteBits (idPin a m r)) 0 fun v => ge (banksPin a m) (v+1) 9 (Nat.le_refl _)

def body (a m : Nat) : Body (width a m) :=
  .seq (ge (freePin a m) (4*m) (budget m) (Nat.le_refl _))
    (.seq (steps (arity a m) (List.finRange a)) (steps (bank a m) (List.finRange m)))

private theorem scalar (pins : Fin w → Fin n) (threshold : Nat) (f : Frame n) (x : Nat)
    (fits : threshold < 2^w) (enc : ∀ i, f (pins i) = (saturate w x).testBit i.val) :
    run (ge pins threshold w (Nat.le_refl _)) f = if threshold ≤ x then some f else none := by
  have pos := Nat.two_pow_pos w
  have bound : saturate w x < 2^w := by unfold saturate; omega
  have rel : threshold ≤ saturate w x ↔ threshold ≤ x := by unfold saturate; omega
  rw [ge_eq _ _ _ _ _ _ enc,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt fits]
  simp only [rel]

private theorem allFin (xs : Bytes) (p : UInt8 → Bool) :
    (List.finRange xs.length).all (fun i => p (xs.get i)) = xs.all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_finRange,forall_const]
  constructor
  · intro h b mem; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem; exact h i
  · intro h i; exact h _ (List.get_mem _ _)

private def allowed (as ids : Bytes) (banks free : Nat) :=
  decide (4*ids.length ≤ free) && as.all (fun b => decide (b.toNat ≤ 15)) &&
    ids.all (fun b => decide (b.toNat < banks))

theorem body_eq (as ids : Bytes) (banks free : Nat) :
    run (body as.length ids.length) (inputFrame as ids banks free) =
      if allowed as ids banks free then some (inputFrame as ids banks free) else none := by
  let f := inputFrame as ids banks free
  have freeBits (i) : f (freePin _ _ i) = (saturate (budget ids.length) free).testBit i.val := by
    simp [f,freePin,inputFrame,inputs,bounds]
  have bankBits (i) : f (banksPin _ _ i) = (saturate 9 banks).testBit i.val := by
    simp [f,banksPin,inputFrame,inputs,bounds]
  have right (r : Fin ids.length) (i) : f (idPin _ _ r i) = (ids.get r).toBitVec.getLsbD i.val := by
    simp only [f,idPin,inputFrame,inputs,Product.pack_left,Product.pack_right]
    exact congrFun (congrFun (view_pack _) r) i
  have left (r : Fin as.length) (i) : f (arityPin _ _ r i) = (as.get r).toBitVec.getLsbD i.val := by
    simp only [f,arityPin,inputFrame,inputs,Product.pack_left]
    exact congrFun (congrFun (view_pack _) r) i
  have A (r : Fin as.length) : run (arity as.length ids.length r) f =
      if decide ((as.get r).toNat≤15) then some f else none := by
    rw [arity,select_byte _ _ _ (left r)]
    split <;> simp_all [run]
  have B (r : Fin ids.length) : run (bank as.length ids.length r) f =
      if decide ((ids.get r).toNat<banks) then some f else none := by
    rw [bank,select_byte _ _ _ (right r),scalar _ _ _ _ (by have := (ids.get r).toNat_lt; omega) bankBits]
    simp only [decide_eq_true_eq]; rfl
  change run _ f = if allowed as ids banks free then some f else none
  rw [body,run,scalar _ _ _ _ (show 4*ids.length < 2^(budget ids.length) from Nat.lt_log2_self) freeBits]
  by_cases enough : 4*ids.length≤free
  · simp only [enough,if_true,Option.bind_some,run,steps_eq _ _ f A,allFin as (fun b => decide (b.toNat≤15)),allowed,decide_true,Bool.true_and]
    cases h : as.all (fun b => decide (b.toNat≤15)) <;>
      simp only [Bool.false_eq_true,if_false,Option.bind_none,Bool.false_and,Bool.true_and,if_true,
        Option.bind_some,steps_eq _ _ f B,allFin ids (fun b => decide (b.toNat<banks))]
  · simp [enough,allowed]

/-- Validate the arity and bank spans in place on a caller's original
byte lanes. The two directory limits are ordinary little-endian words. -/
def checkAt (a m : Nat) (arities ids : UlebSelect.BytePins n) (banks free : Fin 32 → Fin n) : Body n :=
  if 2^32≤4*m then .reject else
  .seq (ge free (4*m) 32 (by decide))
    (.seq (steps (fun i : Fin a => select (byteBits (arities i.val)) 0 fun ar =>
      if ar≤15 then .skip else .reject) (List.finRange a))
      (steps (fun i : Fin m => select (byteBits (ids i.val)) 0 fun id =>
        ge banks (id+1) 32 (by decide)) (List.finRange m)))

theorem checkAt_eq (as is : Bytes) (arities ids : UlebSelect.BytePins n) (bankPins freePins : Fin 32 → Fin n)
    (banks free : Fin (2^32)) (f : Frame n) (ar : UlebSelect.Encoded arities f as)
    (idBits : UlebSelect.Encoded ids f is) (bankBits : ∀ i, f (bankPins i)=banks.val.testBit i.val)
    (freeBits : ∀ i, f (freePins i)=free.val.testBit i.val) :
    run (checkAt as.length is.length arities ids bankPins freePins) f =
      if allowed as is banks free then some f else none := by
  let chkA (i : Fin as.length) : Body n := select (byteBits (arities i.val)) 0 fun v =>
    if v≤15 then .skip else .reject
  let chkB (i : Fin is.length) : Body n := select (byteBits (ids i.val)) 0 fun v =>
    ge bankPins (v+1) 32 (by decide)
  have A (i : Fin as.length) : run (chkA i) f = if decide ((as.get i).toNat≤15) then some f else none := by
    dsimp only [chkA]
    rw [select_byte _ _ _ (ar i.val i.isLt)]
    split <;> simp_all [run]
  have B (i : Fin is.length) : run (chkB i) f = if decide ((is.get i).toNat<banks.val) then some f else none := by
    dsimp only [chkB]
    rw [select_byte _ _ _ (idBits i.val i.isLt),ge_eq _ _ _ _ _ _ bankBits,
      Nat.mod_eq_of_lt banks.isLt,Nat.mod_eq_of_lt (by have := is[i.val].toNat_lt; omega : is[i.val].toNat+1<2^32)]
    simp only [decide_eq_true_eq]; rfl
  by_cases out : 2^32≤4*is.length
  · have tooLarge : ¬4*is.length≤free.val := by have := free.isLt; omega
    simp [checkAt,out,allowed,tooLarge,run]
  · simp only [checkAt,out,if_false,run,ge_eq _ _ _ _ _ _ freeBits,Nat.mod_eq_of_lt free.isLt,
      Nat.mod_eq_of_lt (Nat.lt_of_not_ge out)]
    change ((if 4*is.length≤free.val then some f else none).bind (fun g =>
      (run (steps chkA (List.finRange as.length)) g).bind (run (steps chkB (List.finRange is.length))))) = _
    by_cases room : 4*is.length≤free.val
    · simp only [room,if_true,Option.bind_some,steps_eq _ _ f A,allFin as (fun b => decide (b.toNat≤15)),
        allowed,decide_true,Bool.true_and]
      cases h : as.all (fun b => decide (b.toNat≤15)) <;>
        simp only [Bool.false_eq_true,if_false,Option.bind_none,Bool.false_and,Bool.true_and,if_true,Option.bind_some,
          steps_eq _ _ f B,allFin is (fun b => decide (b.toNat<banks.val))]
    · simp [room,allowed]

def check (as ids : Bytes) (banks free : Nat) : Bool :=
  (run (body as.length ids.length) (inputFrame as ids banks free)).isSome

@[csimp] private theorem check_packed : check = allowed := by
  funext as ids banks free
  simp only [check,body_eq]; cases allowed as ids banks free <;> rfl

theorem check_eq (as ids : Bytes) (banks free : Nat) :
    check as ids banks free = (decide (4*ids.length ≤ free) && as.all (fun b => decide (b.toNat≤15))
      && ids.all (fun b => decide (b.toNat<banks))) := by rw [check_packed]; rfl

#guard (run (body 1 2) (inputFrame [15] [0,255] 256 8)).isSome
#guard (run (body 1 2) (inputFrame [16] [0,255] 256 8)).isNone
#guard (run (body 1 2) (inputFrame [15] [0,255] 255 8)).isNone
#guard (run (body 1 2) (inputFrame [15] [0,255] 256 7)).isNone

end RegScript.NanoBase.BatchPolicy
