import RegScript.NanoCompile
import RegScript.Model

namespace RegScript.NanoBase.BankProgram
open Compile

/-- Rows 0, 1 and 2 carry the input value, returned value and age.
Each slot carries a live bit, a ten-bit byte length and its payload.
Newest-first order makes a peek age an ordinary addressed load. -/
def rows (capacity : Nat) := 3 + capacity
def bits (bytes : Nat) := max 64 (11 + 8*bytes)
abbrev Code (c b : Nat) := Program (rows c) (bits b)
private def inp (c : Nat) : Fin (rows c) := ⟨0, by unfold rows; omega⟩
private def out (c : Nat) : Fin (rows c) := ⟨1, by unfold rows; omega⟩
private def age (c : Nat) : Fin (rows c) := ⟨2, by unfold rows; omega⟩
private def slot (i : Fin c) : Fin (rows c) := ⟨3+i.val, by unfold rows; omega⟩
private def slots (c : Nat) := (List.finRange c).map slot
private def live {c b} (r : Fin (rows c)) : Bit (rows c) (bits b) := (r, ⟨0, by unfold bits; omega⟩)
private def lenBit (c b : Nat) (i : Fin 10) : Bit (rows c) (bits b) :=
  (inp c, ⟨1+i.val, by unfold bits; omega⟩)

private def lengthTest (c b : Nat) (variableWidth : Bool) : List (Fin 10) → Nat → Code c b
  | [], n => if (if variableWidth then n ≤ b else n = b) then .skip else .reject
  | i::is, n =>
    if b < n*2^(is.length+1) then .reject
    else if variableWidth && (n+1)*2^(is.length+1) ≤ b+1 then .skip
    else .branch (lenBit c b i) (lengthTest c b variableWidth is (2*n+1)) (lengthTest c b variableWidth is (2*n))

private def lengthValue {c b} (f : Frame (rows c * bits b)) : List (Fin 10) → Nat → Nat
  | [], acc => acc
  | i::is, acc =>
    let t := lenBit c b i
    lengthValue f is (2*acc+(view f t.1 t.2).toNat)

private theorem lengthBounds {c b} (f : Frame (rows c * bits b)) (is : List (Fin 10)) (n : Nat) :
    n*2^is.length ≤ lengthValue f is n ∧ lengthValue f is n < (n+1)*2^is.length := by
  induction is generalizing n with
  | nil => simp [lengthValue]
  | cons i is ih =>
    let bit := view f (lenBit c b i).1 (lenBit c b i).2
    have h := ih (2*n+bit.toNat)
    change n*2^(is.length+1) ≤ lengthValue f is (2*n+bit.toNat) ∧
      lengthValue f is (2*n+bit.toNat) < (n+1)*2^(is.length+1)
    have lower : n * 2^(is.length+1) = (2*n) * 2^is.length := by rw [Nat.pow_succ]; ac_rfl
    have upper : (n+1)*2^(is.length+1) = (2*n+2)*2^is.length := by
      rw [Nat.pow_succ, show 2*n+2 = 2*(n+1) by omega]; ac_rfl
    rw [lower, upper]
    have bound : bit.toNat ≤ 1 := by cases bit <;> decide
    exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (show 2*n ≤ 2*n+bit.toNat by omega)) h.1,
      Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul_right _ (by omega))⟩

private theorem lengthTest_eq (c b : Nat) (variableWidth : Bool) (is : List (Fin 10)) (n : Nat)
    (f : Frame (rows c * bits b)) :
    eval (lengthTest c b variableWidth is n) f =
      if (if variableWidth then lengthValue f is n ≤ b else lengthValue f is n = b)
      then some f else none := by
  induction is generalizing n with
  | nil =>
    cases variableWidth <;> simp [lengthTest, lengthValue] <;> split <;> rfl
  | cons i is ih =>
    have bounds := lengthBounds f (i::is) n
    simp only [List.length_cons] at bounds
    by_cases high : b < n * 2^(is.length+1)
    · have above : b < lengthValue f (i::is) n := by omega
      cases variableWidth <;> simp [lengthTest, high, Nat.not_le.mpr above, Nat.ne_of_gt above, eval]
    · by_cases low : (n+1)*2^(is.length+1) ≤ b+1
      · cases variableWidth with
        | true => simp [lengthTest, high, low, show lengthValue f (i::is) n ≤ b by omega, eval]
        | false =>
          simp only [lengthTest, high, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval, lengthValue]
          by_cases v : view f (lenBit c b i).1 (lenBit c b i).2 = true <;> simp_all
      · simp only [lengthTest, high, low, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, eval, lengthValue]
        by_cases v : view f (lenBit c b i).1 (lenBit c b i).2 = true <;> simp_all

/-- Slide toward older slots back-to-front so every copy reads the
original neighbour. The input and the slots all have the same row format. -/
def insertRows (source : Fin r) : List (Fin r) → Program r w
  | [] => .skip
  | dest::rest => .seq (insertRows dest rest) (.set dest (.copy source))

def removeRows (dest : Fin r) : List (Fin r) → Program r w
  | [] => .set dest (.literal 0)
  | src :: rest => .seq (.set dest (.copy src)) (removeRows src rest)

private def oldest {c b} (last : Fin (rows c)) : List (Fin (rows c)) → Code c b
  | [] => .seq (.set (out c) (.copy last)) (.set last (.literal 0))
  | x::rest => .branch (live x) (oldest x rest)
      (.seq (.set (out c) (.copy last)) (.set last (.literal 0)))

private def address (c b : Nat) : Address (rows c) (bits b) :=
  let pins := (List.finRange 64).reverse.map fun i =>
    (age c, (⟨i.val, by unfold bits; omega⟩ : Fin (bits b)))
  ⟨pins, (slots c).toArray.map some⟩

inductive Op where
  | push (overwrite : Bool)
  | pop (front : Bool)
  | peek
  | count

private def countFrom {c b} : List (Fin (rows c)) → Nat → Code c b
  | [], n => .set (out c) (.literal (BitVec.ofNat _ n))
  | x::xs, n => .branch (live x) (countFrom xs (n+1)) (.set (out c) (.literal (BitVec.ofNat _ n)))

def instruction (c b : Nat) (variableWidth : Bool) : Op → Code c b
  | .count => countFrom (slots c) 0
  | .peek => .seq (.load (out c) (address c b)) (.branch (live (out c)) .skip .reject)
  | .push overwrite =>
    match (slots c).getLast? with
    | none => .reject
    | some last =>
      let room := if overwrite then .skip else .branch (live last) .reject .skip
      .seq (.branch (live (inp c)) .skip .reject) (.seq room
        (.seq (lengthTest c b variableWidth (List.finRange 10).reverse 0) (insertRows (inp c) (slots c))))
  | .pop front =>
    match slots c with
    | [] => .reject
    | x::xs =>
      let copy := if front then oldest x xs
        else .seq (.set (out c) (.copy x)) (removeRows x xs)
      .branch (live x) copy .reject

def compile (c b : Nat) (variableWidth : Bool) (ops : List Op) : Body (rows c * bits b) :=
  lower (ops.foldr (fun op rest => .seq (instruction c b variableWidth op) rest) .skip)

/-- One scalar execution covers the whole instruction sequence. -/
theorem compile_eq (c b : Nat) (variableWidth : Bool) (ops : List Op) (f : Frame (rows c * bits b)) :
    run (compile c b variableWidth ops) f =
      ops.foldlM (fun st op => eval (instruction c b variableWidth op) st) f := by
  induction ops generalizing f with
  | nil => rfl
  | cons op rest ih =>
    simp only [compile, List.foldr_cons, lower_correct, eval, List.foldlM_cons]
    congr 1
    funext state
    exact (congrFun (lower_correct _) state).symm.trans (ih state)

private def writeRow (f : Frame (r*w)) (dst : Fin r) (v : Fin w → Bool) :=
  pack (fun row => if row = dst then v else view f row)

private theorem read_write (f : Frame (r*w)) (d q : Fin r) (v : Fin w → Bool) :
    view (writeRow f d v) q = if q = d then v else view f q := by
  simp [writeRow, view_pack]

private theorem copy_eq (f : Frame (r*w)) (d s : Fin r) :
    eval (.set d (.copy s)) f = some (writeRow f d (view f s)) := by
  simp only [eval, writeRow]
  congr 2
  funext row i
  change (if row = d then view f s i else view f row i) = _
  by_cases same : row = d <;> simp [same]

/-- With distinct bank rows, shifting preserves the source and all
unrelated frame state. Every destination sees its neighbour as it was
before the first write, even when the row spans many payload bytes. -/
theorem insertRows_eq (src : Fin r) (rs : List (Fin r)) (f : Frame (r*w))
    (distinct : (src::rs).Nodup) :
    ∃ g, eval (insertRows src rs : Program r w) f = some g ∧
      rs.map (view g) = ((view f src)::rs.map (view f)).take rs.length ∧
      ∀ q, q ∉ rs → view g q = view f q := by
  induction rs generalizing src f with
  | nil => exact ⟨f,rfl,rfl,fun _ _ => rfl⟩
  | cons d rest ih =>
    obtain ⟨q, hq, moved, kept⟩ := ih d f (List.nodup_cons.mp distinct).2
    have outside := (List.nodup_cons.mp distinct).1
    have dNot := (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1
    have sourceVal : view q src = view f src := kept src (fun h => outside (List.mem_cons_of_mem _ h))
    refine ⟨writeRow q d (view q src), ?_, ?_, ?_⟩
    · change (eval (insertRows d rest) f).bind (eval (.set d (.copy src))) = _
      rw [hq]; exact copy_eq _ _ _
    · simp only [List.map_cons, List.length_cons, List.take_succ_cons, read_write, ↓reduceIte, sourceVal, List.cons.injEq, true_and]
      rw [←moved]
      apply List.map_congr_left
      intro k hk
      simp [read_write, show k ≠ d by intro he; subst k; contradiction]
    · intro k hk
      have fresh : k ≠ d ∧ k ∉ rest := by simpa using hk
      simp [read_write, fresh.1, kept _ fresh.2]

private theorem clear_eq (f : Frame (r*w)) (d : Fin r) :
    eval (.set d (.literal 0)) f = some (writeRow f d (fun _ => false)) := by
  simp only [eval, writeRow]
  congr 2
  funext j i
  change (if j = d then (0 : BitVec w).getLsbD i.val else view f j i) = _
  by_cases same : j = d <;> simp [same]

theorem removeRows_eq (d : Fin r) (rs : List (Fin r)) (f : Frame (r*w))
    (distinct : (d::rs).Nodup) :
    ∃ g, eval (removeRows d rs : Program r w) f = some g ∧
      (d::rs).map (view g) = rs.map (view f) ++ [fun _ => false] ∧
      ∀ q, q ∉ d::rs → view g q = view f q := by
  induction rs generalizing d f with
  | nil =>
    refine ⟨_, clear_eq f d, ?_, ?_⟩
    · simp [read_write]
    · intro q h; simp_all [read_write]
  | cons src rest ih =>
    let mid := writeRow f d (view f src)
    obtain ⟨g, ok, moved, kept⟩ := ih src mid (List.nodup_cons.mp distinct).2
    have outside := (List.nodup_cons.mp distinct).1
    refine ⟨g, ?_, ?_, ?_⟩
    · change (eval (.set d (.copy src)) f).bind (eval (removeRows src rest)) = _
      rw [copy_eq]; exact ok
    · simp only [List.map_cons, List.cons_append, List.cons.injEq]
      constructor
      · rw [kept _ outside]; simp [mid, read_write]
      · rw [← List.map_cons, moved]
        congr 1
        apply List.map_congr_left; intro q h
        simp [mid, read_write, show q ≠ d by intro e; subst q; simp_all]
    · intro q fresh
      have sep : q ≠ d ∧ q ∉ src::rest := by simpa only [List.mem_cons, not_or] using fresh
      rw [kept _ sep.2]
      simp [mid, read_write, sep.1]

private theorem inputDistinct (c : Nat) : ((inp c)::slots c).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    have e := congrArg Fin.val eq
    simp [slot, inp] at e
  · apply List.Pairwise.map (R := (· ≠ ·)) slot _ (List.nodup_finRange c)
    intro a b ne eq
    apply ne; apply Fin.ext
    have e := congrArg Fin.val eq
    simpa [slot] using e

/-- All rejection conditions are inspected before a slot is changed.
The live input carries its byte length and payload through the same copy.
The capacity is the number of installed physical rows. -/
theorem push_frame {c b} (variableWidth ow : Bool) (f : Frame (rows c * bits b))
    (last : Fin (rows c)) (occupied : (slots c).getLast? = some last) :
    eval (instruction c b variableWidth (.push ow)) f =
      if view f (inp c) (live (b := b) last).2 &&
         (ow || !view f last (live (b := b) last).2) &&
         (if variableWidth then decide (lengthValue f (List.finRange 10).reverse 0 ≤ b)
          else decide (lengthValue f (List.finRange 10).reverse 0 = b)) then
        eval (insertRows (inp c) (slots c)) f else none := by
  cases ow <;> cases variableWidth <;> cases i : view f (inp c) (live (b := b) last).2 <;>
    cases l : view f last (live (b := b) last).2 <;>
    simp [instruction, occupied, eval, live, i, l, lengthTest_eq] at *
  all_goals split <;> simp_all

theorem pushedRows {c b} (f : Frame (rows c * bits b)) (ow variableWidth : Bool)
    (last : Fin (rows c)) (occupied : (slots c).getLast? = some last)
    (valid : view f (inp c) (live (b := b) last).2 = true)
    (room : (ow || !view f last (live (b := b) last).2) = true)
    (width : if variableWidth then lengthValue f (List.finRange 10).reverse 0 ≤ b
             else lengthValue f (List.finRange 10).reverse 0 = b) :
    ∃ g, run (lower (instruction c b variableWidth (.push ow))) f = some g ∧
      (slots c).map (view g) = (view f (inp c)::(slots c).map (view f)).take c ∧
      ∀ q, q ∉ slots c → view g q = view f q := by
  rw [lower_correct, push_frame _ _ _ _ occupied]
  have h := insertRows_eq (inp c) (slots c) f (inputDistinct _)
  cases variableWidth <;> simp only [Bool.false_eq_true, ↓reduceIte] at width <;> simpa [valid, room, width, slots] using h

private theorem countFrom_eq {c b} (f : Frame (rows c * bits b)) (rs : List (Fin (rows c))) (n : Nat) :
    eval (countFrom rs n) f = eval (.set (out c) (.literal (BitVec.ofNat _
      (n + (rs.takeWhile fun r => view f r (live (b := b) r).2).length)))) f := by
  induction rs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    by_cases present : view f x (live (b := b) x).2 = true
    · simp only [countFrom, eval, live] at *
      simp [present, ih, Nat.add_right_comm n 1, Nat.add_assoc]
    · simp only [countFrom, eval, live] at *
      simp [present]

theorem count_frame {c b} (f : Frame (rows c * bits b)) :
    eval (instruction c b variableWidth .count) f =
      eval (.set (out c) (.literal (BitVec.ofNat _
        ((slots c).takeWhile fun r => view f r (live (b := b) r).2).length))) f := by
  simpa [instruction] using countFrom_eq f (slots c) 0

private def lastLive {c b} (f : Frame (rows c * bits b)) (first : Fin (rows c)) :
    List (Fin (rows c)) → Fin (rows c)
  | [] => first
  | x::xs => if view f (live (b := b) x).1 (live (b := b) x).2 then lastLive f x xs else first

/-- Oldest pop copies the last live row before clearing its live bit and
payload. On an occupied prefix the first non-live row ends the search. -/
private theorem oldest_eq {c b} (f : Frame (rows c * bits b)) (first : Fin (rows c)) (rs) :
    eval (oldest (b := b) first rs) f =
      some (writeRow (writeRow f (out c) (view f (lastLive f first rs))) (lastLive f first rs)
        (fun _ => false)) := by
  induction rs generalizing first with
  | nil => change (eval (.set _ (.copy _)) f).bind _ = _
           rw [copy_eq]; exact clear_eq _ _
  | cons x rest ih =>
    simp only [oldest, eval, lastLive]
    split
    · apply ih
    · change (eval (.set _ (.copy _)) f).bind _ = _
      rw [copy_eq]; exact clear_eq _ _

theorem oldest_frame {c b} (f : Frame (rows c * bits b)) (first rest)
    (layout : slots c = first::rest) :
    eval (instruction c b variableWidth (.pop true)) f =
      if view f first (live (b := b) first).2 then
        some (writeRow (writeRow f (out c) (view f (lastLive f first rest)))
          (lastLive f first rest) (fun _ => false)) else none := by
  simp only [instruction, layout, ↓reduceIte, eval, oldest_eq, live]
  rfl

theorem newest_frame {c b} (f : Frame (rows c * bits b)) (first rest)
    (layout : slots c = first::rest) :
    eval (instruction c b variableWidth (.pop false)) f =
      if view f first (live (b := b) first).2 then
        eval (removeRows first rest) (writeRow f (out c) (view f first)) else none := by
  simp only [instruction, layout, Bool.false_eq_true, ↓reduceIte]
  change (if _ then (eval (.set _ (.copy _)) f).bind _ else _) = _
  rw [copy_eq]
  rfl

def ageValue (f : Frame (rows c * bits b)) : Nat :=
  (List.finRange 64).reverse.foldl (fun n i =>
    2*n+(view f (age c) ⟨i.val, by unfold bits; omega⟩).toNat) 0

private theorem load_eq (f : Frame (rows c * bits b)) :
    eval (.load (out c) (address c b)) f =
      ((slots c)[ageValue f]?).map (fun r => writeRow f (out c) (view f r)) := by
  let i := ageValue f
  have addrEq : ((address c b).bits.foldl (fun n p => 2*n + (view f p.1 p.2).toNat) 0) = i := by
    simp only [address, i, ageValue, List.foldl_map]
  change ((address c b).table[(address c b).bits.foldl _ 0]?).join.map _ = _
  rw [addrEq]
  cases found : (slots c)[i]? with
  | none => simp [address, i] at found ⊢; simp_all [i]
  | some r =>
    simp only [address, Array.getElem?_map, List.getElem?_toArray, found, Option.map_some, Option.join_some]
    exact copy_eq f (out c) r

theorem peek_frame (f : Frame (rows c * bits b)) :
    eval (instruction c b variableWidth .peek) f = (do
      let r ← (slots c)[ageValue f]?
      if view f r (live (b := b) r).2 then some (writeRow f (out c) (view f r)) else none) := by
  change (eval (.load _ _) f).bind _ = _
  rw [load_eq]
  cases found : (slots c)[ageValue f]? with
  | none => rfl
  | some r =>
    simp only [Option.map_some, bind, Option.bind_some, eval, live, read_write, ↓reduceIte]
    rfl

/-- Invalid external lengths clear the live pin before any narrowing.
Earlier slots in the initialization list are the younger values. -/
def encodeValue (b : Nat) (v : Bytes) : Fin (bits b) → Bool := fun j =>
  if j.val = 0 then v.length ≤ 520 else if j.val ≤ 10 then v.length.testBit (j.val-1)
  else
    let bit := j.val - 11
    ((v[bit/8]?).getD 0).toNat.testBit (bit%8)

def initial (c b : Nat) (v : Bytes) (newestFirst : List Bytes) (idx : UInt64) : Frame (rows c * bits b) :=
  pack fun r j =>
    if r = inp c then encodeValue b v j
    else if r = age c then idx.toNat.testBit j.val
    else if r.val < 3 then false
    else ((newestFirst[r.val-3]?).map (fun value => encodeValue b value j)).getD false

private def returnedByte (f : Frame (rows c * bits b)) := (List.finRange 8).foldr
  (fun i acc => (view f (out c) ⟨11+i.val, by unfold bits; omega⟩).toNat + 2*acc) 0

/-- These evaluate the lowered scalar instructions, including a capacity
wrap, both pop directions and a failed read from an unused slot. -/
example : (run (compile 2 1 false [.push true, .pop true]) (initial 2 1 [9] [[7],[5]] 0)).map
    returnedByte = some 7 := by decide +kernel
example : (run (compile 2 1 false [.push true, .pop false]) (initial 2 1 [9] [[7],[5]] 0)).map
    returnedByte = some 9 := by decide +kernel
example : (run (compile 2 1 true [.peek]) (initial 2 1 [] [[7]] 1)).isNone := by decide +kernel
example : (run (compile 2 1 false [.push false]) (initial 2 1 [] [[7]] 0)).isNone := by decide +kernel
example : (run (compile 2 1 true [.push false]) (initial 2 1 [] [[7],[5]] 0)).isNone := by decide +kernel

end RegScript.NanoBase.BankProgram
