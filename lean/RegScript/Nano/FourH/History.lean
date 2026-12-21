import RegScript.Nano.FourH.WordFrame
import RegScript.Nano.Circuit.Machine
import RegScript.FourH

namespace RegScript.NanoBase.Auth.History
open Compile BankProgram WordFrame

private theorem different (i j : Fin c) : slot i = slot j ↔ i = j := by
  simp [slot, Fin.ext_iff]

private theorem reserved (i : Fin c) (r : Fin (rows c)) (lo : r.val < 3) : slot i ≠ r := by
  intro h; have := congrArg Fin.val h; simp [slot] at this; omega

/-- Rows 0..2 hold the committed output position, run length and
backward distance minus one. Each physical history byte has its own
row. Earlier iterations are visible immediately to overlapping copies. -/
def step (c : Nat) : Body (rows c * 64) :=
  selectRows c (fun pos => if p : pos < c then
    .seq (selectRows pos (fun a => if h : a < pos then
      lower (.set (slot ⟨pos,p⟩) (.copy (slot ⟨pos-1-a,by omega⟩)))
      else .reject) (pins (age c)) 0)
      (lower (.set (inp c) (.literal (BitVec.ofNat _ (pos+1))))) else .reject) (pins (inp c)) 0

def body (c : Nat) : Body (rows c * 64) :=
  let one := step c
  selectRows (c+1) (fun length => .repeatN length one) (pins (out c)) 0

private structure Holds (c d : Nat) (xs : Bytes) (f : Store c) : Prop where
  room : xs.length ≤ c
  position : number (view f (inp c)) = xs.length
  offset : number (view f (age c)) = d-1
  live (j : Fin xs.length) :
    view f (slot ⟨xs.length-1-j.val, by have := j.isLt; omega⟩) = word xs[j.val].toNat

private theorem append_valid (c d : Nat) (xs : Bytes) (f : Store c) (valid : Holds c d xs f)
    (byte : UInt8) (room : xs.length < c) (bound : c < 2^64) :
    Holds c d (byte::xs) (writeRow (writeRow f (slot ⟨xs.length,room⟩) (word byte.toNat)) (inp c) (word (xs.length+1))) := by
  let pos : Fin c := ⟨xs.length,room⟩
  let mid := writeRow f (slot pos) (word byte.toNat)
  let g := writeRow mid (inp c) (word (xs.length+1))
  change Holds c d (byte::xs) g
  have noInput : ∀ k : Fin c, slot k ≠ inp c := fun k => reserved k _ (by change 0 < 3; decide)
  have noAge : age c ≠ slot pos := Ne.symm (reserved pos _ (by change 2 < 3; decide))
  have ageInp : age c ≠ inp c := by intro h; have := congrArg Fin.val h; simp [inp,age] at this
  refine ⟨by simp; omega, ?_, ?_, ?_⟩
  · simp [g, read_write, number_word _ (show xs.length+1 < 2^64 by omega)]
  · simp [g, mid, read_write, ageInp, noAge, valid.offset]
  · intro j
    obtain ⟨j,hj⟩ := j
    cases j with
    | zero =>
      have physical : (⟨(byte::xs).length-1-0,by simp; exact room⟩ : Fin c) = pos := by
        apply Fin.ext; simp [pos]
      simp only [physical, g, read_write, if_neg (noInput _), mid, ↓reduceIte, List.getElem_cons_zero]
    | succ j =>
      have idxBound : j < xs.length := by simp at hj; omega
      let loc : Fin c := ⟨xs.length-1-j,by omega⟩
      have physical : (⟨(byte::xs).length-1-(j+1),by simp; omega⟩ : Fin c) = loc := by
        apply Fin.ext; simp [loc]; omega
      have distinct : slot loc ≠ slot pos := by
        intro eq; have := congrArg Fin.val ((different loc pos).mp eq); simp [loc,pos] at this; omega
      simp only [physical, g, read_write, if_neg (noInput _), mid, if_neg distinct, List.getElem_cons_succ]
      exact valid.live ⟨j,idxBound⟩

private theorem step_eq (c d : Nat) (xs : Bytes) (f : Store c) (valid : Holds c d xs f)
    (room : xs.length < c) (bound : c < 2^64) :
    match xs[d-1]? with
    | none => run (step c) f = none
    | some b => ∃ g, run (step c) f = some g ∧ Holds c d (b::xs) g := by
  simp only [step, selectRows_eq, address_eq, valid.position, room, ↓reduceDIte, ↓reduceIte, run, valid.offset]
  by_cases inside : d-1 < xs.length
  · rw [List.getElem?_eq_getElem inside]
    let pos : Fin c := ⟨xs.length,room⟩
    let a : Fin xs.length := ⟨d-1,inside⟩
    let src : Fin c := ⟨xs.length-1-a.val,by omega⟩
    let mid := writeRow f (slot pos) (view f (slot src))
    let g := writeRow mid (inp c) (word (xs.length+1))
    refine ⟨g, ?_, ?_⟩
    · simp [inside, lower_correct, copy_eq, putNat, g, mid, src, pos, a]
    · have srcWord : view f (slot src) = word (xs[d-1].toNat) := valid.live a
      simpa only [g,mid,srcWord] using append_valid c d xs f valid xs[d-1] room bound
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt inside)]
    simp [inside]

def observe (c : Nat) (f : Store c) : Bytes :=
  let used := min (number (view f (inp c))) c
  List.ofFn fun i : Fin used =>
    (number (view f (slot ⟨used-1-i.val,by have := i.isLt; dsimp [used] at *; omega⟩))).toUInt8

private theorem observe_eq (c d : Nat) (xs : Bytes) (f : Store c) (valid : Holds c d xs f) :
    observe c f = xs := by
  apply List.ext_getElem
  · simp [observe,valid.position,Nat.min_eq_left valid.room]
  · intro j hj h
    simp only [observe,List.getElem_ofFn]
    have addr : (⟨min (number (view f (inp c))) c-1-j,by have := valid.room; rw [valid.position,Nat.min_eq_left valid.room]; omega⟩ : Fin c) =
        ⟨xs.length-1-j,by have := valid.room; omega⟩ := by
      apply Fin.ext; simp [valid.position,Nat.min_eq_left valid.room]
    rw [addr, valid.live ⟨j,h⟩, number_word _ (Nat.lt_trans (xs[j].toNat_lt) (by decide : 2^8 < 2^64))]
    simp

private theorem repeat_eq (k : Nat) (f : Store c) (xs : Bytes) (valid : Holds c d xs f)
    (room : xs.length+k ≤ c) (bound : c < 2^64) :
    (run (.repeatN k (step c)) f).map (observe c) = LZ4Block.copyMatch d k xs := by
  induction k generalizing xs f with
  | zero => change some (observe c f) = some xs; rw [observe_eq c d xs f valid]
  | succ k ih =>
    have one := step_eq c d xs f valid (by omega) bound
    simp only [run, foldM_uniform_succ, LZ4Block.copyMatch]
    cases got : xs[d-1]? with
    | none => simp [got] at one; simp [one]
    | some b =>
      simp only [got] at one
      obtain ⟨g,ok,good⟩ := one
      simpa [ok, run] using ih g (b::xs) good (by simp; omega)

private def initialFrame (c d n : Nat) (xs : Bytes) : Store c := pack fun r =>
  if r = inp c then word xs.length else if r = out c then word n else if r = age c then word (d-1)
  else word ((xs[xs.length-1-(r.val-3)]?).getD 0).toNat

private theorem initialValid (c d n : Nat) (xs : Bytes) (room : xs.length ≤ c)
    (bound : c < 2^64) (dist : d-1 < 2^64) : Holds c d xs (initialFrame c d n xs) := by
  refine ⟨room, ?_, ?_, ?_⟩
  · simp [initialFrame, view_pack, number_word _ (Nat.lt_of_le_of_lt room bound)]
  · simp [initialFrame, view_pack, age, inp, out, number_word _ dist]
  · intro j
    let r : Fin c := ⟨xs.length-1-j.val, by have := j.isLt; omega⟩
    have sep (q : Fin (rows c)) (small : q.val < 3) : slot r ≠ q := reserved r q small
    change view (initialFrame c d n xs) (slot r) = _
    simp only [initialFrame, view_pack, if_neg (sep (inp c) (by change 0 < 3; decide)),
      if_neg (sep (out c) (by change 1 < 3; decide)), if_neg (sep (age c) (by change 2 < 3; decide))]
    have loc : xs.length-1-((slot r).val-3) = j.val := by have := j.isLt; simp [slot,r]; omega
    simp [loc,j.isLt]

def scalarCopy (c d n : Nat) (xs : Bytes) : Option Bytes :=
  (run (body c) (initialFrame c d n xs)).map (observe c)

theorem scalarCopy_eq (c d n : Nat) (xs : Bytes) (room : xs.length+n ≤ c)
    (bound : c < 2^64) (dist : d-1 < 2^64) : scalarCopy c d n xs = LZ4Block.copyMatch d n xs := by
  let f := initialFrame c d n xs
  have valid := initialValid c d n xs (by omega) bound dist
  have size : number (view f (out c)) = n := by
    simp [f, initialFrame, view_pack, out, inp, number_word _ (show n < 2^64 by omega)]
  change (run (body c) f).map (observe c) = _
  rw [body, selectRows_eq, address_eq, size, if_pos (by omega)]
  exact repeat_eq n f xs valid room bound

/-- The current distance scratch is private to the next match. Live
history records retain their chronological byte positions. -/
def Live (c : Nat) (xs : Bytes) (f : Store c) : Prop := ∃ d, Holds c d xs f

theorem empty (c : Nat) : Live c [] (fun _ => false) := by
  refine ⟨1, by simp, ?_, ?_, fun j => Fin.elim0 j⟩
  all_goals
    have zero (r : Fin (rows c)) : view (fun _ : Fin (rows c*64) => false) r = word 0 := by funext i; simp [view,word]
    rw [zero,number_word _ (by decide)] <;> rfl

def reset (c : Nat) : Body (rows c*64) := lower (.set (inp c) (.literal 0))

theorem reset_eq (c : Nat) (f : Store c) : ∃ g, run (reset c) f = some g ∧ Live c [] g := by
  rw [reset,lower_correct,clear_eq]
  refine ⟨_,rfl,number (view (writeRow f (inp c) (fun _ => false)) (age c))+1, by simp,?_,by simp,fun i => Fin.elim0 i⟩
  have zero : (fun _ : Fin 64 => false) = word 0 := by funext i; simp [word]
  simp [read_write,zero,number_word]

theorem Live.position (h : Live c xs f) : number (view f (inp c)) = xs.length := by
  obtain ⟨_,ok⟩ := h; exact ok.position

theorem Live.room (h : Live c xs f) : xs.length ≤ c := by
  obtain ⟨_,ok⟩ := h; exact ok.room

theorem Live.byte {c : Nat} {xs : Bytes} {f : Store c} (ok : Live c xs f) (j : Fin xs.length) :
    view f (slot ⟨j.val,Nat.lt_of_lt_of_le j.isLt ok.room⟩) = word (xs.reverse[j.val]!).toNat := by
  obtain ⟨_,held⟩ := ok
  let age : Fin xs.length := ⟨xs.length-1-j.val,by have := j.isLt; omega⟩
  have at_ := held.live age
  have addr : xs.length-1-age.val = j.val := by have := j.isLt; dsimp [age]; omega
  have same (h) : (⟨xs.length-1-age.val,h⟩ : Fin c) = ⟨j.val,Nat.lt_of_lt_of_le j.isLt held.room⟩ := Fin.ext addr
  rw [same] at at_
  simpa [List.getElem_reverse,j.isLt,age] using at_

theorem observed (xs : Bytes) (f : Store c) (live : Live c xs f) : observe c f = xs := by
  obtain ⟨d,ok⟩ := live
  exact observe_eq c d xs f ok

private theorem repeat_live (k : Nat) (f : Store c) (xs : Bytes) (valid : Holds c d xs f)
    (room : xs.length+k ≤ c) (bound : c < 2^64) :
    Option.Rel (fun s ys => Holds c d ys s) (run (.repeatN k (step c)) f) (LZ4Block.copyMatch d k xs) := by
  induction k generalizing xs f with
  | zero => exact .some valid
  | succ k ih =>
    have one := step_eq c d xs f valid (by omega) bound
    simp only [run,foldM_uniform_succ,LZ4Block.copyMatch]
    cases got : xs[d-1]? with
    | none => simp [got] at one; simp [one]
    | some b =>
      simp only [got] at one
      obtain ⟨g,ok,good⟩ := one
      simpa [ok,run] using ih g (b::xs) good (by simp; omega)

def emit (c pos : Nat) : FourH.Token Nat → Body (rows c * 64)
  | .literal b =>
    if ok : pos < c then .seq (lower (.set (slot ⟨pos,ok⟩) (.literal (BitVec.ofNat _ b.toNat))))
      (lower (.set (inp _) (.literal (BitVec.ofNat _ (pos+1)))))
    else .reject
  | .copy len d =>
    if 3 ≤ len ∧ len ≤ 65538 ∧ 0 < d ∧ d ≤ pos ∧ pos+len ≤ c then
      .seq (lower (.set (age _) (.literal (BitVec.ofNat _ (d-1))))) (.repeatN len (step c))
    else .reject

theorem emit_eq (c : Nat) (xs : Bytes) (f : Store c) (live : Live c xs f) (bound : c < 2^64) (t : FourH.Token Nat) :
    Option.Rel (fun a b => Live c b a) (run (emit c xs.length t) f) (FourH.emit c xs t) := by
  obtain ⟨old,valid⟩ := live
  cases t with
  | literal b =>
    by_cases room : xs.length < c
    · simp only [emit,dif_pos room,run,lower_correct,putNat,Option.bind_some,FourH.emit,if_pos room]
      exact .some ⟨old,append_valid c old xs f valid b room bound⟩
    · simp [emit,FourH.emit,room,run]
  | copy n d =>
    by_cases h : 3 ≤ n ∧ n ≤ 65538 ∧ 0 < d ∧ d ≤ xs.length ∧ xs.length+n ≤ c
    · simp only [emit,FourH.emit,if_pos h,run,lower_correct,putNat,Option.bind_some]
      let after := writeRow f (age c) (word (d-1))
      have holds : Holds c d xs after := by
        have diff : inp c ≠ age c := by intro e; have := congrArg Fin.val e; simp [inp,age] at this
        refine ⟨valid.room,by simp [after,read_write,diff,valid.position],?_,?_⟩
        · simp [after,read_write,number_word _ (show d-1 < 2^64 by omega)]
        · intro j
          have away : ∀ k : Fin c, slot k ≠ age c := fun k => reserved k _ (by change 2 < 3; decide)
          simpa only [after,read_write,if_neg (away _)] using valid.live j
      have rel := repeat_live n after xs holds h.2.2.2.2 bound
      cases r : run (.repeatN n (step c)) after <;> cases e : LZ4Block.copyMatch d n xs <;> simp only [r,e] at rel
      · change Option.Rel _ (run (.repeatN n (step c)) after) none; rw [r]; exact .none
      · cases rel
      · cases rel
      · change Option.Rel _ (run (.repeatN n (step c)) after) _; rw [r]
        have held := Option.rel_some_some.mp rel
        exact .some ⟨d,held⟩
    · simp [emit,FourH.emit,h,run]

end RegScript.NanoBase.Auth.History
