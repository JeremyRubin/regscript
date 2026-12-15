import RegScript.NanoBankCodec
import RegScript.NanoMachine
import RegScript.LZ4Block

namespace RegScript.NanoBase.Auth.History
open Compile BankProgram

private abbrev Store (c : Nat) := Frame (rows c * 64)
private def word (v : Nat) : Fin 64 → Bool := fun i => v.testBit i.val
private def number (xs : Fin 64 → Bool) :=
  (List.finRange 64).reverse.foldl (fun n i => 2*n+(xs i).toNat) 0

private theorem number_word (x : Nat) (fit : x < 2^64) : number (word x) = x := by
  have same : (List.finRange 64).reverse.map Fin.val = (List.range 64).reverse := by decide +kernel
  have spec := readRange x 64 0
  rw [←same, List.foldl_map] at spec
  simpa [number, word, Nat.mod_eq_of_lt fit] using spec

private def pins (r : Fin (rows c)) := (List.finRange 64).reverse.map (wire r)
private theorem address_eq (r : Fin (rows c)) (f : Store c) :
    address (pins r) 0 f = number (view f r) := by simp only [pins, address, number, List.foldl_map, view]

private theorem putNat (f : Store c) (r : Fin (rows c)) (n : Nat) :
    eval (.set r (.literal (BitVec.ofNat _ n))) f = some (writeRow f r (word n)) := by
  simp only [eval, writeRow]
  congr 2
  funext row i
  change (if row = r then (BitVec.ofNat 64 n).getLsbD i.val else view f row i) = _
  by_cases eq : row = r <;> simp only [eq, ↓reduceIte, BitVec.getLsbD_ofNat, i.isLt, decide_true, Bool.true_and, word]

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
    · have noInput : ∀ k : Fin c, slot k ≠ inp c := fun k => reserved k _ (by change 0 < 3; decide)
      have noAge : age c ≠ slot pos := Ne.symm (reserved pos _ (by change 2 < 3; decide))
      have ageInp : age c ≠ inp c := by intro h; have := congrArg Fin.val h; simp [inp,age] at this
      refine ⟨by simp; omega, ?_, ?_, ?_⟩
      · simp [g, read_write, number_word _ (show xs.length+1 < 2^64 by omega)]
      · simp [g, mid, read_write, ageInp, noAge, valid.offset]
      · intro j
        obtain ⟨j,hj⟩ := j
        cases j with
        | zero =>
          have physical : (⟨(xs[d-1]::xs).length-1-0,by simp; exact room⟩ : Fin c) = pos := by
            apply Fin.ext; simp [pos]
          simp only [physical, g, read_write, if_neg (noInput _), mid, ↓reduceIte, List.getElem_cons_zero]
          exact valid.live a
        | succ j =>
          have idxBound : j < xs.length := by simp at hj; omega
          let loc : Fin c := ⟨xs.length-1-j,by omega⟩
          have physical : (⟨(xs[d-1]::xs).length-1-(j+1),by simp; omega⟩ : Fin c) = loc := by
            apply Fin.ext; simp [loc]; omega
          have distinct : slot loc ≠ slot pos := by
            intro eq; have := congrArg Fin.val ((different loc pos).mp eq); simp [loc,pos] at this; omega
          simp only [physical, g, read_write, if_neg (noInput _), mid, if_neg distinct, List.getElem_cons_succ]
          exact valid.live ⟨j,idxBound⟩
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt inside)]
    simp [inside]

private def observe (c : Nat) (f : Store c) : Bytes :=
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

end RegScript.NanoBase.Auth.History
