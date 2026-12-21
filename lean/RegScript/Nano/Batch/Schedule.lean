import RegScript.Nano.Program.ScheduleGrammar
import RegScript.Nano.Circuit.Wiring
import RegScript.Nano.Circuit.Product

namespace RegScript.NanoBase.BatchSchedule
open Compile ReleaseBatch ScheduleToken

/-! The forward parser visits each physical offset once. A live cursor
selects a record or argument and writes the next cursor, remaining
arity, and a token in the current output row. Unvisited rows stay empty. -/

private abbrev inputWidth (a n : Nat) := ((a+1)*8 + (n+1)*8) + 8
private abbrev controlWidth (n : Nat) := (n+1)+8
private abbrev outputWidth (n : Nat) := controlWidth n + n*8
abbrev width (a n : Nat) := inputWidth a n + outputWidth n

private def table (bs : Bytes) : Frame ((bs.length+1)*8) :=
  pack (fun r i => (bs[r.val]?.getD 0).toBitVec.getLsbD i.val)

private def tablePin (n r : Nat) (i : Fin 8) := wire (⟨min r n,by omega⟩ : Fin (n+1)) i

private def input (as bs : Bytes) (count : UInt8) : Frame (inputWidth as.length bs.length) :=
  Product.pack (Product.pack (table as) (table bs)) (fun i => count.toBitVec.getLsbD i.val)

private structure State (n : Nat) where
  pos : Nat
  left : UInt8
  marks : Fin n → UInt8

private def control (n pc : Nat) (left : UInt8) : Frame (controlWidth n) :=
  Product.pack (fun i => decide (i.val=pc)) (fun i => left.toBitVec.getLsbD i.val)

private def markBits (x : Fin n → UInt8) : Frame (n*8) := pack (fun r i => (x r).toBitVec.getLsbD i.val)

private def encode (as bs : Bytes) (count : UInt8) (s : State bs.length) :=
  Product.pack (input as bs count) (Product.pack (control bs.length s.pos s.left) (markBits s.marks))

private def pins (a n pc : Nat) : Pins (width a n) where
  bytes := fun j i => (Product.left _ (outputWidth n)).pin ((Product.left _ 8).pin
    ((Product.right ((a+1)*8) _).pin (tablePin n (pc+j) i)))
  arities := fun j i => (Product.left _ (outputWidth n)).pin ((Product.left _ 8).pin
    ((Product.left _ ((n+1)*8)).pin (tablePin a j i)))
  cursors := fun i => (Product.left _ (outputWidth n)).pin ((Product.right (((a+1)*8)+((n+1)*8)) _).pin i)
  remaining := fun i => (Product.right (inputWidth a n) _).pin
    ((Product.left _ (n*8)).pin ((Product.right (n+1) _).pin i))

private theorem table_eq (bs : Bytes) (j : Nat) (h : j<bs.length) (i : Fin 8) :
    table bs (tablePin bs.length j i) = bs[j].toBitVec.getLsbD i.val := by
  unfold tablePin table
  change view (pack _) _ i = _
  rw [view_pack]
  simp [Nat.min_eq_left (Nat.le_of_lt h),List.getElem?_eq_getElem h]

private theorem encoding (as bs : Bytes) (count : UInt8) (s : State bs.length) (pc : Nat) :
    Encoding (pins as.length bs.length pc) (encode as bs count s) as (bs.drop pc) count s.left := by
  constructor
  · intro j hj i
    simp only [pins,encode,input,Product.pack_left,Product.pack_right,List.getElem_drop]
    exact table_eq _ _ (by simp at hj; omega) _
  · intro j hj i
    simp only [pins,encode,input,Product.pack_left]
    exact table_eq _ _ hj _
  · intro i; simp [pins,encode,input]
  · intro i; simp [pins,encode,control]

private def flag (a n : Nat) (j : Fin (n+1)) : Fin (width a n) :=
  (Product.right (inputWidth a n) _).pin ((Product.left _ (n*8)).pin ((Product.left _ 8).pin j))

private theorem flag_eq (as bs : Bytes) (count : UInt8) (s : State bs.length) (j : Fin (bs.length+1)) :
    encode as bs count s (flag _ _ j) = decide (j.val=s.pos) := by simp [flag,encode,control]

private def code (t : Tag) : UInt8 := (if t.argument then 5+t.fieldWidth else t.fieldWidth).toUInt8

private def writeMark (n : Nat) (pc : Fin n) (b : UInt8) := lower (Program.set pc (.literal b.toBitVec))

private theorem write_eq (n : Nat) (pc : Fin n) (b : UInt8) (m : Fin n → UInt8) :
    run (writeMark n pc b) (markBits m) = some (markBits fun j => if j=pc then b else m j) := by
  simp only [writeMark,lower_correct,eval,markBits,view_pack,Option.some.injEq]
  congr 1
  funext j i
  change (if j=pc then b.toBitVec.getLsbD i.val else (m j).toBitVec.getLsbD i.val) = _
  by_cases h : j=pc <;> simp [h]

private def store (a n : Nat) (pc : Fin n) (e : Edge) : Body (width a n) :=
  (Product.right (inputWidth a n) _).link (.seq
    ((Product.left _ (n*8)).link (Product.constant (control n (pc.val+e.used) e.remaining.toUInt8)))
    ((Product.right (controlWidth n) _).link (writeMark n pc (code e.tag))))

private def advance (s : State n) (pc : Fin n) (e : Edge) : State n :=
  ⟨pc.val+e.used,e.remaining.toUInt8,fun j => if j=pc then code e.tag else s.marks j⟩

private theorem store_eq (as bs : Bytes) (count : UInt8) (s : State bs.length) (pc : Fin bs.length) (e : Edge) :
    run (store _ _ pc e) (encode as bs count s) = some (encode as bs count (advance s pc e)) := by
  simp only [store,encode,Product.run_right,run,Product.run_left,Product.constant_eq,Option.map_some,
    Option.bind_some,Product.run_right,write_eq,advance]

private def stage (a n : Nat) (pc : Fin n) : Body (width a n) :=
  .branch (flag a n pc.castSucc)
    (ScheduleToken.compile (pins a n pc.val) a (n-pc.val) (store a n pc)) .skip

private def step (as bs : Bytes) (count : UInt8) (s : State bs.length) (pc : Fin bs.length) :=
  if pc.val=s.pos then (edge as count.toNat s.left.toNat (bs.drop pc.val)).map (advance s pc)
  else some s

private theorem stage_eq (as bs : Bytes) (count : UInt8) (s : State bs.length) (pc : Fin bs.length) :
    run (stage _ _ pc) (encode as bs count s) = (step as bs count s pc).map (encode as bs count) := by
  simp only [stage,run,flag_eq,Fin.val_castSucc,decide_eq_true_eq,step]
  by_cases active : pc.val=s.pos
  · simp only [if_pos active]
    rw [← List.length_drop,compile_eq _ _ _ _ _ _ _ (encoding as bs count s pc.val)]
    cases edge as count.toNat s.left.toNat (bs.drop pc.val) <;> simp [store_eq]
  · simp [active]

private def stages (a n : Nat) : List (Fin n) → Body (width a n)
  | [] => .skip
  | pc::xs => .seq (stage a n pc) (stages a n xs)

private def walk (as bs : Bytes) (count : UInt8) : List (Fin bs.length) → State bs.length → Option (State bs.length)
  | [], s => some s
  | pc::xs, s => (step as bs count s pc).bind (walk as bs count xs)

private theorem stages_eq (as bs : Bytes) (count : UInt8) (xs : List (Fin bs.length)) (s : State bs.length) :
    run (stages _ _ xs) (encode as bs count s) = (walk as bs count xs s).map (encode as bs count) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [stages,run,stage_eq,walk]
    cases step as bs count s x <;> simp [ih]

private def finish (a n : Nat) : Body (width a n) :=
  .branch (flag a n (Fin.last n)) (select (byteBits (pins a n n).remaining) 0
    (fun b => if b=0 then .skip else .reject)) .reject

private theorem finish_eq (as bs : Bytes) (count : UInt8) (s : State bs.length) :
    run (finish _ _) (encode as bs count s) =
      if bs.length=s.pos ∧ s.left.toNat=0 then some (encode as bs count s) else none := by
  simp only [finish,run,flag_eq,Fin.val_last,decide_eq_true_eq]
  by_cases endPos : bs.length=s.pos
  · rw [if_pos endPos,select_byte _ _ _ (encoding as bs count s bs.length).remaining]
    by_cases doneLeft : s.left.toNat=0 <;> simp [endPos,doneLeft,run]
  · simp [endPos]

def body (a n : Nat) : Body (width a n) := .seq (stages a n (List.finRange n)) (finish a n)

private def initial (n : Nat) : State n := ⟨0,0,fun _ => 0⟩

def inputFrame (as bs : Bytes) (count : UInt8) := encode as bs count (initial bs.length)

private def pair (a : Fin l → Source frame) (b : Fin r → Source frame) : Fin (l+r) → Source frame := fun i =>
  if h : i.val<l then a ⟨i.val,h⟩ else b ⟨i.val-l,by have := i.isLt; omega⟩

private theorem pair_read (a : Fin l → Source frame) (b : Fin r → Source frame) (f : Frame frame) :
    (fun i => (pair a b i).read f) = Product.pack (fun i => (a i).read f) (fun i => (b i).read f) := by
  funext i
  by_cases h : i.val<l <;> simp [pair,Product.pack,h]

private def lanes (k : Nat) (p : UlebSelect.BytePins frame) : Fin ((k+1)*8) → Source frame := fun i =>
  if i.val/8<k then .pin (p (i.val/8) ⟨i.val%8,by omega⟩) else .literal false

private theorem lanes_read (bs : Bytes) (p : UlebSelect.BytePins frame) (f : Frame frame)
    (enc : UlebSelect.Encoded p f bs) : (fun i => (lanes bs.length p i).read f) = table bs := by
  funext i
  by_cases h : i.val/8<bs.length
  · simp only [lanes,h,if_true,Source.read,table,pack,List.getElem?_eq_getElem h,Option.getD_some]
    exact enc _ h _
  · simp [lanes,h,Source.read,table,pack]

/-- The arity table and payload remain on the raw program lanes. All
other initial registers are static for the selected cursor count and
extent, including zero padding on both byte tables. -/
def sources (a n : Nat) (arities payload : UlebSelect.BytePins frame) (count : UInt8) :
    Fin (width a n) → Source frame :=
  pair (pair (pair (lanes a arities) (lanes n payload)) (fun i => .literal (count.toBitVec.getLsbD i.val)))
    (fun i => .literal (Product.pack (control n 0 0) (markBits (fun _ : Fin n => 0)) i))

theorem sources_eq (as bs : Bytes) (arities payload : UlebSelect.BytePins frame) (count : UInt8) (f : Frame frame)
    (ar : UlebSelect.Encoded arities f as) (bytes : UlebSelect.Encoded payload f bs) :
    (fun i => (sources as.length bs.length arities payload count i).read f) = inputFrame as bs count := by
  unfold sources
  rw [pair_read,pair_read,pair_read,lanes_read _ _ _ ar,lanes_read _ _ _ bytes]
  rfl

private def accepted (as bs : Bytes) (count : UInt8) := do
  let s ← walk as bs count (List.finRange bs.length) (initial bs.length)
  guard (bs.length=s.pos ∧ s.left.toNat=0)
  return s

theorem body_eq (as bs : Bytes) (count : UInt8) :
    run (body as.length bs.length) (inputFrame as bs count) =
      (accepted as bs count).map (encode as bs count) := by
  simp only [body,inputFrame,run,stages_eq,accepted]
  cases walk as bs count (List.finRange bs.length) (initial bs.length) with
  | none => rfl
  | some s => by_cases ok : bs.length=s.pos ∧ s.left.toNat=0 <;> simp [finish_eq,ok,guard,failure]

private abbrev Answer := List Arg × List Call

private def applyMark (bytes : Bytes) (b : UInt8) (tail : Answer) : Answer :=
  let v := b.toNat
  if v=0 then tail else
  let argument := 5<v
  ScheduleGrammar.add (ScheduleGrammar.event bytes ⟨decide argument,if argument then v-5 else v⟩) tail

private theorem apply_code (bs : Bytes) (t : Tag) (pos : 0<t.fieldWidth) (cap : t.fieldWidth≤5) :
    applyMark bs (code t) = ScheduleGrammar.add (ScheduleGrammar.event bs t) := by
  cases t with
  | mk arg w =>
    change 0<w at pos; change w≤5 at cap
    funext answer
    cases arg <;> simp only [applyMark,code,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega : w<256),
      Nat.mod_eq_of_lt (by omega : 5+w<256),show w≠0 by omega,show ¬5<w by omega,
      show 5<5+w by omega,if_true,if_false,Bool.false_eq_true,decide_true,decide_false, Nat.add_sub_cancel_left,show 5+w≠0 by omega]

private def assemble (bs : Bytes) (marks : Fin bs.length → UInt8) (xs : List (Fin bs.length)) :=
  xs.foldr (fun pc tail => applyMark (bs.drop pc.val) (marks pc) tail) ([],[])

private def doneS (s : State n) := if n=s.pos ∧ s.left.toNat=0 then some s else none

private def fromState (as bs : Bytes) (count : UInt8) (xs : List (Fin bs.length)) (s : State bs.length) :=
  ((walk as bs count xs s).bind doneS).map (fun v => assemble bs v.marks xs)

private theorem keep (as bs : Bytes) (count : UInt8) (xs : List (Fin bs.length)) (pc : Fin bs.length)
    (outside : pc∉xs) (s v : State bs.length) (h : walk as bs count xs s = some v) : v.marks pc = s.marks pc := by
  induction xs generalizing s with
  | nil => cases h; rfl
  | cons x xs ih =>
    have ne : pc≠x := by intro e; exact outside (by simp [e])
    have absent : pc∉xs := by intro e; exact outside (by simp [e])
    rw [walk,Option.bind_eq_some_iff] at h
    obtain ⟨st,stepH,rest⟩ := h
    rw [ih absent st rest]
    unfold step at stepH
    split at stepH
    · rcases Option.map_eq_some_iff.mp stepH with ⟨e,_,rfl⟩; simp [advance,ne]
    · cases stepH; rfl

private theorem peel (as bs : Bytes) (count : UInt8) (xs : List (Fin bs.length)) (pc : Fin bs.length)
    (outside : pc∉xs) (s : State bs.length) :
    fromState as bs count (pc::xs) s = (step as bs count s pc).bind fun st =>
      (fromState as bs count xs st).map (applyMark (bs.drop pc.val) (st.marks pc)) := by
  unfold fromState
  rw [walk]
  cases step as bs count s pc with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases hx : walk as bs count xs st with
    | none => rfl
    | some v =>
      have kept := keep _ _ _ _ _ outside _ _ hx
      by_cases endPos : bs.length=v.pos ∧ v.left.toNat=0 <;>
        simp [doneS,endPos,assemble,kept]

private theorem semantic (as bs : Bytes) (count : UInt8) (k : Nat) (s : State bs.length)
    (lo : k≤s.pos) (hi : s.pos≤bs.length) (fresh : ∀ r : Fin bs.length, k≤r.val → s.marks r=0) :
    fromState as bs count ((List.finRange bs.length).drop k) s =
      ScheduleGrammar.result as count.toNat (bs.drop s.pos) s.left := by
  by_cases inside : k<bs.length
  · let pc : Fin bs.length := ⟨k,inside⟩
    let tail := (List.finRange bs.length).drop (k+1)
    have decomp : (List.finRange bs.length).drop k = pc::tail := by
      rw [List.drop_eq_getElem_cons (by simpa : k<(List.finRange bs.length).length)]; simp [pc,tail]
    have unique : ((List.finRange bs.length).drop k).Nodup := (List.nodup_finRange _).drop
    rw [decomp,List.nodup_cons] at unique
    rw [decomp,peel _ _ _ _ _ unique.1]
    by_cases active : k=s.pos
    · have yes : pc.val=s.pos := active
      rw [step,if_pos yes,← active,List.drop_eq_getElem_cons inside,ScheduleGrammar.cons]
      have wire : bs[k]::bs.drop (k+1) = bs.drop k := (List.drop_eq_getElem_cons inside).symm
      rw [wire]
      cases h : edge as count.toNat s.left.toNat (bs.drop k) with
      | none => rfl
      | some e =>
        obtain ⟨used,endOk,_,w0,w5⟩ := ScheduleToken.bounds _ _ _ _ _ h
        have nextPos : k+e.used≤bs.length := by simp only [List.length_drop] at endOk; omega
        have nextFresh (r : Fin bs.length) (hr : k+1 ≤ r.val) : (advance s pc e).marks r = 0 := by
          have ne : r≠pc := by intro eq; subst r; change k+1≤k at hr; omega
          simp [advance,ne,fresh r (by omega)]
        have next := semantic as bs count (k+1) (advance s pc e)
          (show k+1 ≤ k+e.used by omega) nextPos nextFresh
        have wrote : (advance s pc e).marks pc = code e.tag := by simp [advance]
        change ((some e).map (advance s pc)).bind _ = _
        simp only [Option.map_some,Option.bind_some,wrote]
        change (fromState as bs count ((List.finRange _).drop (k+1)) (advance s pc e)).map
          (applyMark (bs.drop k) (code e.tag)) = _
        rw [apply_code _ _ w0 w5,next,List.drop_drop]; rfl
    · have no : ¬pc.val=s.pos := active
      have next := semantic as bs count (k+1) s (by omega) hi (fun r hr => fresh r (by omega))
      rw [step,if_neg no]
      have empty : applyMark (bs.drop pc.val) 0 = id := rfl
      simp only [Option.bind_some,fresh pc (by exact Nat.le_refl _),empty,Option.map_id]
      exact next
  · have stop : s.pos=bs.length := by omega
    simp [fromState,List.drop_eq_nil_of_le (by simp; omega : (List.finRange bs.length).length≤k),
      walk,doneS,stop,assemble,ScheduleGrammar.empty]
termination_by bs.length-k
decreasing_by all_goals omega

private def markAt (f : Frame (n*8)) (r : Fin n) : UInt8 :=
  ⟨(BitVec.ofBoolListLE (List.ofFn (fun i : Fin 8 => f (wire r i)))).cast (by simp)⟩

private theorem markAt_eq (s : Fin n → UInt8) : markAt (markBits s) = s := by
  funext r
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [markAt,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,hi,dite_true,Option.getD_some]
  change view (pack _) r (⟨i,hi⟩ : Fin 8) = _
  rw [view_pack]

def output (a : Nat) (bs : Bytes) (f : Frame (width a bs.length)) : List Call :=
  let out := (Product.right (inputWidth a bs.length) _).get f
  let marks := markAt ((Product.right (controlWidth bs.length) _).get out)
  (assemble bs marks (List.finRange bs.length)).2

def read (as bs : Bytes) (count : UInt8) :=
  (run (body as.length bs.length) (inputFrame as bs count)).map (output as.length bs)

private def packed (as bs : Bytes) (count : UInt8) :=
  (fromState as bs count (List.finRange bs.length) (initial bs.length)).map Prod.snd

@[csimp] private theorem packed_eq : read = packed := by
  funext as bs count
  rw [read,body_eq]
  unfold packed accepted fromState
  cases w : walk as bs count (List.finRange bs.length) (initial bs.length) with
  | none => rfl
  | some s =>
    by_cases ok : bs.length=s.pos ∧ s.left.toNat=0 <;>
      simp [ok,doneS,guard,failure,output,encode,markAt_eq]

theorem read_eq (as bs : Bytes) (count : UInt8) :
    read as bs count = records as count.toNat bs.length bs := by
  have h := semantic as bs count 0 (initial bs.length) (Nat.le_refl _) (Nat.zero_le _) (by intros; rfl)
  change fromState as bs count ((List.finRange bs.length).drop 0) (initial bs.length) = ScheduleGrammar.result as count.toNat (bs.drop 0) 0 at h
  simp only [List.drop_zero] at h
  rw [packed_eq,packed,h,ScheduleGrammar.start]

#guard read [2,0] [0,0,2,42,43,1,128,1,1] 1 ==
  some [⟨0,[.literal [42,43],.fromBank 0 128]⟩,⟨1,[]⟩]
#guard read [1] [0,0,2,42] 0 == none
#guard read [1] [0,1,255,255,255,255,15] 1 == some [⟨0,[.fromBank 0 4294967295]⟩]
#guard read [1] [0,1,255,255,255,255,16] 1 == none
#guard read [0] [128,0] 0 == none
#guard (run (body 1 1) (inputFrame [0] [0] 0)).map (output 1 [0]) == some [⟨0,[]⟩]

#guard (run (body 1 3) (inputFrame [1] [0,1,42] 1)).map (output 1 [0,1,42]) == some [⟨0,[.fromBank 0 42]⟩]
#guard (run (body 1 3) (inputFrame [1] [0,2,42] 1)).isNone

end RegScript.NanoBase.BatchSchedule
