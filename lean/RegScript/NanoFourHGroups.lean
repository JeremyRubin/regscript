import RegScript.NanoFourHKraft

namespace RegScript.NanoBase.Auth.Groups
open Compile BankProgram WordFrame
open FourHWire (Code)

def capacity (n lim : Nat) := n + (lim+1)*(n+1)
def source (lim : Nat) (s : Fin n) := slot (⟨s.val, by unfold capacity; omega⟩ : Fin (capacity n lim))
private def cell (w : Fin (lim+1)) (k : Fin (n+1)) :=
  slot (⟨n + (wire w k).val, by unfold capacity; have := (wire w k).isLt; omega⟩ : Fin (capacity n lim))
def count (n : Nat) (w : Fin (lim+1)) := cell w (0 : Fin (n+1))
def index (w : Fin (lim+1)) (s : Fin n) := cell w s.succ

private theorem cell_eq (w q : Fin (lim+1)) (i j : Fin (n+1)) :
    cell w i = cell q j ↔ w = q ∧ i = j := by
  constructor
  · intro h
    have v := congrArg Fin.val h
    simp [cell,slot] at v
    exact (wire_inj ..).mp (Fin.ext v)
  · rintro ⟨rfl,rfl⟩; rfl

private theorem source_ne (s : Fin n) (w : Fin (lim+1)) (i : Fin (n+1)) : source lim s ≠ cell w i := by
  intro h; have v := congrArg Fin.val h; simp [source,cell,slot] at v; have := s.isLt; omega

private theorem count_ne_index (w q : Fin (lim+1)) (i : Fin n) : count n w ≠ index q i := by
  intro eq; have v := (cell_eq ..).mp eq |>.2; have := congrArg Fin.val v; simp at this

private theorem count_eq (w q : Fin (lim+1)) : count n w = count n q ↔ w = q := by simp [count,cell_eq]
private theorem index_eq (w q : Fin (lim+1)) (i j : Fin n) :
    index w i = index q j ↔ w = q ∧ i = j := by simp [index,cell_eq]

/-- Each bucket stores its current size in cell zero and its stable list
of symbol numbers in the following cells. The width input is read once
per symbol and the count supplies the destination address. -/
def push (w : Fin (lim+1)) (s : Fin n) : Body (rows (capacity n lim)*64) :=
  selectRows n (fun k => if h : k < n then
    .seq (lower (.set (index w ⟨k,h⟩) (.literal (BitVec.ofNat _ s.val))))
      (lower (.set (count n w) (.literal (BitVec.ofNat _ (k+1))))) else .reject) (pins (count n w)) 0

def visit (lim : Nat) (s : Fin n) : Body (rows (capacity n lim)*64) :=
  selectRows (lim+1) (fun w => if h : w < lim+1 then
    if w = 0 then .skip else push ⟨w,h⟩ s else .reject) (pins (source lim s)) 0

private theorem visit_eq (s : Fin n) (f : Store (capacity n lim)) (w : Nat)
    (pin : number (view f (source lim s)) = w) :
    run (visit lim s) f = if h : w < lim+1 then if w=0 then some f else run (push ⟨w,h⟩ s) f else none := by
  subst w
  simp only [visit, selectRows_eq, address_eq]
  split
  · rename_i h
    split <;> rfl
  · rfl

def scan (n lim pos : Nat) : Nat → Body (rows (capacity n lim)*64)
  | 0 => .skip
  | left+1 => if inside : pos < n then .seq (visit lim ⟨pos,inside⟩) (scan n lim (pos+1) left) else .reject

structure Holds (widths : Array Nat) (lim pos : Nat) (g : Code) (f : Store (capacity widths.size lim)) : Prop where
  shape : g.size = lim+1
  input (s : Fin widths.size) : number (view f (source lim s)) = widths[s.val]!
  used (w : Fin (lim+1)) : number (view f (count widths.size w)) = g[w.val]!.size
  prior (w : Fin (lim+1)) : g[w.val]!.size ≤ pos
  data (w : Fin (lim+1)) (k : Fin widths.size) (h : k.val < g[w.val]!.size) :
    number (view f (index w k)) = g[w.val]![k.val]!

private theorem stays (ok : Holds widths lim pos g f) : Holds widths lim (pos+1) g f :=
  {ok with prior := fun w => Nat.le_trans (ok.prior w) (Nat.le_succ _)}

private theorem push_eq {widths : Array Nat} {lim : Nat} {g : Code} {f : Store (capacity widths.size lim)}
    (s : Fin widths.size) (w : Fin (lim+1)) (ok : Holds widths lim s.val g f)
    (bound : widths.size < 2^64) :
    ∃ after : Store (capacity widths.size lim), run (push (lim := lim) (n := widths.size) w s) f = some after ∧
      Holds widths lim (s.val+1) (g.modify w.val (·.push s.val)) after := by
  let used := g[w.val]!.size
  have free : used < widths.size := Nat.lt_of_le_of_lt (ok.prior w) s.isLt
  let k : Fin widths.size := ⟨used, free⟩
  let mid := writeRow f (index w k) (word s.val)
  let after := writeRow mid (count widths.size w) (word (used+1))
  have win : w.val < g.size := by rw [ok.shape]; exact w.isLt
  have changed : (g.modify w.val (·.push s.val))[w.val]! = (g[w.val]!).push s.val := by
    simp [win,Array.getElem_modify]
  have other (v : Fin (lim+1)) (ne : v ≠ w) : (g.modify w.val (·.push s.val))[v.val]! = g[v.val]! := by
    have inside : v.val < g.size := by rw [ok.shape]; exact v.isLt
    have diff : v.val ≠ w.val := fun e => ne (Fin.ext e)
    simp [inside,Array.getElem_modify,Ne.symm diff]
  have wNat := number_word s.val (Nat.lt_trans s.isLt bound)
  have usedNat := number_word (used+1) (by omega : used+1 < 2^64)
  refine ⟨after, ?_, ?_⟩
  · rw [push,selectRows_eq,address_eq,ok.used,if_pos free,dif_pos free]
    simp [run,lower_correct,putNat,after,mid,k,used]
  · refine ⟨by simp [ok.shape], ?_, ?_, ?_, ?_⟩
    · intro i
      simp [after, mid, read_write, count, index, source_ne, ok.input]
    · intro v
      by_cases same : v = w
      · subst v; rw [changed,Array.size_push]
        simpa only [after, read_write, ↓reduceIte] using usedNat
      · rw [other v same]
        simp only [after,mid,read_write,count_eq,same,ite_false,if_neg (count_ne_index v w k)]
        exact ok.used v
    · intro v
      by_cases same : v = w
      · subst v; rw [changed,Array.size_push]; exact Nat.succ_le_succ (ok.prior w)
      · rw [other v same]; exact Nat.le_trans (ok.prior v) (Nat.le_succ _)
    · intro v j contains
      have notCount := Ne.symm (count_ne_index w v j)
      by_cases same : v = w
      · subst v
        rw [changed,Array.size_push] at contains
        rw [changed]
        by_cases last : j = k
        · subst j
          simp only [after,mid,read_write,if_neg notCount, ↓reduceIte, wNat]
          have atEnd : (g[w.val]!.push s.val)[g[w.val]!.size]! = s.val := by simp
          exact atEnd.symm
        · have older : j.val < g[w.val]!.size := by
            have ne : j.val ≠ used := fun e => last (Fin.ext e)
            dsimp [used] at ne; omega
          have ne : index w j ≠ index w k := by simp [index_eq,last]
          simp only [after,mid,read_write,if_neg notCount,if_neg ne,ok.data w j older]
          rw [getElem!_pos (g[w.val]!.push s.val) j.val (by simpa using contains)]
          simp [older,Array.getElem_push]
      · have diff : index v j ≠ index w k := by simp [index_eq,same]
        rw [other v same] at contains ⊢
        simp [after,mid,read_write,notCount,diff,ok.data v j contains]

private theorem scan_eq (widths : Array Nat) (lim pos left : Nat) (g : Code) (f : Store (capacity widths.size lim))
    (ok : Holds widths lim pos g f) (span : pos+left ≤ widths.size) (bound : widths.size < 2^64) :
    Option.Rel (fun a b => Holds widths lim (pos+left) b a)
      (run (scan widths.size lim pos left) f) (FourHWire.groupRows widths lim g pos left) := by
  induction left generalizing pos g f with
  | zero => exact .some ok
  | succ left ih =>
    have hpos : pos < widths.size := by omega
    let s : Fin widths.size := ⟨pos,hpos⟩
    simp only [scan,dif_pos hpos,run,FourHWire.groupRows]
    rw [visit_eq s f widths[pos]! (ok.input s)]
    by_cases valid : widths[pos]! ≤ lim
    · have low : widths[pos]! < lim+1 := by omega
      simp only [low,valid,↓reduceIte,↓reduceDIte,guard,pure,bind,Option.bind_some]
      by_cases zero : widths[pos]! = 0
      · simp only [zero, ↓reduceIte, Option.bind_some]
        simpa only [Nat.succ_add, Nat.add_succ] using ih (pos+1) g f (stays ok) (by omega)
      · let w : Fin (lim+1) := ⟨widths[pos]!,low⟩
        obtain ⟨after,ran,rep⟩ := push_eq s w ok bound
        change run (push ⟨widths[pos]!,low⟩ s) f = some after at ran
        simp only [zero,↓reduceIte,ran,Option.bind_some]
        simpa only [Nat.succ_add, Nat.add_succ] using ih (pos+1) _ after rep (by omega)
    · have h : ¬widths[pos]! < lim+1 := by omega
      simp [valid,h,guard,failure]

def initial (widths : Array Nat) (lim : Nat) : Store (capacity widths.size lim) := pack fun r =>
  let at_ := r.val-3
  if 3 ≤ r.val ∧ at_ < widths.size then word widths[at_]! else word 0

def readRows (n lim : Nat) (f : Store (capacity n lim)) : Code :=
  Array.ofFn fun w : Fin (lim+1) => Array.ofFn fun i : Fin (min (number (view f (count n w))) n) =>
    number (view f (index w ⟨i.val,by have := i.isLt; omega⟩))

private theorem start (widths : Array Nat) (lim : Nat) (ok : widths.all (fun w => w < 2^64)) :
    Holds widths lim 0 (Array.replicate (lim+1) #[]) (initial widths lim) := by
  have raw (s : Fin widths.size) : view (initial widths lim) (source lim s) = word widths[s.val]! := by
    funext j; simp [initial,view_pack,source,slot,s.isLt,show 3 ≤ 3+s.val by omega]
  have blank (w : Fin (lim+1)) (i : Fin (widths.size+1)) : view (initial widths lim) (cell w i) = word 0 := by
    funext j; simp [initial,view_pack,cell,slot,show ¬widths.size+(wire w i).val < widths.size by omega]
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · intro s; rw [raw,number_word]; simpa [s.isLt] using of_decide_eq_true (Array.all_eq_true.mp ok s s.isLt)
  · intro w; simp [count,blank,number_word,w.isLt]
  · intro w; simp [w.isLt]
  · intro w k h; simp [w.isLt] at h

theorem readRows_eq (rep : Holds widths lim pos rows_ f) (done_ : pos ≤ widths.size) :
    readRows widths.size lim f = rows_ := by
  apply Array.ext
  · simp [readRows,rep.shape]
  · intro j hj hj'
    have wfit : j < lim+1 := by simpa [readRows] using hj
    let w : Fin (lim+1) := ⟨j,wfit⟩
    have gsize : rows_[j]!.size ≤ widths.size := Nat.le_trans (rep.prior w) done_
    simp only [readRows,Array.getElem_ofFn]
    apply Array.ext
    · have limit_ : rows_[j].size ≤ widths.size := by simpa [hj'] using gsize
      simp [rep.used, Nat.min_eq_left limit_, hj']
    · intro a ha hab
      have ai : a < widths.size := Nat.lt_of_lt_of_le hab (by simpa [hj'] using gsize)
      have ok := rep.data w ⟨a,ai⟩ (by simpa [w,hj'] using hab)
      simpa [w,hj',hab] using ok

private theorem scratch_kept (rep : Holds widths lim pos g f) (v : Fin 64 → Bool) :
    Holds widths lim pos g (writeRow f (inp _) v) := by
  have kept (i : Fin (capacity widths.size lim)) :
      view (writeRow f (inp _) v) (slot i) = view f (slot i) := by
    have h : slot i ≠ inp _ := by intro h; have := congrArg Fin.val h; simp [slot,inp] at this
    rw [read_write,if_neg h]
  exact ⟨rep.shape,fun s => by simpa only [source,kept] using rep.input s,
    fun w => by simpa only [count,cell,kept] using rep.used w,
    rep.prior, fun w k h => by simpa only [index,cell,kept] using rep.data w k h⟩

private def levelRows (n lim : Nat) :=
  (List.finRange lim).map fun i => count n (⟨i.val+1,by omega⟩ : Fin (lim+1))

private def finish (n lim : Nat) : Body (rows (capacity n lim)*64) :=
  .seq (lower (.set (inp _) (.literal 0))) (Kraft.levels (inp _) (levelRows n lim) 2)

private theorem finish_state (rep : Holds widths lim widths.size g f) (bound : 2*2^lim < 2^64) :
    Option.Rel (fun a b => Holds widths lim widths.size b a) (run (finish widths.size lim) f)
      (if FourHWire.kraftSlots g lim = 2^lim then some g else none) := by
  let mid := writeRow f (inp _) (fun _ => false)
  have keep : Holds widths lim widths.size g mid := scratch_kept rep _
  have first0 : number (view mid (inp _)) = 0 := by
    have zero : (fun _ : Fin 64 => false) = word 0 := by funext i; simp [word]
    simp [mid,read_write,zero,number_word]
  let rs := levelRows widths.size lim
  have len : rs.length = lim := by simp [rs,levelRows]
  have sep : inp _ ∉ rs := by
    intro bad
    obtain ⟨i,_,same⟩ := List.mem_map.mp bad
    have val := congrArg Fin.val same; simp [count,cell,slot,inp] at val
  have counts : rs.map (fun r => number (view mid r)) = FourHCanonical.counts g 1 lim := by
    apply List.ext_getElem
    · simp [len,FourHCanonical.counts]
    · intro i h _; simp [rs,levelRows,keep.used,FourHCanonical.counts,Nat.add_comm 1 i]
  simp only [finish,run,lower_correct,clear_eq,Option.bind_some]
  change Option.Rel _ (run (Kraft.levels (inp _) rs 2) mid) _
  rw [Kraft.levels_eq _ _ _ _ sep (by simpa [len] using bound),first0,counts,FourHCanonical.native_complete_iff]
  split
  · exact .some (scratch_kept keep _)
  · exact .none

def body (n lim : Nat) : Body (rows (capacity n lim)*64) := .seq (scan n lim 0 n) (finish n lim)

def table (widths : Array Nat) (lim : Nat) : Option Code :=
  (run (body widths.size lim) (initial widths lim)).map (readRows widths.size lim)

theorem body_state (widths : Array Nat) (lim : Nat) (f : Store (capacity widths.size lim))
    (ready : Holds widths lim 0 (Array.replicate (lim+1) #[]) f)
    (size : widths.size < 2^64) (bound : 2*2^lim < 2^64) :
    Option.Rel (fun a b => Holds widths lim widths.size b a) (run (body widths.size lim) f)
      (FourHWire.codeTable widths lim) := by
  have classify := scan_eq widths lim 0 widths.size _ _ ready (by omega) size
  change Option.Rel _ (run (scan widths.size lim 0 widths.size) f) (FourHWire.byWidth widths lim) at classify
  simp only [body,run,FourHWire.codeTable]
  cases ran : run (scan widths.size lim 0 widths.size) f <;>
    cases spec : FourHWire.byWidth widths lim <;> simp only [ran,spec] at classify
  · exact .none
  · cases classify
  · cases classify
  · have rep := Option.rel_some_some.mp classify
    exact finish_state (by simpa using rep) bound

theorem table_eq (widths : Array Nat) (lim : Nat) (small : widths.all (fun w => w < 2^64))
    (size : widths.size < 2^64) (bound : 2*2^lim < 2^64) : table widths lim = FourHWire.codeTable widths lim := by
  have related := body_state widths lim _ (start widths lim small) size bound
  unfold table
  cases r : run (body widths.size lim) (initial widths lim) <;>
    cases s : FourHWire.codeTable widths lim <;> simp only [r,s] at related
  · rfl
  · cases related
  · cases related
  · have good := Option.rel_some_some.mp related
    exact congrArg some (readRows_eq good (Nat.le_refl _))

end RegScript.NanoBase.Auth.Groups
