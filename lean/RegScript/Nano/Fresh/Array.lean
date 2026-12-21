import RegScript.Nano.Fresh.Store
import RegScript.Nano.Stack.OtherBank
import RegScript.Nano.Control.ControlBranch

namespace RegScript.NanoBase.FreshBank
open CandidateProbe OperandFrame ControlBranch

/-- Select the bounded live prefix. Even a dirty, unchecked header can
only address rows in this store. -/
private def clipped {w : Nat} (pins : Fin w → Fin m) (cap : Nat) (next : Nat → Plan m) : Checked m where
  body _ :=
    let bound := min cap (2^w-1)
    DirectoryCode.greater pins bound (lower (next bound)) (lower (.word pins bound next)) w (Nat.le_refl _)
  evaluate f := eval (next (min (PinnedWord.value pins f).toNat cap)) f
  correct f := by
    let x := (PinnedWord.value pins f).toNat
    let bound := min cap (2^w-1)
    have fit : bound<2^w := by have := Nat.two_pow_pos w; dsimp [bound];omega
    have small : x<2^w := (PinnedWord.value pins f).isLt
    rw [DirectoryCode.greater_word _ _ fit,correct,correct]
    change (if bound<x then _ else if x≤bound then eval (next x) f else none)=_
    by_cases high : bound<x
    · rw [if_pos high,show min x cap=bound by dsimp [bound] at *;omega]
    · rw [if_neg high,if_pos (by omega),show min x cap=x by dsimp [bound] at *;omega]

private def ages (cs n : Nat) : List (Fin cs) :=
  List.ofFn fun i : Fin (min n cs) => ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right ..)⟩

private theorem mem_ages (i : Fin cs) (n : Nat) : i∈ages cs n ↔ i.val<n := by
  simp only [ages,List.mem_ofFn]
  constructor
  · rintro ⟨j,h⟩
    have eq := congrArg Fin.val h
    have := j.isLt
    change j.val=i.val at eq
    omega
  · intro h
    exact ⟨⟨i.val,by have := i.isLt;omega⟩,rfl⟩

structure ArrayPorts (m cs : Nat) where
  count : Fin 64 → Fin m
  width : Fin 10 → Fin m
  varPin : Fin m
  slot : Fin cs → Layout Width m

def ArrayPorts.used (p : ArrayPorts m cs) (f : Frame m) := (PinnedWord.value p.count f).toNat

def ArrayPorts.zero (p : ArrayPorts m cs) (f : Frame m) : List UInt8 :=
  if f p.varPin then [] else List.replicate (PinnedWord.value p.width f).toNat 0

def ArrayPorts.row (p : ArrayPorts m cs) (i : Fin cs) (f : Frame m) (old : Frame Width) :=
  if i.val<p.used f then BankProgram.encodeValue 520 (p.zero f) else old

private def fillBank (p : ArrayPorts m cs) : Plan m :=
  .checked (clipped p.count cs fun n =>
    if n=0 then .action .skip else
    let write := fun len => Plan.action (registers p.slot (BankProgram.encodeValue 520 (List.replicate len 0)) (ages cs n))
    .branch p.varPin (write 0) (.word p.width 1023 write))

private theorem fillBank_eq (p : ArrayPorts m cs) (f : Frame m)
    (apart : ∀ i j,i≠j → before (p.slot i) (p.slot j)) :
    ∃ g, eval (fillBank p) f=some g ∧ (∀ i, (p.slot i).get g=p.row i f ((p.slot i).get f)) ∧
      ∀ j,(∀ i,(p.slot i).localPin j=none) → g j=f j := by
  let n := min (p.used f) cs
  let width := (PinnedWord.value p.width f).toNat
  let write := fun len => Plan.action (registers p.slot (BankProgram.encodeValue 520 (List.replicate len 0)) (ages cs n))
  change ∃ g, eval (if n=0 then .action .skip else .branch p.varPin (write 0) (.word p.width 1023 write)) f=some g ∧ _
  by_cases empty : n=0
  · rw [if_pos empty]
    refine ⟨f,rfl,?_,fun _ _ => rfl⟩
    intro i
    have h := i.isLt
    have missing : ¬i.val<p.used f := by dsimp [n] at empty;omega
    simp [ArrayPorts.row,missing]
  · rw [if_neg empty]
    have size : width≤1023 := Nat.le_of_lt_succ (PinnedWord.value p.width f).isLt
    have word : eval (.word p.width 1023 write) f=eval (write width) f :=
      if_pos size
    have sets (len : Nat) (v : p.zero f=List.replicate len 0) :
        ∃ g, eval (write len) f=some g ∧ (∀ i,(p.slot i).get g=p.row i f ((p.slot i).get f)) ∧
          ∀ j,(∀ i,(p.slot i).localPin j=none) → g j=f j := by
      obtain ⟨g,ran,rows,rest⟩ := reset_registers p.slot _ (ages cs n) f apart
      refine ⟨g,ran,?_,fun j off => rest j (fun i _ => off i)⟩
      intro i
      have lt : i.val<n ↔ i.val<p.used f := by have := i.isLt;dsimp [n];omega
      simp only [rows,mem_ages,lt,ArrayPorts.row,v]
    change ∃ g, (if f p.varPin then eval (write 0) f else eval (.word p.width 1023 write) f)=some g ∧ _
    rw [word]
    cases var : f p.varPin
    · exact sets width (by simp [ArrayPorts.zero,var,width])
    · exact sets 0 (by simp [ArrayPorts.zero,var])

def headerCount (h : Frame 140) := (bits (fun i : Fin 64 => h ⟨12+i.val,by have := i.isLt;omega⟩)).toNat

def headerWidth (h : Frame 140) := (bits (fun i : Fin 10 => h ⟨2+i.val,by have := i.isLt;omega⟩)).toNat

def headerZero (h : Frame 140) : List UInt8 := if h ⟨1,by decide⟩ then [] else List.replicate (headerWidth h) 0

def initializedRow (h : Frame 140) (i : Fin cs) (old : Frame Width) : Frame Width :=
  if i.val<headerCount h then BankProgram.encodeValue 520 (headerZero h) else old

private def fromConfig (cfg : Layout 140 m) (slots : Fin cs → Layout Width m) : ArrayPorts m cs :=
  ⟨fun i => cfg.pin ⟨12+i.val,by have := i.isLt;omega⟩,fun i => cfg.pin ⟨2+i.val,by have := i.isLt;omega⟩,
    cfg.pin ⟨1,by decide⟩,slots⟩

private def fillList (cfg : Fin bs → Layout 140 m) (slots : Fin bs → Fin cs → Layout Width m) : List (Fin bs) → Plan m
  | [] => .action .skip
  | b::rest => .seq (fillBank (fromConfig (cfg b) (slots b))) (fillList cfg slots rest)

private theorem fillList_eq (cfg : Fin bs → Layout 140 m) (slots : Fin bs → Fin cs → Layout Width m)
    (hdrOff : ∀ a b i, before (cfg a) (slots b i))
    (apart : ∀ b i j, i≠j → before (slots b i) (slots b j))
    (different : ∀ a b i j, a≠b → before (slots a i) (slots b j))
    (ids : List (Fin bs)) (unique : ids.Nodup) (f : Frame m) :
    ∃ g, eval (fillList cfg slots ids) f=some g ∧
      (∀ a,(cfg a).get g=(cfg a).get f) ∧
      (∀ a i,(slots a i).get g=if a∈ids then initializedRow ((cfg a).get f) i ((slots a i).get f) else (slots a i).get f) ∧
      ∀ j,(∀ a∈ids,∀ i,(slots a i).localPin j=none) → g j=f j := by
  induction ids generalizing f with
  | nil => exact ⟨f,rfl,by simp,by simp,by simp⟩
  | cons b ids ih =>
    obtain ⟨absent,uniq⟩ := List.nodup_cons.mp unique
    obtain ⟨h,first,rows,outside⟩ := fillBank_eq (fromConfig (cfg b) (slots b)) f (apart b)
    have header (a : Fin bs) : (cfg a).get h=(cfg a).get f := funext fun j =>
      outside _ (fun i => hdrOff a b i j)
    obtain ⟨g,more,headers,tail,rest⟩ := ih uniq h
    refine ⟨g,?_,fun a => (headers a).trans (header a),?_,?_⟩
    · change (eval (fillBank _) f).bind (eval (fillList cfg slots ids))=some g
      rw [first];exact more
    · intro a i
      rw [tail,header]
      by_cases same : a=b
      · subst a
        rw [if_neg absent,if_pos List.mem_cons_self]
        exact rows i
      · have kept : (slots a i).get h=(slots a i).get f := funext fun j =>
          outside _ (fun k => different a b i k same j)
        simp only [List.mem_cons,same,false_or,kept]
    · intro j off
      exact (rest j (fun a ha => off a (List.mem_cons_of_mem _ ha))).trans
        (outside j (off b List.mem_cons_self))

def fillArrays (machine : Layout (StoreFrame.size bs cs) m) : Plan m :=
  fillList (fun id => machine.inside (StoreFrame.bankConfig id cs))
    (fun id i => machine.inside ((StoreFrame.bank id cs).slots i)) (List.finRange bs)

theorem fillArrays_eq (machine : Layout (StoreFrame.size bs cs) m) (f : Frame m) :
    ∃ g, eval (fillArrays machine) f=some g ∧
      (∀ a,(StoreFrame.bankConfig a cs).get (machine.get g)=(StoreFrame.bankConfig a cs).get (machine.get f)) ∧
      (∀ a i,((StoreFrame.bank a cs).slots i).get (machine.get g)=initializedRow
        ((StoreFrame.bankConfig a cs).get (machine.get f)) i (((StoreFrame.bank a cs).slots i).get (machine.get f))) ∧
      ∀ j,(∀ a i,(machine.inside ((StoreFrame.bank a cs).slots i)).localPin j=none) → g j=f j := by
  let cfg := fun (id : Fin bs) => machine.inside (StoreFrame.bankConfig id cs)
  let slots := fun (id : Fin bs) (i : Fin cs) => machine.inside ((StoreFrame.bank id cs).slots i)
  obtain ⟨g,ran,headers,rows,rest⟩ := fillList_eq cfg slots
    (fun a b i => embedding_before machine _ _ (before_symm _ _ (StoreFrame.config_slot b a i)))
    (fun b i j ne => embedding_before machine _ _ (StoreFrame.slots_before b i j ne))
    (fun a b i j ne => embedding_before machine _ _ (StoreFrame.banks_slots a b i j ne))
    (List.finRange bs) (List.nodup_finRange _) f
  exact ⟨g,ran,fun a => by simpa only [cfg,Layout.inside_get] using headers a,
    fun a i => by simpa only [slots,cfg,Layout.inside_get,List.mem_finRange,if_true] using rows a i,
    fun j away => rest j (fun a _ => away a)⟩


/-- Combine header installation and row initialization on arbitrary disjoint
regions. Header and slot equalities are stated on their mounted layouts. -/
theorem filledViews (p : Ports n) (src : Layout n m) (store : Layout (StoreFrame.size 64 cs) m)
    (f h g : Frame m) (source : src.get h=src.get f)
    (configs : ∀ i,bits ((StoreFrame.bankConfig i cs).get (store.get h))=expected p i (src.get f))
    (regs : ∀ i,((StoreFrame.store 64 cs).register i).get (store.get h)=BankProgram.encodeValue 520 [])
    (old : ∀ b i,((StoreFrame.bank b cs).slots i).get (store.get h)=((StoreFrame.bank b cs).slots i).get (store.get f))
    (headers : ∀ b,(StoreFrame.bankConfig b cs).get (store.get g)=(StoreFrame.bankConfig b cs).get (store.get h))
    (rows : ∀ b i,((StoreFrame.bank b cs).slots i).get (store.get g)=initializedRow
      ((StoreFrame.bankConfig b cs).get (store.get h)) i (((StoreFrame.bank b cs).slots i).get (store.get h)))
    (rest : ∀ j,(∀ b i,(store.inside ((StoreFrame.bank b cs).slots i)).localPin j=none) → g j=h j)
    (apart : before src store) :
    src.get g=src.get f ∧
      (∀ i,bits ((StoreFrame.bankConfig i cs).get (store.get g))=expected p i (src.get f)) ∧
      (∀ i,((StoreFrame.store 64 cs).register i).get (store.get g)=BankProgram.encodeValue 520 []) ∧
      ∀ b i,((StoreFrame.bank b cs).slots i).get (store.get g)=initializedRow
        ((StoreFrame.bankConfig b cs).get (store.get g)) i (((StoreFrame.bank b cs).slots i).get (store.get f)) := by
  refine ⟨Eq.trans ?_ source,fun i => (congrArg bits (headers i)).trans (configs i),?_,?_⟩
  · funext i
    exact rest _ (fun b j => outside_embedding store _ src apart i)
  · intro r
    apply Eq.trans _ (regs r)
    funext j
    exact rest _ (fun b i => embedding_before store _ _ (StoreFrame.register_slot_before r b i) j)
  · intro b i
    rw [headers b,←old b i]
    exact rows b i

end RegScript.NanoBase.FreshBank
