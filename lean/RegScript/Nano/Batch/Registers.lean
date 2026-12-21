import RegScript.Nano.Batch.Bank
import RegScript.Nano.Batch.VisitBody

namespace RegScript.NanoBase.WalkBatch
open OperandFrame

inductive Register where
  | pc | arity | dest | routine | ordinal | age (i : Fin 255)
deriving DecidableEq

def Register.width : Register → Nat
  | .pc | .age _ => 32
  | .arity | .dest => 4
  | .routine | .ordinal => 8

private def offset : Register → Nat
  | .pc => 0
  | .arity => 32
  | .dest => 36
  | .routine => 40
  | .ordinal => 48
  | .age i => 56+i.val*32

private abbrev total := 32+4+4+8+8+255*32
private abbrev mathBits := 64+(33+BatchAge.width)

private theorem bounded (r : Register) : offset r+r.width≤total := by
  cases r <;> simp only [offset,Register.width,total] <;> omega

def Register.slot (r : Register) (p : Ports n m bs cs) :=
  (p.scratch.inside (Product.left total mathBits)).inside (Layout.slice (offset r) (bounded r))

private theorem disjoint (a b : Register) (diff : a≠b) :
    offset a+a.width≤offset b ∨ offset b+b.width≤offset a := by
  cases a <;> cases b <;> simp_all [offset,Register.width] <;> try omega

theorem Register.apart (a b : Register) (p : Ports n m bs cs) (diff : a≠b) : before (a.slot p) (b.slot p) := by
  apply embedding_before
  intro i
  have lim := i.isLt
  obtain earlier|later := disjoint a b diff
  · simp [Layout.slice,show ¬offset b≤offset a+i.val by omega]
  · simp [Layout.slice,show ¬offset a+i.val<offset b+b.width by omega]

def Register.read (r : Register) (p : Ports n m bs cs) (f : Frame m) := TapeInvocation.readWord f (r.slot p).pin
def Register.write (r : Register) (p : Ports n m bs cs) (v : Nat) (f : Frame m) :=
  (r.slot p).put f (fun i => v.testBit i.val)

theorem Register.read_write (r q : Register) (p : Ports n m bs cs) (v : Nat) (f : Frame m) (fit : v<2^q.width) :
    r.read p (q.write p v f)=if r=q then v else r.read p f := by
  by_cases same : r=q
  · subst r;rw [if_pos rfl]
    apply number_of _ _ _ fit
    exact fun i => congrFun (Layout.get_put _ _ _) i
  · rw [if_neg same]
    have unchanged : (r.slot p).get (q.write p v f)=(r.slot p).get f := by
      funext i;simp only [Layout.get,Register.write,Layout.put,r.apart q p same i]
    exact congrArg (fun g => (CandidateProbe.bits g).toNat) unchanged

theorem Register.mathFree (r : Register) (p : Ports n m bs cs) : before (r.slot p) (ageMath p) := by
  intro i
  change ((p.scratch.localPin (p.scratch.pin _)).bind (Product.right total mathBits).localPin)=none
  rw [p.scratch.read_pin,Option.bind_some]
  simp [Product.left,Product.right,Layout.slice,show ¬total≤offset r+i.val by have := bounded r;have := i.isLt;omega]

structure File (p : Ports n m bs cs) (ph : Phase) (left off : Nat) (f : Frame m) (ages : List Nat) : Prop where
  cursor : Register.pc.read p f=off
  selection :
    match ph with
    | .ready => Register.dest.read p f=Register.arity.read p f
    | .args id dst => Register.routine.read p f=id ∧ Register.dest.read p f=dst ∧ Register.arity.read p f=dst+left
  age : ∀ i : Fin 255,∀ v,ages[i.val]?=some v → (Register.age i).read p f=v

theorem File.complete (p : Ports n m bs cs) (stopAt : Nat) (f : Frame m) (as : List Nat)
    (h : File p .ready 0 stopAt f as) : complete p stopAt f=true :=
  decide_eq_true ⟨h.cursor,Eq.symm h.selection⟩

theorem File.respects (p : Ports n m bs cs) (ph : Phase) (k off : Nat) (f g : Frame m) (as : List Nat)
    (h : File p ph k off f as) (keep : ∀ r:Register,r.read p g=r.read p f) : File p ph k off g as := by
  refine ⟨(keep .pc).trans h.cursor,?_,fun i v member => (keep (.age i)).trans (h.age i v member)⟩
  cases ph with
  | ready => change Register.dest.read p g=Register.arity.read p g;rw [keep,keep];exact h.selection
  | args id dst =>
    change Register.routine.read p g=id ∧ Register.dest.read p g=dst ∧ Register.arity.read p g=dst+k
    rw [keep,keep,keep];exact h.selection

private theorem ageCleared (p : Ports n m bs cs) (count : Nat) (xs : List (Fin 255)) (f : Frame m)
    (i : Fin 255) (hot : i.val<count) :
    (Register.age i).read p (zeroAges p count xs f)=if i∈xs then 0 else (Register.age i).read p f := by
  induction xs generalizing f with
  | nil => simp [zeroAges]
  | cons j xs ih =>
    let write := (Register.age j).write p 0 f
    have zero : (cursorAge p.scratch j).put f (fun _ => false)=write := by
      unfold write Register.write
      congr 1;funext t;exact (Nat.zero_testBit _).symm
    change (Register.age i).read p (zeroAges p count xs (if j.val<count then _ else f))=_
    rw [zero,ih]
    by_cases member : i∈xs
    · simp [member]
    · by_cases same : i=j
      · subst j;simp [member,hot,write,Register.read_write (.age i) (.age i) p 0 f (Nat.two_pow_pos _)]
      · by_cases selected : j.val<count <;> simp [member,same,selected,write,Register.read_write (.age i) (.age j) p 0 f (Nat.two_pow_pos _)]

private theorem resetWords (p : Ports n m bs cs) (count start : Nat) (f : Frame m) :
    resetVisit p count start f=
      Register.dest.write p 0 (Register.arity.write p 0 (Register.pc.write p start (zeroAges p count (List.finRange 255) f))) := by
  unfold resetVisit Register.write
  simp only [Nat.zero_testBit];rfl

theorem File.reset (p : Ports n m bs cs) (count start : Nat) (f : Frame m) (fits : start<2^32) :
    File p .ready 0 start (resetVisit p count start f) (List.replicate count 0) := by
  rw [resetWords]
  have reads (r : Register) := Register.read_write r Register.pc p start (zeroAges p count (List.finRange 255) f) fits
  have dest (r : Register) (z : Frame m) := Register.read_write r .dest p 0 z (by decide)
  have ar (r : Register) (z : Frame m) := Register.read_write r .arity p 0 z (by decide)
  constructor
  · simp [dest,ar,reads]
  · change Register.dest.read p _=Register.arity.read p _
    simp [dest,ar]
  · intro i v at_
    simp only [List.getElem?_replicate] at at_
    split at at_
    · rename_i inside
      cases at_
      simp [dest,ar,reads,ageCleared p count _ f i inside]
    · contradiction

theorem File.opened (p : Ports n m bs cs) (off id argc next : Nat) (f : Frame m) (ages : List Nat)
    (h : File p .ready 0 off f ages) (idFit : id<256) (arityFit : argc<16) (cursorFit : next<2^32) :
    File p (phase id 0 argc) argc next (opened p f id argc next) ages := by
  let g := Register.pc.write p next (Register.dest.write p 0 (Register.arity.write p argc (Register.routine.write p id f)))
  change File p _ _ _ g _
  have read (r : Register) : r.read p g = if r=.pc then next else if r=.dest then 0 else if r=.arity then argc else if r=.routine then id else r.read p f := by
    simp only [g,Register.read_write r .pc p next _ cursorFit,Register.read_write r .dest p 0 _ (by decide),
      Register.read_write r .arity p argc _ arityFit,Register.read_write r .routine p id _ idFit]
  constructor
  · simp [read]
  · by_cases done_ : argc=0
    · rw [phase,if_pos done_];change Register.dest.read p g=Register.arity.read p g
      simp [read,done_]
    · rw [phase,if_neg done_]
      change Register.routine.read p g=id ∧ Register.dest.read p g=0 ∧ Register.arity.read p g=0+argc
      simp [read]
  · intro i v member;simp [read,h.age i v member]

theorem File.advanced (p : Ports n m bs cs) (id dst left off next : Nat) (f : Frame m) (ages : List Nat)
    (h : File p (.args id dst) (left+1) off f ages) (reg : dst+1<16) (cursorFit : next<2^32) :
    File p (phase id (dst+1) left) left next (advance p f next (dst+1)) ages := by
  let g := Register.dest.write p (dst+1) (Register.pc.write p next f)
  change File p _ _ _ g _
  have read (r : Register) : r.read p g=if r=.dest then dst+1 else if r=.pc then next else r.read p f := by
    simp only [g,Register.read_write r .dest p (dst+1) _ reg,Register.read_write r .pc p next f cursorFit]
  have ⟨routine,_,ar⟩ := h.selection
  constructor
  · simp [read]
  · by_cases done_ : left=0
    · rw [phase,if_pos done_];change Register.dest.read p g=Register.arity.read p g
      simp [read,ar,done_]
    · rw [phase,if_neg done_]
      change Register.routine.read p g=id ∧ Register.dest.read p g=dst+1 ∧ Register.arity.read p g=dst+1+left
      simp [read,routine,ar];omega
  · intro i v member;simp [read,h.age i v member]

theorem File.aged (p : Ports n m bs cs) (ph : Phase) (left off : Nat) (f : Frame m) (as : List Nat)
    (slot : Fin 255) (addr : Nat) (valid : addr<2^32) (h : File p ph left off f as) :
    File p ph left off ((Register.age slot).write p addr f) (as.set slot.val addr) := by
  have read (r : Register) := Register.read_write r (.age slot) p addr f valid
  constructor
  · simp [read,h.cursor]
  · cases ph with
    | ready => change Register.dest.read p _=Register.arity.read p _;simp [read,h.selection]
    | args id dst =>
      change Register.routine.read p _=id ∧ Register.dest.read p _=dst ∧ Register.arity.read p _=dst+left
      simp [read];exact h.selection
  · intro i v member
    by_cases same : i=slot
    · subst i
      have extent := (List.getElem?_eq_some_iff.mp member).1
      have inside : slot.val<as.length := by simpa using extent
      rw [List.getElem?_set_self inside] at member
      cases member;simp [read]
    · have diff : i.val≠slot.val := fun eq => same (Fin.ext eq)
      rw [List.getElem?_set_ne (Ne.symm diff)] at member
      simp [read,same,h.age i v member]

end RegScript.NanoBase.WalkBatch
