import RegScript.Nano.Control.TapeRefinement
import RegScript.Nano.Operand.Store

namespace RegScript.NanoBase.CursorState
open TapeWalk TapeRefinement OperandFrame CandidateProbe

def words (p : Pins n m) := [p.origin,p.position,p.endPos]

theorem words_all (p : TapeWalk.Pins n m) (q : Layout 32 m → Prop)
    (a : q p.origin) (b : q p.position) (c : q p.endPos) : ∀ r ∈ words p,q r := by
  intro r h
  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with eq|eq|eq <;> subst r <;> assumption

/-- The cursor updates five distinct fields. Source loop slots and
persistent caller data reside outside this write set. -/
structure Separate (p : Pins n m) : Prop where
  originPc : before p.origin p.position
  originEnd : before p.origin p.endPos
  pcEnd : before p.position p.endPos
  operand : ∀ w ∈ words p, before w p.ordinal
  present : ∀ w ∈ words p, ∀ i, w.pin i≠p.ordinalPresent
  flag : p.ordinal.localPin p.ordinalPresent=none

structure Free (p : Pins n m) (slot : Layout k m) : Prop where
  cursor : ∀ w ∈ words p, before slot w
  ordinal : before slot p.ordinal
  flag : ∀ i, slot.pin i≠p.ordinalPresent

private theorem keep (a : Layout k m) (b : Layout j m) (off : before a b) (f : Frame m) (v : Frame j) :
    a.get (b.put f v)=a.get f := by funext i;simp only [Layout.put,Layout.get,off i]

private theorem flagged (r : Layout k m) (pin : Fin m) (off : ∀ i, r.pin i≠pin) (v : Bool) (f : Frame m) :
    r.get (fun j => if j=pin then v else f j)=r.get f := by funext i;simp [Layout.get,off i]

private theorem prefixKeeps (p : Pins n m) (r : Layout w m) (free : Free p r) (origin pc len : Nat)
    (refs : Ordinals m) (f : Frame m) : r.get (cursorFrame p origin pc len refs f)=r.get f := by
  rw [cursorFrame,flagged _ _ free.flag,keep _ _ (free.cursor p.endPos (by simp [words])),
    keep _ _ (free.cursor p.position (by simp [words])),keep _ _ (free.cursor p.origin (by simp [words]))]

def updated (p : Pins n m) (origin pc len : Nat) (refs : Ordinals m) (f : Frame m) :=
  let g := cursorFrame p origin pc len refs f
  p.ordinal.put g (TapeWalk.snapshot refs g)

theorem unchangedBit (p : Pins n m) (j : Fin m) (wordsOff : ∀ w ∈ words p, w.localPin j=none)
    (ordinalOff : p.ordinal.localPin j=none) (flagOff : j≠p.ordinalPresent)
    (origin pc len : Nat) (refs : Ordinals m) (f : Frame m) :
    updated p origin pc len refs f j=f j := by
  simp only [updated,cursorFrame,Layout.put,ordinalOff,if_neg flagOff,
    wordsOff p.endPos (by simp [words]),wordsOff p.position (by simp [words]),wordsOff p.origin (by simp [words])]

theorem unchanged (p : Pins n m) (r : Layout w m) (free : Free p r) (origin pc len : Nat)
    (refs : Ordinals m) (f : Frame m) : r.get (updated p origin pc len refs f)=r.get f :=
  (keep _ _ free.ordinal _ _).trans (prefixKeeps p r free origin pc len refs f)

inductive Bindings (p : Pins n m) : Ordinals m → List Nat → Frame m → Prop where
  | nil (f) : Bindings p [] [] f
  | cons {slot : Layout 8 m} {ord : Nat} {refs : Ordinals m} {os : List Nat} {f : Frame m} : Free p slot →
      (∀ j : Fin RoutineDepth.repeatLimit, refs.length<j.val → before slot (p.loopIndex j)) → ord<256 → slot.get f=LoopOrdinal.encode ord →
      Bindings p refs os f → Bindings p (.index slot::refs) (ord::os) f

private theorem snapshot_eq (slot : Layout 8 m) (g : Frame m) (ord : Nat)
    (fit : ord<256) (code : slot.get g=LoopOrdinal.encode ord) (rest : Ordinals m) :
    (bits (TapeWalk.snapshot (.index slot::rest) g)).toNat=ord := by
  have equal : bits (TapeWalk.snapshot (.index slot::rest) g)=BitVec.ofNat 64 ord := by
    apply BitVec.eq_of_getLsbD_eq
    intro i h
    rw [bits_at _ ⟨i,h⟩,BitVec.getLsbD_ofNat]
    by_cases small : i<8
    · simp [TapeWalk.snapshot,small,code,LoopOrdinal.encode,h]
    · have hi := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (n:=2) (by decide) (show 8≤i by omega)))
      simp [TapeWalk.snapshot,small,hi]
  rw [equal,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : ord<2^64)]

theorem positioned (p : Pins n m) (proper : Separate p) (refs : Ordinals m) (ords : List Nat) (f : Frame m)
    (binds : Bindings p refs ords f) (origin pc len : Nat) :
    let g := updated p origin pc len refs f
    ControlBranch.eval (seek p origin pc len refs) f=some g ∧ Positioned p origin pc len ords g := by
  let g := updated p origin pc len refs f
  let c := cursorFrame p origin pc len refs f
  have apart : ∀ slot, refs.head?=some (.index slot) → ∀ i, p.ordinal.localPin (slot.pin i)=none := by
    intro slot eq
    cases binds with
    | nil => contradiction
    | cons free _ _ _ _ => cases eq;exact free.ordinal
  refine ⟨TapeWalk.seek_eq p origin pc len refs f apart,?_,?_,?_,?_⟩
  · rw [updated,keep _ _ (proper.operand p.origin (by simp [words])),cursorFrame,
      flagged _ _ (proper.present p.origin (by simp [words])),keep _ _ proper.originEnd,keep _ _ proper.originPc,Layout.get_put]
  · rw [updated,keep _ _ (proper.operand p.position (by simp [words])),cursorFrame,
      flagged _ _ (proper.present p.position (by simp [words])),keep _ _ proper.pcEnd,Layout.get_put]
  · rw [updated,keep _ _ (proper.operand p.endPos (by simp [words])),cursorFrame,
      flagged _ _ (proper.present p.endPos (by simp [words])),Layout.get_put]
  · have flag : g p.ordinalPresent=(!refs.isEmpty) := by simp [g,updated,Layout.put,proper.flag,cursorFrame]
    have raw : p.ordinal.get g=TapeWalk.snapshot refs c := Layout.get_put ..
    change (if g p.ordinalPresent then some (bits (p.ordinal.get g)).toNat else none)=_
    rw [flag,raw]
    cases binds with
    | nil => rfl
    | @cons slot ord refs os f free _ fit val _ =>
      have loaded := (prefixKeeps p slot free origin pc len (.index slot::refs) f).trans val
      exact congrArg some (snapshot_eq slot _ ord fit loaded refs)

structure LoopCells (p : Pins n m) : Prop where
  free : ∀ i, Free p (p.loopIndex i)
  distinct : ∀ i j, i.val<j.val → before (p.loopIndex i) (p.loopIndex j)

theorem Bindings.length (h : Bindings p refs os f) : refs.length=os.length := by
  induction h with | nil => rfl | cons _ _ _ _ _ ih => simp [ih]

theorem Bindings.seek (h : Bindings p refs os f) (origin pc len : Nat) (active : Ordinals _) :
    Bindings p refs os (updated p origin pc len active f) := by
  induction h with
  | nil => constructor
  | cons free next bound code _ ih => exact .cons free next bound ((unchanged _ _ free ..).trans code) ih

theorem Bindings.write (h : Bindings p refs os f) (i : Fin RoutineDepth.repeatLimit) (deeper : refs.length≤i.val)
    (v : Frame 8) : Bindings p refs os ((p.loopIndex i).put f v) := by
  induction h with
  | nil => constructor
  | @cons slot ord refs os f free next bound code _ ih =>
    have room : refs.length<i.val := by simp only [List.length_cons] at deeper;omega
    exact .cons free next bound ((keep _ _ (next i room) _ _).trans code) (ih (by omega))

theorem Bindings.enter (loops : LoopCells p) (h : Bindings p refs os f) (room : refs.length<RoutineDepth.repeatLimit)
    (i : Nat) (valid : i<256) (ordinal : (p.loopIndex ⟨refs.length,room⟩).get f=LoopOrdinal.encode i) :
    Bindings p (.index (p.loopIndex ⟨refs.length,room⟩)::refs) (i::os) f :=
  .cons (loops.free _) (fun j depth => loops.distinct _ j depth) valid ordinal h

theorem Bindings.leave (h : Bindings p (.index slot::refs) (i::os) f) :
    Bindings p refs os f ∧ slot.get f=LoopOrdinal.encode i := by cases h with | cons _ _ _ code tail => exact ⟨tail,code⟩


end RegScript.NanoBase.CursorState
