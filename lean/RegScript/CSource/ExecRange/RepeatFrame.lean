import RegScript.CSource.ExecRange.State

namespace RegScript.CSource.ExecRange.Repeat
open Driver ReleaseExecHeader
open Native.Execute (FrameEnd.FrameWords)

def words (parent : Machine σ) (start size visits : Nat) : Native.Execute.FrameEnd.FrameWords :=
  ⟨parent.limit.toUInt32, (start+size).toUInt32, parent.ordinal, size.toUInt8, visits.toUInt16⟩

/-- The current REPEAT owns just the two cells immediately above its
caller. Its payload may have changed since entry. -/
structure Visit (parent child : Machine σ) (i : Fin 36) (j : Fin 4)
    (start size ord visits : Nat) : Prop where
  depth : child.depth.toNat = parent.depth.toNat+1
  loops : child.loops.toNat = parent.loops.toNat+1
  kept : ScratchPrefix parent child
  slot : child.slots.frames i = some (words parent start size visits)
  value : child.slots.ordinals j = some ord.toUInt8
  limit : child.limit.toNat = start+size
  inLoop : child.inLoop = true
  ordinal : child.ordinal = ord.toUInt8

theorem Visit.after {p c b : Machine σ} (v : Visit p c i j start size ord left)
    (saved : Kept c b) (atFrame : i.val = p.depth.toNat) (atOrdinal : j.val = p.loops.toNat) :
    Visit p b i j start size ord left := by
  have d := v.depth
  have l := v.loops
  exact ⟨saved.depth ▸ d, saved.loops ▸ l,
    ⟨fun k h => (saved.slots.1 k (by omega)).trans (v.kept.1 k h),
     fun k h => (saved.slots.2 k (by omega)).trans (v.kept.2 k h)⟩,
    (saved.slots.1 i (by omega)).trans v.slot,
    (saved.slots.2 j (by omega)).trans v.value, saved.limit ▸ v.limit,
    saved.inLoop.trans v.inLoop, saved.ordinal.trans v.ordinal⟩

theorem Visit.atBody {p c : Machine σ} (v : Visit p c i j start size ord left)
    (parent : At outer ords ifs pos lim p) (pc : c.pos.toNat = start)
    (idx : j.val = p.loops.toNat) (byte : ord < 256) :
    At outer (ord::ords) ifs start (start+size) c := by
  have d := v.depth
  have l := v.loops
  have dp := parent.depth
  have lp := parent.repeatDepth
  refine ⟨pc,v.limit,by simp; omega,by simp; omega,?_,v.inLoop,v.ordinal⟩
  have ext := activeOrds_push outer parent.active v.kept l j idx ord.toUInt8 v.value
  simpa [Nat.mod_eq_of_lt byte] using ext

private theorem prior {p n : UInt32} {i : Fin k} (atIndex : i.val = p.toNat)
    (one : n.toNat = p.toNat+1) :
    n ≠ 0 ∧ n-1 = p ∧ Step.wordIndex k (n-1) = some i := by
  have pos : 1 ≤ n := by simp [UInt32.le_iff_toNat_le, one]
  have pred : n-1 = p := UInt32.toNat_inj.mp (by simp [UInt32.toNat_sub_of_le _ _ pos,one])
  have bound : p.toNat < k := atIndex ▸ i.isLt
  refine ⟨fun h => by simp [h] at one, pred, ?_⟩
  simp [pred, Step.wordIndex, ←atIndex]

private theorem restoreLoop {p : Machine σ} (at_ : At outer ords ifs pos lim p) :
    (p.loops != 0) = p.inLoop := by
  rw [at_.inLoop]
  have eq : (p.loops = 0) ↔ ords.length = 0 := by rw [← UInt32.toNat_inj,at_.repeatDepth]; rfl
  cases ords <;> simp_all

/-- The compiled next_repeat helper and dispatch together expose the
parent cursor on the final visit, restoring even an inherited ordinal. -/
theorem pop {p c : Machine σ} (v : Visit p c i j start size ord 1)
    (at_ : At outer ords ifs pos lim p) (atFrame : i.val = p.depth.toNat)
    (atOrdinal : j.val = p.loops.toNat) (endPC : c.pos = c.limit)
    (fits : start+size ≤ lim) (narrow : lim < 2^32)
    (h : Step.Mode → Machine σ → Option (Status × Machine σ)) :
    ∃ t, Step.call ⟨false,false⟩ (Step.withSourceRepeat h) c = some (.more,t) ∧
      t.pos.toNat = start+size ∧ Kept p t ∧ t.payload = c.payload := by
  let f := words p start size 1
  let counted := Step.counted c i f
  let t := {counted with
    loops := c.loops-1
    depth := c.depth-1
    pos := f.resume.toUInt64
    limit := f.parentEnd.toUInt64
    inLoop := c.loops-1 != 0
    ordinal := f.outer}
  have newSlot : counted.slots.frames i = some {f with visits := f.visits-1} := by
    change (if i = i then _ else _) = _; rw [if_pos rfl]
  obtain ⟨live,smaller,frameIdx⟩ := prior atFrame v.depth
  obtain ⟨_,shallower,ordIdx⟩ := prior atOrdinal v.loops
  have stopped := Step.call_repeat_end ⟨false,false⟩ (Step.withSourceRepeat h) c counted i j f
    {f with visits := f.visits-1} endPC live frameIdx ordIdx v.slot (by change (1 : UInt16) ≠ 0; decide) rfl
    (Step.sourceNext_last c i j f v.slot rfl) newSlot
  have ends : p.limit.toNat < 2^32 := at_.endPC ▸ narrow
  refine ⟨t,stopped,by simp [t,f,words,Nat.mod_eq_of_lt (show start+size < 2^32 by omega)],?_,rfl⟩
  refine ⟨UInt64.toNat_inj.mp (by simp [t,f,words,Nat.mod_eq_of_lt ends]),smaller,shallower,
    by simpa only [t,shallower] using restoreLoop at_,rfl,?_,v.kept.2⟩
  intro k below
  have diff : k ≠ i := by intro eq; subst k; omega
  change (if k = i then _ else _) = _
  rw [if_neg diff]; exact v.kept.1 k below

/-- On a non-final visit the same C helper decrements uint16_t visits and
increments uint8_t ordinal. The rewind lands on the physical body. -/
theorem rewind {p c : Machine σ} (v : Visit p c i j start size ord (remaining+2))
    (atFrame : i.val = p.depth.toNat) (atOrdinal : j.val = p.loops.toNat)
    (endPC : c.pos = c.limit) (narrow : start+size < 2^32) (width : size < 256)
    (byte : ord+1 < 256) (half : remaining+2 < 65536)
    (h : Step.Mode → Machine σ → Option (Status × Machine σ)) :
    ∃ t, Step.call ⟨false,false⟩ (Step.withSourceRepeat h) c = some (.more,t) ∧
      t.pos.toNat = start ∧ Visit p t i j start size (ord+1) (remaining+1) ∧ t.payload = c.payload := by
  let f := words p start size (remaining+2)
  let t := Step.revisited c i j f ord.toUInt8
  obtain ⟨live,_,frameIdx⟩ := prior atFrame v.depth
  obtain ⟨_,_,ordIdx⟩ := prior atOrdinal v.loops
  have many : 1 < f.visits.toNat := by simp [f,words,Nat.mod_eq_of_lt half]
  have advance := Step.call_repeat_again ⟨false,false⟩ (Step.withSourceRepeat h) c t i j f
    endPC live frameIdx ordIdx v.slot (by intro z; simp [z] at many)
    (Step.sourceNext_again c i j f v.slot many ord.toUInt8 v.value)
  have sz : f.len.toUInt32.toNat = size := by simp [f,words,Nat.mod_eq_of_lt width]
  have high : f.resume.toNat = start+size := by simp [f,words,Nat.mod_eq_of_lt narrow]
  have le : f.len.toUInt32 ≤ f.resume := by rw [UInt32.le_iff_toNat_le,sz,high]; omega
  have pos : t.pos.toNat = start := by
    change (f.resume-f.len.toUInt32).toUInt64.toNat = _
    rw [UInt32.toNat_toUInt64,UInt32.toNat_sub_of_le _ _ le,sz,high]; omega
  have visits : f.visits - 1 = (remaining+1).toUInt16 := by
    apply UInt16.toNat_inj.mp
    have ge : (1 : UInt16) ≤ f.visits := by simp [UInt16.le_iff_toNat_le]; omega
    rw [UInt16.toNat_sub_of_le _ _ ge]
    simp [f,words,Nat.mod_eq_of_lt half,Nat.mod_eq_of_lt (show remaining+1 < 65536 by omega)]
  have ordAdd : ord.toUInt8 + 1 = (ord+1).toUInt8 := UInt8.toNat_inj.mp (by
    simp [UInt8.toNat_add, Nat.mod_eq_of_lt (show ord < 256 by omega)])
  refine ⟨t,advance,pos,⟨v.depth,v.loops,?_,?_,?_,v.limit,v.inLoop,ordAdd⟩,rfl⟩
  · constructor
    · intro k below
      have diff : k ≠ i := by intro eq; subst k; omega
      change (if k = i then _ else _) = _
      rw [if_neg diff]; exact v.kept.1 k below
    · intro k below
      have diff : k ≠ j := by intro eq; subst k; omega
      change (if k = j then _ else _) = _
      rw [if_neg diff]; exact v.kept.2 k below
  · change (if i = i then some {f with visits := f.visits-1} else _) = _
    rw [if_pos rfl,visits]; rfl
  · change (if j = j then some _ else _) = _
    rw [if_pos rfl,ordAdd]

end RegScript.CSource.ExecRange.Repeat
