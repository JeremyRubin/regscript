import RegScript.CSourceStepRepeat
import RegScript.CSourcePasses

namespace RegScript.CSource.ScanStack
open Driver Step Native.Execute
open Native

abbrev Frame := FrameEnd.FrameWords

/-- The innermost saved range is the highest live C frame. Inactive
frame slots and the four uninitialized ordinal bytes remain arbitrary. -/
inductive Slots (cells : Fin 36 → Option Frame) : List Scan.Saved → Prop where
  | nil : Slots cells []
  | cons {f : Scan.Saved} {fs} (i : Fin 36) (idx : i.val = fs.length)
    (word : Frame) (atSlot : cells i = some word) (visits : word.visits = if f.loop then 1 else 0)
    (resume : word.resume.toNat = f.resume) (parent : word.parentEnd.toNat = f.parentEnd)
    (tail : Slots cells fs) : Slots cells (f :: fs)

private theorem Slots.transport {cells : Fin 36 → Option Frame} {fs} (rep : Slots cells fs)
    (other : Fin 36 → Option Frame) (same : ∀ i : Fin 36, i.val < fs.length → other i = cells i) :
    Slots other fs := by
  induction rep with
  | nil => exact .nil
  | @cons f fs i idx word atSlot visits resume parent tail ih =>
    have lt : i.val < (f :: fs).length := by simp [idx]
    exact .cons i idx word ((same i lt).trans atSlot) visits resume parent
      (ih (fun j hj => same j (by simp; omega)))

structure Rep (s : Step.State μ) (t : Scan.State) : Prop where
  pos : s.pos.toNat = t.pc
  limit : s.limit.toNat = t.limit
  depth : s.depth.toNat = t.frames.length
  loops : s.loops.toNat = Scan.loops t.frames
  slots : Slots s.slots.frames t.frames

def push (s : Step.State μ) (i : Fin 36) (f : Frame) (pc lim : UInt64) (loop : Bool) : Step.State μ :=
  {s with
    slots.frames := fun j => if j = i then some f else s.slots.frames j
    pos := pc
    limit := lim
    depth := s.depth + 1
    loops := if loop then s.loops + 1 else s.loops}

theorem Rep.push {s : Step.State μ} {t : Scan.State} (rep : Rep s t)
    (i : Fin 36) (f : Frame) (pc lim : UInt64) (loop : Bool)
    (idx : i.val = t.frames.length) (visits : f.visits = if loop then 1 else 0) :
    Rep (ScanStack.push s i f pc lim loop)
      ⟨pc.toNat, lim.toNat, ⟨loop, f.resume.toNat, f.parentEnd.toNat⟩ :: t.frames⟩ := by
  have room : t.frames.length < 36 := idx ▸ i.isLt
  have loopsLe : Scan.loops t.frames ≤ t.frames.length := List.countP_le_length
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · simp [ScanStack.push, UInt32.toNat_add, rep.depth]
    omega
  · cases loop <;> simp [ScanStack.push, UInt32.toNat_add, rep.loops, Scan.loops]
    change Scan.loops t.frames + 1 < 4294967296
    omega
  · apply Slots.cons i idx f (by simp [ScanStack.push]) visits rfl rfl
    apply rep.slots.transport
    intro j lt
    have diff : j ≠ i := fun eq => by subst j; omega
    simp [ScanStack.push, diff]

theorem Rep.advance {s : Step.State μ} {t : Scan.State} (rep : Rep s t) (pc : UInt64) :
    Rep {s with pos := pc} {t with pc := pc.toNat} :=
  ⟨rfl, rep.limit, rep.depth, rep.loops, rep.slots⟩

theorem Rep.start (s : Step.State μ) (limit : Nat) (hp : s.pos = 0) (hl : s.limit.toNat = limit)
    (hd : s.depth = 0) (hn : s.loops = 0) : Rep s ⟨0, limit, []⟩ :=
  ⟨hp ▸ rfl, hl, hd ▸ rfl, hn ▸ rfl, .nil⟩

private theorem prior_index {n : Nat} {x : UInt32} (i : Fin n) (count : x.toNat = i.val + 1) :
    wordIndex n (x - 1) = some i := by
  have positive : (1 : UInt32) ≤ x := by simp [UInt32.le_iff_toNat_le, count]
  have off : (x - 1).toNat = i.val := by rw [UInt32.toNat_sub_of_le _ _ positive, count]; rfl
  unfold wordIndex
  split
  · exact congrArg some (Fin.ext off)
  · simp_all

/-- At a range boundary the imported walker either completes, rescans an
IF's second arm, or pops the active C frame. Popping a REPEAT calls the
imported decrement function. The scan never uses the ordinal byte in that
slot, and no other live frame or machine payload changes. -/
theorem step_end (wire : Bytes) (header : Step.Mode → Step.State μ → Option (Driver.Status × Step.State μ))
    {s : Step.State μ} {t : Scan.State} (rep : Rep s t) (atEnd : s.pos = s.limit)
    (bound : Scan.loops t.frames ≤ 4) :
    match Scan.step wire t with
    | .inl tag => ∃ u, Step.call ⟨true, false⟩ (withSourceRepeat header) s = some (scanTag tag, u) ∧
        u.payload = s.payload
    | .inr next => ∃ u, Step.call ⟨true, false⟩ (withSourceRepeat header) s = some (.more, u) ∧
        Rep u next ∧ u.payload = s.payload := by
  obtain ⟨pc, lim, fs⟩ := t
  obtain ⟨pos, limit, depth, loops, slots⟩ := rep
  dsimp only at pos limit depth loops slots bound
  have endEq : pc = lim := pos.symm.trans ((congrArg UInt64.toNat atEnd).trans limit)
  rw [Scan.step, if_pos endEq]
  cases slots with
  | nil =>
    have zero : s.depth = 0 := UInt32.toNat_inj.mp depth
    exact ⟨s, Step.call_complete _ _ _ atEnd zero, rfl⟩
  | @cons f fs i idx word atSlot visits resume parent tail =>
    dsimp only [List.length_cons] at depth
    have dt : s.depth.toNat = i.val + 1 := by omega
    have nonzero : s.depth ≠ 0 := by intro eq; simp [eq] at dt
    have top := prior_index i dt
    have before : (s.depth - 1).toNat = fs.length := by
      rw [UInt32.toNat_sub_of_le _ _ (by simp [UInt32.le_iff_toNat_le, dt]), depth]
      rfl
    cases k : f.loop with
    | false =>
      have noLoop : s.loops.toNat = Scan.loops fs := by simpa [Scan.loops, k] using loops
      have isIf : word.visits = 0 := by simpa [k] using visits
      have act := Step.call_if ⟨true,false⟩ (withSourceRepeat header) s i word atEnd nonzero top atSlot isIf
      by_cases inside : pc < f.resume
      · have phy : s.pos < word.resume.toUInt64 := by
          simpa [UInt64.lt_iff_toNat_lt, pos, resume] using inside
        simp only [k, Bool.not_false, inside, decide_true, Bool.and_self, if_true]
        rw [if_pos (by simp [phy])] at act
        exact ⟨_, act, ⟨pos, by simpa using resume, depth, loops,
          .cons i idx word atSlot visits resume parent tail⟩, rfl⟩
      · have phy : ¬ s.pos < word.resume.toUInt64 := by
          simpa [UInt64.lt_iff_toNat_lt, pos, resume] using inside
        simp only [k, Bool.not_false, inside, decide_false, Bool.and_false, Bool.false_eq_true, if_false]
        rw [if_neg (by simp [phy])] at act
        exact ⟨_, act, ⟨by simpa using resume, by simpa using parent, before, noLoop, tail⟩, rfl⟩
    | true =>
      have lcount : s.loops.toNat = Scan.loops fs + 1 := by simpa [Scan.loops, k] using loops
      have room : Scan.loops fs < 4 := by rw [← loops] at bound; omega
      let j : Fin 4 := ⟨_, room⟩
      have loopSlot := prior_index j lcount
      have last : word.visits = 1 := by simpa [k] using visits
      have act := (Step.scan_repeat_pop wire fs header s i j word atEnd nonzero top loopSlot atSlot last).1
      simp only [k, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false]
      refine ⟨_, act, ⟨by simpa using resume, by simpa using parent, before, ?_, ?_⟩, rfl⟩
      · change (s.loops - 1).toNat = Scan.loops fs
        rw [UInt32.toNat_sub_of_le _ _ (by simp [UInt32.le_iff_toNat_le, lcount]), lcount]
        rfl
      · apply tail.transport
        intro k hk
        have neq : k ≠ i := fun e => by subst k; omega
        change (if k = i then some _ else s.slots.frames k) = s.slots.frames k
        rw [if_neg neq]

end RegScript.CSource.ScanStack
