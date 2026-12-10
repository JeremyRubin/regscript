import RegScript.CSourceScanStack

namespace RegScript.CSource.ExecuteControl
open Driver Step Native.Execute

abbrev Frame := FrameEnd.FrameWords

/-- C indexes live slots from the outside in. Native execution lists the
innermost frame first. Each repeat records the ordinal to restore when its
last visit finishes, even when an IF separates it from its enclosing loop. -/
inductive Slots (cells : Scratch) : UInt64 → List Saved → Bytes → Prop where
  | nil {hi} : Slots cells hi [] []
  | branch {hi fs ids} (f : Frame) (i : Fin 36) (idx : i.val = fs.length)
      (slot : cells.frames i = some f) (branch : f.visits = 0) (room : ifs fs < 32)
      (parent : Slots cells f.parentEnd.toUInt64 fs ids) : Slots cells hi (f.view :: fs) ids
  | loop {hi fs ids} (f : Frame) (i : Fin 36) (idx : i.val = fs.length)
      (slot : cells.frames i = some f) (live : f.visits ≠ 0)
      (j : Fin 4) (ord : UInt8) (ordIdx : j.val = ids.length)
      (ordSlot : cells.ordinals j = some ord) (outer : f.outer = ids.headD 0)
      (stop : hi = f.resume.toUInt64) (body : f.len.toUInt32 ≤ f.resume)
      (parent : Slots cells f.parentEnd.toUInt64 fs ids) :
      Slots cells hi (f.view :: fs) (ord :: ids)

theorem Slots.transport {cells : Scratch} {hi fs ids} (rep : Slots cells hi fs ids)
    (other : Scratch)
    (frames : ∀ i : Fin 36, i.val < fs.length → other.frames i = cells.frames i)
    (ordinals : ∀ j : Fin 4, j.val < ids.length → other.ordinals j = cells.ordinals j) :
    Slots other hi fs ids := by
  induction rep with
  | nil => exact .nil
  | branch f i idx slot branch room parent ih =>
    exact .branch f i idx ((frames i (by simp [idx])).trans slot) branch room
      (ih (fun k hk => frames k (by simp; omega)) ordinals)
  | loop f i idx slot live j ord ordIdx ordSlot outer stop body parent ih =>
    exact .loop f i idx ((frames i (by simp [idx])).trans slot) live j ord ordIdx
      ((ordinals j (by simp [ordIdx])).trans ordSlot) outer stop body
      (ih (fun k hk => frames k (by simp; omega)) (fun k hk => ordinals k (by simp; omega)))

theorem Slots.counts {cells : Scratch} {hi fs ids} (rep : Slots cells hi fs ids) :
    loops fs = ids.length ∧ ifs fs + ids.length = fs.length := by
  induction rep with
  | nil => simp [loops, ifs]
  | branch f i idx slot isIf room parent ih =>
    simp [loops, ifs, FrameEnd.FrameWords.view, isIf] at ih ⊢
    omega
  | loop f i idx slot live j ord ordIdx ordSlot outer stop body parent ih =>
    have nz : f.visits.toNat ≠ 0 := fun h => live (UInt16.toNat_inj.mp h)
    simp [loops, ifs, FrameEnd.FrameWords.view, nz] at ih ⊢
    omega

/-- Inactive frame words and ordinal bytes may be indeterminate. The
payload is related independently by the opcode semantics. -/
inductive Rep (s : Step.State μ) : Native.Execute.State → Prop where
  | mk {fs} (ids : Bytes) (depth : s.depth.toNat = fs.length)
      (loops : s.loops.toNat = ids.length) (inLoop : s.inLoop = !ids.isEmpty)
      (ordinal : s.ordinal = ids.headD 0) (slots : Slots s.slots s.limit fs ids) :
      Rep s ⟨s.pos.toNat, s.limit.toNat, fs, ids.map UInt8.toNat⟩

theorem Rep.start (s : Step.State μ) (depth : s.depth = 0) (loops : s.loops = 0)
    (outside : s.inLoop = false) (ordinal : s.ordinal = 0) :
    Rep s ⟨s.pos.toNat, s.limit.toNat, [], []⟩ :=
  .mk [] (depth ▸ rfl) (loops ▸ rfl) outside ordinal .nil

theorem Rep.advance {s : Step.State μ} {t : Native.Execute.State} (rep : Rep s t)
    (pc : UInt64) (payload : ν) :
    Rep ({s with pos := pc, payload := payload} : Step.State ν) {t with pc := pc.toNat} := by
  cases rep with
  | mk ids d n l o slots => exact .mk ids d n l o slots

private theorem prior {n : Nat} {x : UInt32} (i : Fin n) (count : x.toNat = i.val + 1) :
    (x - 1).toNat = i.val ∧ wordIndex n (x - 1) = some i := by
  have positive : (1 : UInt32) ≤ x := by simp [UInt32.le_iff_toNat_le, count]
  have off : (x - 1).toNat = i.val := by rw [UInt32.toNat_sub_of_le _ _ positive, count]; rfl
  refine ⟨off, ?_⟩
  unfold wordIndex
  split
  · exact congrArg some (Fin.ext off)
  · simp_all

/-- At a physical frame boundary both machines either complete or take
one step. Every continuing step reestablishes the correspondence for the
whole stack, including all enclosing ordinals and the opaque payload. -/
theorem step_end (ctx : VM.Context) (wire : Bytes) (st : VM.Machine)
    (header : Step.Mode → Step.State μ → Option (Status × Step.State μ))
    {s : Step.State μ} {t : Native.Execute.State} (rep : Rep s t) (atEnd : s.pos = s.limit) :
    (Step.call ⟨false, false⟩ (withSourceRepeat header) s = some (.complete, s) ∧
      executionStep ctx wire (t, st) = some (.inl st)) ∨
    ∃ c next, Step.call ⟨false, false⟩ (withSourceRepeat header) s = some (.more, c) ∧
      executionStep ctx wire (t, st) = some (.inr (next, st)) ∧ Rep c next ∧ c.payload = s.payload := by
  cases rep with
  | @mk fs ids depth loops inLoop ordinal slots =>
    generalize limEq : s.limit = hi at slots
    cases slots with
    | nil =>
      subst_vars
      exact .inl ⟨Step.call_complete _ _ _ atEnd (UInt32.toNat_inj.mp depth),
        atEnd ▸ FrameEnd.executionStep_done ctx wire s.limit.toNat [] st⟩
    | @branch hi fs ids f i idx slot branch room parent =>
      subst hi
      have count : s.depth.toNat = i.val + 1 := by simpa [idx] using depth
      have nz : s.depth ≠ 0 := by intro z; simp [z] at count
      obtain ⟨dec, top⟩ := prior i count
      have c := Step.call_if ⟨false,false⟩ (withSourceRepeat header) s i f atEnd nz top slot branch
      simp only [Bool.false_and, Bool.false_eq_true, if_false] at c
      have n := FrameEnd.executionStep_resume ctx wire s.limit.toNat st f fs ids
        (by simp [branch]) (by simp [branch])
      rw [atEnd]
      refine .inr ⟨_, _, c, n, ?_, rfl⟩
      simpa [FrameEnd.nextState, FrameEnd.nextPC, FrameEnd.nextLimit, FrameEnd.again, branch] using
        (Rep.mk (s := {s with
          pos := f.resume.toUInt64
          limit := f.parentEnd.toUInt64
          depth := s.depth - 1}) ids (dec.trans idx) loops inLoop ordinal parent)
    | @loop hi fs ids f i idx slot live j ord ordIdx ordSlot outer stop body parent =>
      subst hi
      have count : s.depth.toNat = i.val + 1 := by simpa [idx] using depth
      have lc : s.loops.toNat = j.val + 1 := by simpa [ordIdx] using loops
      obtain ⟨dec, top⟩ := prior i count
      obtain ⟨ldec, topOrd⟩ := prior j lc
      have nz : s.depth ≠ 0 := by intro z; simp [z] at count
      by_cases last : f.visits = 1
      · have restored : ∀ x ∈ (ord :: ids).tail.head?, x = f.outer := by
          cases ids <;> simp_all
        obtain ⟨c,n⟩ := Step.execute_repeat_pop ctx wire st (ord :: ids) fs header
          s i j f atEnd nz top topOrd slot last restored
        refine .inr ⟨_, _, c, n, .mk ids (dec.trans idx) (ldec.trans ordIdx) ?_ outer ?_, rfl⟩
        · change (s.loops - 1 != 0) = !ids.isEmpty
          have eq : (s.loops - 1 = 0) ↔ ids.length = 0 := by
            rw [← UInt32.toNat_inj, ldec, ordIdx]; rfl
          cases ids <;> simp_all
        · apply parent.transport
          · intro k hk
            have diff : k ≠ i := fun e => by subst k; omega
            change (if k = i then _ else _) = _
            rw [if_neg diff]
          · intros; rfl
      · have more : 1 < f.visits.toNat := by
          have n0 : f.visits.toNat ≠ 0 := fun h => live (UInt16.toNat_inj.mp h)
          have n1 : f.visits.toNat ≠ 1 := fun h => last (UInt16.toNat_inj.mp h)
          omega
        obtain ⟨c,n⟩ := Step.execute_repeat_again ctx wire st ids fs header s i j f ord atEnd
          stop nz top topOrd slot more ordSlot body
        refine .inr ⟨_, _, c, n, .mk _ depth loops inLoop rfl ?_, rfl⟩
        refine Slots.loop {f with visits := f.visits - 1} i idx ?_ ?_ j (ord + 1) ordIdx ?_
          outer stop body ?_
        · change (if i = i then some _ else _) = some _
          rw [if_pos rfl]
        · have le : (1 : UInt16) ≤ f.visits := by simp [UInt16.le_iff_toNat_le]; omega
          intro z
          have eq := congrArg UInt16.toNat z
          simp [UInt16.toNat_sub_of_le _ _ le] at eq
          omega
        · change (if j = j then some _ else _) = some _
          rw [if_pos rfl]
        · apply parent.transport
          · intro k hk
            have diff : k ≠ i := fun e => by subst k; omega
            change (if k = i then _ else _) = _
            rw [if_neg diff]
          · intro k hk
            have diff : k ≠ j := fun e => by subst k; omega
            change (if k = j then _ else _) = _
            rw [if_neg diff]

end RegScript.CSource.ExecuteControl
