import RegScript.CSource.Walk.Evaluation
import RegScript.CSource.Walk.Repeat

namespace RegScript.CSource.Step
open Native.Execute

private def addr : Repeat.Field → Nat
  | .visits => 0 | .length => 1 | .stop => 2 | .ordinal => 3 | .machineOrdinal => 4 | .cursor => 5

private def locations : Repeat.Locations := ⟨addr, by
  intro f g same
  cases f <;> cases g <;> first | rfl | contradiction⟩

/-- Six disjoint storage locations reached by the actual helper. The ordinal
array slot is represented even when its contents are indeterminate. -/
private def heap (s : State μ) (f : FrameEnd.FrameWords) (j : Fin 4) : Repeat.Heap
  | 0 => some (.half f.visits)
  | 1 => some (.byte f.len)
  | 2 => some (.word f.resume)
  | 3 => (s.slots.ordinals j).map .byte
  | 4 => some (.byte s.ordinal)
  | 5 => some (.size s.pos)
  | _ => none

private def slotByte : Repeat.Scalar → Option UInt8
  | .byte n => some n
  | _ => none

private def replaceSlot {n : Nat} (slots : Fin n → α) (i : Fin n) (v : α) : Fin n → α :=
  fun j => if j = i then v else slots j

private theorem slotByte_roundtrip (v : Option UInt8) :
    (v.map Repeat.Scalar.byte).mapM slotByte = some v := by cases v <;> rfl

/-- Call the imported next_repeat. Project all mutable fields from the result;
all other slots and the opaque machine payload are carried across the call. -/
def sourceNext (i : Fin 36) (j : Fin 4) (s : State μ) : Option (Bool × State μ) := do
  let f ← s.slots.frames i
  let (again, out) ← Repeat.call locations (heap s f j)
  let .half visits ← out (addr .visits) | none
  let ordinal ← (out (addr .ordinal)).mapM slotByte
  let .byte machine ← out (addr .machineOrdinal) | none
  let .size pc ← out (addr .cursor) | none
  let frames := replaceSlot s.slots.frames i (some {f with visits})
  let ordinals := replaceSlot s.slots.ordinals j ordinal
  return (again, {s with slots := ⟨frames, ordinals⟩, pos := pc, ordinal := machine})

/-- Only walk_header remains an external call in this dispatcher. -/
def withSourceRepeat (header : Mode → State μ → Option (Driver.Status × State μ)) : Helpers μ :=
  ⟨header, sourceNext⟩

def counted (s : State μ) (i : Fin 36) (f : FrameEnd.FrameWords) : State μ :=
  {s with slots.frames := replaceSlot s.slots.frames i (some {f with visits := f.visits - 1})}

private theorem preserveSlot (slots : Fin n → Option α) (i : Fin n) :
    replaceSlot slots i (slots i) = slots := by funext j; by_cases h : j = i <;> simp [replaceSlot, h]

theorem sourceNext_last (s : State μ) (i : Fin 36) (j : Fin 4) (f : FrameEnd.FrameWords)
    (slot : s.slots.frames i = some f) (last : f.visits = 1) :
    sourceNext i j s = some (false, counted s i f) := by
  have one : heap s f j (locations.addr .visits) = some (.half 1) := by simp [heap, locations, addr, last]
  simp only [sourceNext, slot, bind, Option.bind_some]
  rw [Repeat.call_last _ _ one]
  simp [heap, addr, locations, Repeat.put, slotByte_roundtrip, counted, last, preserveSlot]

def revisited (s : State μ) (i : Fin 36) (j : Fin 4) (f : FrameEnd.FrameWords) (ordinal : UInt8) : State μ :=
  {counted s i f with
    slots.ordinals := replaceSlot s.slots.ordinals j (some (ordinal + 1))
    pos := (f.resume - f.len.toUInt32).toUInt64
    ordinal := ordinal + 1}

theorem sourceNext_again (s : State μ) (i : Fin 36) (j : Fin 4) (f : FrameEnd.FrameWords)
    (slot : s.slots.frames i = some f) (revisit : 1 < f.visits.toNat) (ord : UInt8)
    (value : s.slots.ordinals j = some ord) :
    sourceNext i j s = some (true, revisited s i j f ord) := by
  let v : Repeat.Values := ⟨f.visits, f.len, f.resume, ord, s.ordinal, s.pos⟩
  have live : Repeat.Live locations (heap s f j) v := by
    intro fld
    cases fld <;> simp [v, locations, addr, heap, Repeat.Values.field, value]
  have nonzero : v.visits ≠ 0 := by change f.visits ≠ 0; intro zero; simp [zero] at revisit
  have again : FrameEnd.again v.visits = true := by simpa [v, FrameEnd.again, UInt16.lt_iff_toNat_lt] using revisit
  simp only [sourceNext, slot, bind, Option.bind_some]
  rw [Repeat.call_eq _ _ _ live nonzero]
  simp [again, Repeat.afterCall, locations, Repeat.put, addr, slotByte, FrameEnd.nextPC, v, revisited, counted]

/-- On a scan, the physical REPEAT is visited once. Popping it through both
imported functions needs no initialized ordinal array slot. -/
theorem scan_repeat_pop (wire : Bytes) (rest : List Native.Scan.Saved)
    (header : Mode → State μ → Option (Driver.Status × State μ)) (s : State μ)
    (i : Fin 36) (j : Fin 4) (f : FrameEnd.FrameWords)
    (atEnd : s.pos = s.limit) (live : s.depth ≠ 0) (top : wordIndex 36 (s.depth - 1) = some i)
    (loopSlot : wordIndex 4 (s.loops - 1) = some j) (slot : s.slots.frames i = some f)
    (last : f.visits = 1) :
    let saved : Native.Scan.Saved := ⟨true, f.resume.toNat, f.parentEnd.toNat⟩
    let t := {counted s i f with
      loops := s.loops - 1
      depth := s.depth - 1
      pos := f.resume.toUInt64
      limit := f.parentEnd.toUInt64}
    call ⟨true, false⟩ (withSourceRepeat header) s = some (.more, t) ∧
    Native.Scan.step wire ⟨s.pos.toNat, s.limit.toNat, saved :: rest⟩ =
      .inr ⟨t.pos.toNat, t.limit.toNat, rest⟩ := by
  constructor
  · rw [call_repeat_end _ _ _ _ i j f {f with visits := f.visits - 1}
      atEnd live top loopSlot slot (by simp [last]) rfl (sourceNext_last _ _ _ _ slot last)
      (by simp [counted, replaceSlot])]
    rfl
  · simp [Native.Scan.step, atEnd]

/-- Final execution visit restores the enclosing machine ordinal. The
unread inputs, cached digests and other opaque payload remain untouched. -/
theorem execute_repeat_pop (ctx : VM.Context) (wire : Bytes) (st : VM.Machine) (ids : Bytes)
    (rest : List Native.Execute.Saved) (header : Mode → State μ → Option (Driver.Status × State μ))
    (s : State μ) (i : Fin 36) (j : Fin 4) (f : FrameEnd.FrameWords)
    (atEnd : s.pos = s.limit) (live : s.depth ≠ 0) (top : wordIndex 36 (s.depth - 1) = some i)
    (loopSlot : wordIndex 4 (s.loops - 1) = some j) (slot : s.slots.frames i = some f)
    (last : f.visits = 1) (outer : ∀ x ∈ ids.tail.head?, x = f.outer) :
    let t := {counted s i f with
      loops := s.loops - 1
      depth := s.depth - 1
      pos := f.resume.toUInt64
      limit := f.parentEnd.toUInt64
      inLoop := s.loops - 1 != 0
      ordinal := f.outer}
    call ⟨false, false⟩ (withSourceRepeat header) s = some (.more, t) ∧
    executionStep ctx wire (⟨s.pos.toNat, s.limit.toNat, f.view :: rest, ids.map UInt8.toNat⟩, st) =
      some (.inr (⟨t.pos.toNat, t.limit.toNat, rest, ids.tail.map UInt8.toNat⟩, st)) := by
  constructor
  · rw [call_repeat_end _ _ _ _ i j f {f with visits := f.visits - 1}
      atEnd live top loopSlot slot (by simp [last]) rfl (sourceNext_last _ _ _ _ slot last)
      (by simp [counted, replaceSlot])]
    rfl
  · rw [atEnd, FrameEnd.executionStep_resume ctx wire s.limit.toNat st f rest ids
      (by simp [last]) (fun _ => outer)]
    simp [FrameEnd.nextState, FrameEnd.nextPC, FrameEnd.nextLimit, FrameEnd.again, last]

/-- A continuing visit rewinds the physical reader, increments the same
ordinal slot and preserves depth, the frame suffix and machine payload. -/
theorem execute_repeat_again (ctx : VM.Context) (wire : Bytes) (st : VM.Machine) (tail : Bytes)
    (rest : List Native.Execute.Saved) (header : Mode → State μ → Option (Driver.Status × State μ))
    (s : State μ) (i : Fin 36) (j : Fin 4) (f : FrameEnd.FrameWords) (ord : UInt8)
    (atEnd : s.pos = s.limit) (bodyEnd : s.limit = f.resume.toUInt64)
    (live : s.depth ≠ 0) (top : wordIndex 36 (s.depth - 1) = some i)
    (loopSlot : wordIndex 4 (s.loops - 1) = some j) (slot : s.slots.frames i = some f)
    (more : 1 < f.visits.toNat) (value : s.slots.ordinals j = some ord)
    (bounded : f.len.toUInt32 ≤ f.resume) :
    let t := revisited s i j f ord
    call ⟨false, false⟩ (withSourceRepeat header) s = some (.more, t) ∧
    executionStep ctx wire (⟨s.pos.toNat, s.limit.toNat, f.view :: rest, (ord :: tail).map UInt8.toNat⟩, st) =
      some (.inr (⟨t.pos.toNat, t.limit.toNat, {f with visits := f.visits - 1}.view :: rest,
        ((ord + 1) :: tail).map UInt8.toNat⟩, st)) := by
  constructor
  · exact call_repeat_again _ _ _ _ i j f atEnd live top loopSlot slot
      (by intro zero; simp [zero] at more) (sourceNext_again s i j f slot more ord value)
  · rw [atEnd, FrameEnd.executionStep_resume ctx wire s.limit.toNat st f rest (ord :: tail)
      (fun _ => bounded) (by omega)]
    have again : FrameEnd.again f.visits = true := by simpa [FrameEnd.again, UInt16.lt_iff_toNat_lt] using more
    simp [FrameEnd.nextState, FrameEnd.nextPC, FrameEnd.nextLimit, FrameEnd.machineOrdinal,
      revisited, counted, again, bodyEnd]
    have sub64 : f.len.toUInt64 ≤ f.resume.toUInt64 := by
      simpa [UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le] using bounded
    rw [UInt32.toNat_sub_of_le _ _ bounded, UInt64.toNat_sub_of_le _ _ sub64]
    simp only [UInt8.toNat_toUInt32, UInt8.toNat_toUInt64, UInt32.toNat_toUInt64]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) f.resume.toNat_lt)).symm

end RegScript.CSource.Step
