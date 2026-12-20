import RegScript.CSource.Walk.Code
import RegScript.CSourceDriver
import RegScript.NativeLayout

namespace RegScript.CSource.Step
open Driver Native.Execute

/-- The two parameters are passed by value. Layout and machine cells are
mutable, but a callee cannot change whether the caller's pointer is null. -/
structure Mode where
  scan : Bool
  layout : Bool

structure Layout where
  offset : UInt32
  start : Fin 4 → Option UInt64
  count : Fin 4 → Option UInt8
  ordinal : Fin 4 → Option UInt8
  next : UInt64
  result : UInt64

/-- Absolute reader offsets are size_t on the 64-bit ABI. Inactive arrays
may contain uninitialized slots. The opaque payload carries the remainder
of the machine and any memory visible to its services. -/
structure State (μ : Type) where
  pos : UInt64
  limit : UInt64
  depth : UInt32
  loops : UInt32
  slots : Scratch
  inLoop : Bool
  ordinal : UInt8
  layout : Layout
  payload : μ

/-- The caller fixes the original program span. The second call receives the
actual borrowed frame and ordinal indices. A missing result models an invalid
memory access or a call outside the supplied semantics, distinct from INVALID. -/
structure Helpers (μ : Type) where
  header : Mode → State μ → Option (Status × State μ)
  nextRepeat : Fin 36 → Fin 4 → State μ → Option (Bool × State μ)

private structure Locals (μ : Type) where
  st : State μ
  frame : Option (Fin 36) := none
  header : Option Status := none
  start : Option UInt64 := none
  width : Option UInt64 := none

def wordIndex (n : Nat) (x : UInt32) : Option (Fin n) :=
  if h : x.toNat < n then some ⟨_, h⟩ else none

private def frame (l : Locals μ) := l.frame.bind l.st.slots.frames

private def test (m : Mode) (h : Helpers μ) (l : Locals μ) (c : Test) : Option (Bool × Locals μ) := do
  let s := l.st
  match c with
  | .hasHeader => return (s.pos != s.limit, l)
  | .empty => return (s.depth == 0, l)
  | .visits => return ((← frame l).visits != 0, l)
  | .again =>
    let i ← l.frame
    let j ← wordIndex 4 (s.loops - 1)
    let (again, t) ← h.nextRepeat i j s
    return (again, {l with st := t})
  | .layout => return (m.layout, l)
  | .target =>
    let f ← frame l
    return (s.layout.offset >= f.resume - f.len.toUInt32 && s.layout.offset < f.resume, l)
  | .execute => return (!m.scan, l)
  | .falseArm =>
    if !m.scan then return (false, l)
    return (s.pos < (← frame l).resume.toUInt64, l)

private abbrev Result (μ : Type) := Option (Status × State μ)
private abbrev Next (μ : Type) := Locals μ → Result μ

private def action (m : Mode) (h : Helpers μ) (l : Locals μ) (a : Action) (k : Next μ) : Option (Status × State μ) := do
  let s := l.st
  match a with
  | .reader => k l
  | .header =>
    let (out, t) ← h.header m s
    k {l with st := t, header := out}
  | .returnHeader =>
    let out ← l.header
    return (if out = .complete then .more else out, s)
  | .complete => return (.complete, s)
  | .more => return (.more, s)
  | .frame => k {l with frame := some (← wordIndex 36 (s.depth - 1))}
  | .decLoops => k {l with st.loops := s.loops - 1}
  | .start =>
    let i ← wordIndex 4 s.loops
    k {l with start := some (← s.layout.start i)}
  | .width => k {l with width := some (s.layout.next - (← l.start))}
  | .addResult =>
    let i ← wordIndex 4 s.loops
    let delta := (← l.width) * (← s.layout.ordinal i).toUInt64
    k {l with st.layout.result := s.layout.result + delta}
  | .next =>
    let i ← wordIndex 4 s.loops
    let n := (← l.start) + (← l.width) * ((← s.layout.count i).toUInt64 + 1)
    k {l with st.layout.next := n}
  | .inLoop => k {l with st.inLoop := s.loops != 0}
  | .outer => k {l with st.ordinal := (← frame l).outer}
  | .falseLimit => k {l with st.limit := (← frame l).resume.toUInt64}
  | .pos => k {l with st.pos := (← frame l).resume.toUInt64}
  | .limit => k {l with st.limit := (← frame l).parentEnd.toUInt64}
  | .decDepth => k {l with st.depth := s.depth - 1}

private def branch (m : Mode) (h : Helpers μ) (c : Test) (yes no : Next μ) (l : Locals μ) : Option (Status × State μ) := do
  let (cond, next) ← test m h l c
  if cond then yes next else no next

private def eval (m : Mode) (h : Helpers μ) : Code → Next μ → Next μ
  | .act a, k => fun l => action m h l a k
  | .seq a b, k => eval m h a (eval m h b k)
  | .single c a, k => branch m h c (fun l => action m h l a k) k
  | .branch c b, k => branch m h c (eval m h b k) k
  | .elseIf a yes b other, k => branch m h a (eval m h yes k) (branch m h b (eval m h other k) k)

def runCode (code : Code) (m : Mode) (h : Helpers μ) (s : State μ) : Option (Status × State μ) :=
  eval m h code (fun _ => none) ⟨s, none, none, none, none⟩

private theorem eval_flatten (m : Mode) (h : Helpers μ) (p : Code) (rest : Option Code)
    (k : Next μ) :
    eval m h (p.flatten rest) k = eval m h p (rest.elim k fun q => eval m h q k) := by
  induction p generalizing rest k with
  | seq x y ihx ihy => simp only [Code.flatten, ihx, Option.elim_some, ihy, eval]
  | act | single => cases rest <;> rfl
  | branch t x ih => cases rest <;> simp [Code.flatten, Code.prepend, eval, ih]
  | elseIf t x u y ihx ihy =>
    cases rest <;> simp [Code.flatten, Code.prepend, eval, ihx, ihy]

/-- Recovery preserves execution for any step program. Early returns,
missing helper results and mutations all use the same continuation. -/
theorem run_recovered (p : Code) (m : Mode) (h : Helpers μ) (s : State μ) :
    (Walk.decodeStep ((RestrictedC.Verifier.Walk.stepHandler p).tree false)).bind
        (fun q => runCode q m h s) = runCode p m h s := by
  rw [(Walk.step_iff _ p).mpr rfl, Option.bind_some]
  simp only [runCode, eval_flatten, Option.elim_none]

/-- Semantics of the complete default-build production dispatch body. Reader
and frame locals alias the same live storage throughout the call. In
particular, frame fields are reread after an external next_repeat call. -/
def call (m : Mode) (h : Helpers μ) (s : State μ) : Option (Status × State μ) :=
  (Walk.decodeStep Walk.stepCode.val).bind fun p => runCode p m h s

/-- Includes undefined calls. No totality, scan mode, or well-formed
stack premise is needed for the syntax round trip. -/
theorem call_eq (m : Mode) (h : Helpers μ) (s : State μ) :
    call m h s = runCode body m h s := by
  have same := (Walk.step_iff Walk.stepCode.val body).mp Walk.step_selected
  rw [call, same, run_recovered]

/-- At a header, COMPLETE is normalized to WALK_MORE and all helper effects
are carried through, including effects on INVALID and SUCCESS_MARKER. -/
theorem call_header (m : Mode) (h : Helpers μ) (s : State μ) (inside : s.pos ≠ s.limit) :
    call m h s = (h.header m s).map (fun (out, t) => (if out = .complete then .more else out, t)) := by
  cases got : h.header m s with
  | none => simp [call_eq, runCode, body, eval, action, branch, test, inside, got]
  | some v =>
    obtain ⟨out, t⟩ := v
    simp [call_eq, runCode, body, eval, action, branch, test, inside, got]


theorem call_complete (m : Mode) (h : Helpers μ) (s : State μ)
    (atEnd : s.pos = s.limit) (empty : s.depth = 0) :
    call m h s = some (.complete, s) := by
  simp [call_eq, runCode, body, eval, action, branch, test, atEnd, empty]

/-- The existing IF frame is reused for the unscanned false arm. Otherwise
its parent range is restored and only its active depth changes. -/
theorem call_if (m : Mode) (h : Helpers μ) (s : State μ) (i : Fin 36) (f : FrameEnd.FrameWords)
    (atEnd : s.pos = s.limit) (live : s.depth ≠ 0) (top : wordIndex 36 (s.depth - 1) = some i)
    (slot : s.slots.frames i = some f) (isIf : f.visits = 0) :
    call m h s =
      if m.scan && s.pos < f.resume.toUInt64 then some (.more, {s with limit := f.resume.toUInt64})
      else some (.more, {s with pos := f.resume.toUInt64, limit := f.parentEnd.toUInt64, depth := s.depth - 1}) := by
  obtain ⟨scanning, layout⟩ := m
  cases scanning <;> by_cases more : s.limit < f.resume.toUInt64 <;>
    simp [call_eq, runCode, body, eval, action, branch, test, frame, atEnd, live, top, slot, isIf, more]

theorem call_repeat_again (m : Mode) (h : Helpers μ) (s t : State μ) (i : Fin 36) (j : Fin 4)
    (f : FrameEnd.FrameWords) (atEnd : s.pos = s.limit) (live : s.depth ≠ 0)
    (top : wordIndex 36 (s.depth - 1) = some i) (loopSlot : wordIndex 4 (s.loops - 1) = some j)
    (slot : s.slots.frames i = some f) (isRepeat : f.visits ≠ 0)
    (visit : h.nextRepeat i j s = some (true, t)) :
    call m h s = some (.more, t) := by
  simp [call_eq, runCode, body, eval, action, branch, test, frame, atEnd, live, top, loopSlot, slot, isRepeat, visit]

/-- On the last visit the caller restores the saved fields at the borrowed
frame address, even when the helper has updated that frame. -/
theorem call_repeat_end (m : Mode) (h : Helpers μ) (s t : State μ) (i : Fin 36) (j : Fin 4)
    (f saved : FrameEnd.FrameWords) (atEnd : s.pos = s.limit) (live : s.depth ≠ 0)
    (top : wordIndex 36 (s.depth - 1) = some i) (loopSlot : wordIndex 4 (s.loops - 1) = some j)
    (slot : s.slots.frames i = some f) (isRepeat : f.visits ≠ 0) (ordinary : m.layout = false)
    (visit : h.nextRepeat i j s = some (false, t)) (after : t.slots.frames i = some saved) :
    let k := t.loops - 1
    let p := {t with depth := t.depth - 1, loops := k, pos := saved.resume.toUInt64, limit := saved.parentEnd.toUInt64}
    call m h s = some (.more, if m.scan then p else {p with inLoop := k != 0, ordinal := saved.outer}) := by
  obtain ⟨scanning, layout⟩ := m
  cases ordinary
  cases scanning <;> simp [call_eq, runCode, body, eval, action, branch, test, frame, atEnd, live, top,
    loopSlot, slot, isRepeat, visit, after]

local instance : NatCast UInt64 := ⟨UInt64.ofNat⟩

/-- On layout closure the two actual uint64 accumulators implement
Native.Layout.closeRepeat. The saved ordinal is read only for a target inside
this repeat; copies and ordinal originate in distinct uint8 fields. -/
theorem call_repeat_layout (m : Mode) (h : Helpers μ) (s t : State μ) (i : Fin 36) (j k : Fin 4)
    (f saved : FrameEnd.FrameWords) (atEnd : s.pos = s.limit) (live : s.depth ≠ 0)
    (top : wordIndex 36 (s.depth - 1) = some i) (loopSlot : wordIndex 4 (s.loops - 1) = some j)
    (slot : s.slots.frames i = some f) (isRepeat : f.visits ≠ 0) (layout : m.layout = true)
    (visit : h.nextRepeat i j s = some (false, t)) (after : t.slots.frames i = some saved)
    (counter : wordIndex 4 (t.loops - 1) = some k) (base : UInt64) (copies ord : UInt8)
    (baseSlot : t.layout.start k = some base) (countSlot : t.layout.count k = some copies)
    (ordSlot : saved.resume - saved.len.toUInt32 ≤ t.layout.offset ∧ t.layout.offset < saved.resume →
      t.layout.ordinal k = some ord) :
    let lower := (saved.resume - saved.len.toUInt32).toNat
    let counts := Native.Layout.closeRepeat t.layout.offset.toNat lower saved.resume.toNat base
      (copies.toNat + 1) ord.toNat ⟨t.layout.next, t.layout.result⟩
    call m h s = some (.more, {t with
      depth := t.depth - 1
      loops := t.loops - 1
      pos := saved.resume.toUInt64
      limit := saved.parentEnd.toUInt64
      layout := {t.layout with next := counts.next, result := counts.selected}}) := by
  by_cases hit : saved.resume - saved.len.toUInt32 ≤ t.layout.offset ∧ t.layout.offset < saved.resume
  · have ordinal := ordSlot hit
    simp [call_eq, runCode, body, eval, action, branch, test, frame, atEnd, live, top, loopSlot, slot,
      isRepeat, visit, layout, counter, baseSlot, countSlot, after, hit.1, hit.2, ordinal,
      Native.Layout.closeRepeat, ← UInt32.le_iff_toNat_le, ← UInt32.lt_iff_toNat_lt]
  · simp [call_eq, runCode, body, eval, action, branch, test, frame, atEnd, live, top, loopSlot, slot,
      isRepeat, visit, layout, counter, baseSlot, countSlot, after, hit,
      Native.Layout.closeRepeat, ← UInt32.le_iff_toNat_le, ← UInt32.lt_iff_toNat_lt]

/-- Empty active frame stacks terminate both passes, with an unchanged
workspace. The raw-byte scanner and physical executor have the same exits. -/
theorem complete_agrees (ctx : VM.Context) (wire : Bytes) (st : VM.Machine) (ids : List Nat)
    (m : Mode) (h : Helpers μ) (s : State μ) (atEnd : s.pos = s.limit) (empty : s.depth = 0) :
    call m h s = some (.complete, s) ∧
    Native.Scan.step wire ⟨s.pos.toNat, s.limit.toNat, []⟩ = .inl .complete ∧
    executionStep ctx wire (⟨s.pos.toNat, s.limit.toNat, [], ids⟩, st) = some (.inl st) := by
  exact ⟨call_complete m h s atEnd empty, by simp [Native.Scan.step, atEnd],
    atEnd ▸ FrameEnd.executionStep_done ctx wire s.limit.toNat ids st⟩

/-- Scanning a saved IF either exposes the still-unscanned false arm or
pops the frame. The source and native scanner select identical byte ranges. -/
theorem scan_if_agrees (wire : Bytes) (rest : List Native.Scan.Saved)
    (layout : Bool) (h : Helpers μ) (s : State μ) (i : Fin 36) (f : FrameEnd.FrameWords)
    (atEnd : s.pos = s.limit) (live : s.depth ≠ 0) (top : wordIndex 36 (s.depth - 1) = some i)
    (slot : s.slots.frames i = some f) (isIf : f.visits = 0) :
    let saved : Native.Scan.Saved := ⟨false, f.resume.toNat, f.parentEnd.toNat⟩
    let active := if s.pos < f.resume.toUInt64 then saved :: rest else rest
    ∃ t, call ⟨true, layout⟩ h s = some (.more, t) ∧
      Native.Scan.step wire ⟨s.pos.toNat, s.limit.toNat, saved :: rest⟩ =
        .inr ⟨t.pos.toNat, t.limit.toNat, active⟩ := by
  dsimp only
  rw [call_if _ h s i f atEnd live top slot isIf]
  rw [atEnd]
  by_cases inside : s.limit.toNat < f.resume.toNat
  · have smaller : s.limit < f.resume.toUInt64 := by simpa [UInt64.lt_iff_toNat_lt] using inside
    simp [smaller, Native.Scan.step, inside]
  · have outside : ¬ s.limit < f.resume.toUInt64 := by simpa [UInt64.lt_iff_toNat_lt] using inside
    simp [outside, Native.Scan.step, inside]

/-- Executing a saved IF always returns to its parent interval. The source
leaves the logical machine and active ordinals unchanged. -/
theorem execute_if_agrees (ctx : VM.Context) (wire : Bytes) (st : VM.Machine) (ids : Bytes)
    (rest : List Native.Execute.Saved) (h : Helpers μ) (s : State μ) (i : Fin 36) (f : FrameEnd.FrameWords)
    (atEnd : s.pos = s.limit) (live : s.depth ≠ 0) (top : wordIndex 36 (s.depth - 1) = some i)
    (slot : s.slots.frames i = some f) (isIf : f.visits = 0) :
    ∃ t, call ⟨false, false⟩ h s = some (.more, t) ∧
      executionStep ctx wire (⟨s.pos.toNat, s.limit.toNat, f.view :: rest, ids.map UInt8.toNat⟩, st) =
        some (.inr (⟨t.pos.toNat, t.limit.toNat, rest, ids.map UInt8.toNat⟩, st)) := by
  rw [call_if _ h s i f atEnd live top slot isIf]
  refine ⟨_, rfl, ?_⟩
  rw [atEnd, FrameEnd.executionStep_resume ctx wire s.limit.toNat st f rest ids
    (by simp [isIf]) (by simp [isIf])]
  simp [FrameEnd.nextState, FrameEnd.nextPC, FrameEnd.nextLimit, FrameEnd.again, isIf]

end RegScript.CSource.Step
