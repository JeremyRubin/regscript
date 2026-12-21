import RegScript.CSource.Clang.Declarations
import RegScript.WalkControl
import RegScript.CSourceFrontend
import RegScript.CWalkResume
import RegScript.NativeScan

namespace RegScript.CSource.Driver
open Native.Execute

/-- The C comparison uses four distinct implicit enumerators. -/
theorem outcome_definition : cImplicitEnum! "verify.c" "Outcome" =
    ["INVALID", "COMPLETE", "SUCCESS_MARKER", "WALK_MORE"] := rfl

/-- The reader compound literal uses C field order. Both array capacities in
the live-prefix view below are taken from the production WalkState. -/
theorem walkState_definition : cStruct! "verify.c" "WalkState" =
    [("reader", "Reader"), ("frames", "Frame[36]"), ("ordinals", "uint8_t[4]"),
     ("depth", "unsigned int"), ("loops", "unsigned int"), ("definition", "_Bool")] := rfl

theorem frame_definition : cStruct! "verify.c" "Frame" =
    [("parent_end", "uint32_t"), ("resume", "uint32_t"), ("outer_ordinal", "uint8_t"),
     ("repeat_len", "uint8_t"), ("visits_left", "uint16_t")] := rfl

theorem reader_definition : cStruct! "verify.c" "Reader" =
    [("bytes", "RsSpan"), ("pos", "size_t")] := rfl

/-- Arrays may contain stale or uninitialized entries at function entry. -/
structure Scratch where
  frames : Fin 36 → Option FrameEnd.FrameWords
  ordinals : Fin 4 → Option UInt8

structure Local where
  program : Bytes
  position : UInt64
  depth : UInt32
  loops : UInt32
  slots : Scratch
  definition : Bool

/-- The span is supplied by value. Source initialization clears the two live
counts and the definition flag. Inactive slots retain their prior data. -/
def startWalk (wire : Bytes) (slots : Scratch) : Local :=
  ⟨wire, startBody.position, startBody.depthAndLoops, startBody.depthAndLoops, slots,
    startBody.definition⟩

private def active {n : Nat} (count : UInt32) (slot : Fin n → Option α) : Option (List α) := do
  guard (count.toNat ≤ n)
  ((List.finRange n).take count.toNat).reverse.mapM slot

def Local.scanView (s : Local) : Option Native.Scan.State := do
  let frames ← active s.depth s.slots.frames
  return ⟨s.position.toNat, s.program.length, frames.map fun f =>
    ⟨f.visits != 0, f.resume.toNat, f.parentEnd.toNat⟩⟩

def Local.executeView (s : Local) : Option State := do
  let frames ← active s.depth s.slots.frames
  let ordinals ← active s.loops s.slots.ordinals
  return ⟨s.position.toNat, s.program.length, frames.map FrameEnd.FrameWords.view, ordinals.map UInt8.toNat⟩

theorem startWalk_main (wire : Bytes) (slots : Scratch) :
    (startWalk wire slots).definition = false := rfl

/-- For arbitrary inactive array contents, the actual initializer prepares
both passes at byte zero over the full original span with no live frames. -/
theorem startWalk_initial (wire : Bytes) (slots : Scratch) :
    (startWalk wire slots).scanView = some (Native.Scan.initial wire) ∧
    (startWalk wire slots).executeView = some ⟨0, wire.length, [], []⟩ ∧
    (startWalk wire slots).program = wire ∧ (startWalk wire slots).slots = slots :=
  ⟨rfl, rfl, rfl, rfl⟩

private def Loop.continues (l : Loop) (out : Status) : Bool :=
  decide (out = l.compareWith) == l.repeatOnEqual

/-- Big-step semantics of this do/while subset. The step call uses the
captured arguments and local state. Its result includes effects across calls. -/
inductive Runs (loop : Loop) (step : σ → Status × σ) : σ → Status × σ → Prop where
  | stop {s tag t} : step s = (tag, t) → loop.continues tag = false →
      Runs loop step s (loop.result.eval tag, t)
  | again {s tag t out} : step s = (tag, t) → loop.continues tag = true →
      Runs loop step t out → Runs loop step s out

/-- start_walk is called once before the do/while reads the first outcome. -/
def CallsWalk (start : ι → σ) (step : σ → Status × σ) (input : ι) (out : Status × σ) : Prop :=
  Runs driver step (start input) out

def observe (v : Status × σ) : Option (Status × σ) :=
  if v.1 = .invalid then none else some v

/-- A marker may complete a scan. The execution-pass proof must exclude it. -/
def asWalkStep (step : σ → Status × σ) : WalkStep σ (Status × σ) := fun s =>
  match step s with
  | (.more, t) => some (.inr t)
  | (.invalid, _) => none
  | final => some (.inl final)

private theorem observe_run {step : σ → Status × σ} {s final}
    (h : Runs driver step s final) : WalksTo (asWalkStep step) s (observe final) := by
  induction h with
  | @stop s tag t eq exit =>
    cases tag <;> simp [Loop.continues, driver] at exit
    · exact .invalid (by simp [asWalkStep, eq])
    · exact .complete (step := asWalkStep step) (v := (Status.complete, t)) (by simp [asWalkStep, eq])
    · exact .complete (step := asWalkStep step) (v := (Status.marker, t)) (by simp [asWalkStep, eq])
  | @again s tag t out eq cont _ ih =>
    cases tag <;> simp [Loop.continues, driver] at cont
    exact .more (by simp [asWalkStep, eq]) ih

private theorem realize_run {step : σ → Status × σ} {s r}
    (h : WalksTo (asWalkStep step) s r) : ∃ final, Runs driver step s final ∧ observe final = r := by
  induction h with
  | invalid h =>
    rename_i s
    obtain ⟨tag, t, eq⟩ : ∃ tag t, step s = (tag,t) := ⟨(step s).1, (step s).2, rfl⟩
    cases tag <;> simp [asWalkStep, eq] at h
    exact ⟨_, .stop eq rfl, rfl⟩
  | complete h =>
    rename_i s v
    obtain ⟨tag, t, eq⟩ : ∃ tag t, step s = (tag,t) := ⟨(step s).1, (step s).2, rfl⟩
    cases tag <;> simp [asWalkStep, eq] at h
    all_goals subst v; exact ⟨_, .stop eq rfl, rfl⟩
  | @more s t r h _ ih =>
    obtain ⟨tag, next, eq⟩ : ∃ tag next, step s = (tag,next) := ⟨(step s).1, (step s).2, rfl⟩
    cases tag <;> simp [asWalkStep, eq] at h
    subst t
    obtain ⟨out, rest, result⟩ := ih
    exact ⟨out, .again eq rfl rest, result⟩

/-- The generated driver has exactly the finite walks induced by its primitive
calls. Both sides preserve the final call's effects on success and project
INVALID to rejection. -/
theorem walk_iff (start : ι → σ) (step : σ → Status × σ) (input : ι) (result : Option (Status × σ)) :
    (∃ final, CallsWalk start step input final ∧ observe final = result) ↔
      WalksTo (asWalkStep step) (start input) result := by
  constructor
  · rintro ⟨final, trace, rfl⟩
    exact observe_run trace
  · intro h
    obtain ⟨final, run, obs⟩ := realize_run h
    exact ⟨final, run, obs⟩

end RegScript.CSource.Driver
