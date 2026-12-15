import RegScript.CSourceFrontend
import RegScript.CWalkResume
import RegScript.NativeScan

namespace RegScript.CSource.Driver
open Native.Execute

inductive Status where
  | invalid | complete | marker | more
  deriving DecidableEq, Repr

/-- The C comparison uses four distinct implicit enumerators. -/
theorem outcome_definition : cFunction! "Outcome" =
    "enum {\n    INVALID,\n    COMPLETE,\n    SUCCESS_MARKER,\n    WALK_MORE\n}" := rfl

/-- The reader compound literal uses C field order. Both array capacities in
the live-prefix view below are taken from the production WalkState. -/
theorem walkState_definition : cFunction! "WalkState" =
    "struct {\n    Reader reader;\n    Frame frames[36];\n    uint8_t ordinals[4];\n    unsigned int depth;\n    unsigned int loops;\n    _Bool definition;\n}" := rfl

theorem reader_definition : cFunction! "Reader" =
    "struct {\n    RsSpan bytes;\n    size_t pos;\n}" := rfl

private structure StartBody where
  position : UInt64
  depthAndLoops : UInt32
  definition : Bool

private def StartBody.render (b : StartBody) : String :=
  "static inline void start_walk(WalkState *s, RsSpan program) {\n" ++
    "    s->reader = (Reader){program, " ++ toString b.position.toNat ++ "};\n" ++
    "    s->depth = s->loops = " ++ toString b.depthAndLoops.toNat ++ ";\n" ++
    "    s->definition = " ++ (if b.definition then "1" else "0") ++ ";\n}"

private def startBody : { b : StartBody // cFunction! "start_walk" = b.render } :=
  ⟨⟨0, 0, false⟩, by decide +kernel⟩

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
  ⟨wire, startBody.val.position, startBody.val.depthAndLoops, startBody.val.depthAndLoops, slots,
    startBody.val.definition⟩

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

private def decodeStatus : String → Option Status
  | "INVALID" => some .invalid
  | "COMPLETE" => some .complete
  | "SUCCESS_MARKER" => some .marker
  | "WALK_MORE" => some .more
  | _ => none

inductive ReturnExpr where
  | outcome
  | constant (s : Status)
  deriving DecidableEq

def ReturnExpr.eval : ReturnExpr → Status → Status
  | .outcome, r => r
  | .constant c, _ => c

/-- The supported C subset allocates the two locals, initializes with
start_walk, assigns the result of walk_step in a do/while, and returns an
outcome. The decoder checks each call argument and both local identities. -/
structure Loop where
  repeatOnEqual : Bool
  compareWith : Status
  result : ReturnExpr
  deriving DecidableEq

private def splitAt (c : Char) (text : String) : List String :=
  (List.splitOn c text.toList).map String.ofList

private def decode (printed : String) : Option Loop := do
  let [signature, state, start, localResult, enter, body, test, ret, "}"] := splitAt '\n' printed | none
  guard (signature == "static Outcome walk(Machine *m, RsSpan program, _Bool scan, Layout *layout) {")
  guard (state == "    WalkState s;" && start == "    start_walk(&s, program);")
  guard (localResult == "    Outcome outcome;" && enter == "    do {")
  guard (body == "        outcome = walk_step(m, program, scan, layout, &s);")
  let ["}", "while", "(outcome", op, closing] := (splitAt ' ' test).filter (!·.isEmpty) | none
  let [label, ";"] := splitAt ')' closing | none
  let eq ← match op with | "==" => some true | "!=" => some false | _ => none
  let ["return", e] := (splitAt ' ' ret).filter (!·.isEmpty) | none
  let [result, ""] := splitAt ';' e | none
  let expr ← if result == "outcome" then some ReturnExpr.outcome
    else (decodeStatus result).map ReturnExpr.constant
  return ⟨eq, ← decodeStatus label, expr⟩

/-- Decoded from the complete C definition during elaboration. -/
def production := decode (cFunction! "walk")

theorem production_eq : production = some ⟨true, .more, .outcome⟩ := by decide +kernel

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
  ∃ loop, production = some loop ∧ Runs loop step (start input) out

def observe (v : Status × σ) : Option (Status × σ) :=
  if v.1 = .invalid then none else some v

/-- A marker may complete a scan. The execution-pass proof must exclude it. -/
def asWalkStep (step : σ → Status × σ) : WalkStep σ (Status × σ) := fun s =>
  match step s with
  | (.more, t) => some (.inr t)
  | (.invalid, _) => none
  | final => some (.inl final)

private abbrev driver : Loop := ⟨true, .more, .outcome⟩

private theorem observe_run {step : σ → Status × σ} {s final}
    (h : Runs driver step s final) : WalksTo (asWalkStep step) s (observe final) := by
  induction h with
  | @stop s tag t eq exit =>
    cases tag <;> simp [Loop.continues] at exit
    · exact .invalid (by simp [asWalkStep, eq])
    · exact .complete (step := asWalkStep step) (v := (Status.complete, t)) (by simp [asWalkStep, eq])
    · exact .complete (step := asWalkStep step) (v := (Status.marker, t)) (by simp [asWalkStep, eq])
  | @again s tag t out eq cont _ ih =>
    cases tag <;> simp [Loop.continues] at cont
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

/-- The imported driver has exactly the finite walks induced by its primitive
calls. Both sides preserve the final call's effects on success and project
INVALID to rejection. -/
theorem walk_iff (start : ι → σ) (step : σ → Status × σ) (input : ι) (result : Option (Status × σ)) :
    (∃ final, CallsWalk start step input final ∧ observe final = result) ↔
      WalksTo (asWalkStep step) (start input) result := by
  constructor
  · rintro ⟨final, ⟨l, hl, trace⟩, rfl⟩
    rw [production_eq] at hl
    cases hl
    exact observe_run trace
  · intro h
    obtain ⟨final, run, obs⟩ := realize_run h
    exact ⟨final, ⟨driver, production_eq, run⟩, obs⟩

end RegScript.CSource.Driver
