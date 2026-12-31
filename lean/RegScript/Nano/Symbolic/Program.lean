import RegScript.Nano.Symbolic.Calls
import RegScript.ReleaseInterpreter.Run

namespace RegScript.NanoBase.Symbolic.Program
open Std.Tactic.BVDecide ReleaseControl ShaMessage
open ReleaseMachine (Host State)

structure Backend (σ : Type) where
  compiler : Host → Directory → Control.Compiler σ
  start : Directory → Nat → Nat → σ
  exhausted : σ → Predicate

/-- The circuit inputs are fixed by the stream length. A success marker
settles the scan before the final stream-exhaustion check. -/
def predicate (reader : FrameReader) (b : Backend σ) (host : Host) (program : Bytes) (length budget : Nat) :
    Predicate :=
  match ReleaseDirectory.parse program with
  | none => .const false
  | some (d,cost) =>
    if cost ≤ budget then
      match definitionsUsing reader d with
      | none => .const false
      | some .success => .const true
      | some (.ready defs) =>
        match scan d none d.main reader with
        | .invalid => .const false
        | .success => .const true
        | .code main =>
          Control.program (b.compiler {host with program} d) defs main
            (b.start d length (budget-cost)) b.exhausted
    else .const false

def initial (d : Directory) (stream : Bytes) (ticks : Nat) : State :=
  {banks := ReleaseInterpreter.initialBanks d.banks
   ages := List.replicate d.cursorBanks.length 0
   stream
   remaining := ticks}

structure Correct (b : Backend σ) (services : Host → Effects State)
    (host : Host) (w : Vector UInt8 n) (R : σ → State → Prop) : Prop where
  compiler : ∀ d, Control.Correct (assignment w) R (b.compiler host d) ((services host).located d)
  start : ∀ d ticks, R (b.start d n ticks) (initial d w.toList ticks)
  exhausted : ∀ s t, R s t → (b.exhausted s).eval (assignment w) = t.stream.isEmpty

variable {b : Backend σ} {services : Host → Effects State} {R : σ → State → Prop}

theorem predicate_eq (reader : FrameReader) (host : Host) (program : Bytes) (budget : Nat) (w : Vector UInt8 n)
    (ok : Correct b services {host with program} w R) :
    (predicate reader b host program n budget).eval (assignment w) =
      (ReleaseInterpreter.runWithEffects services reader host program w.toList budget).isSome := by
  unfold predicate ReleaseInterpreter.runWithEffects
  cases ReleaseDirectory.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    simp only [bind,Option.bind_some,guard]
    split
    · simp only [pure,Option.bind_some]
      cases definitionsUsing reader d with
      | none => rfl
      | some defs =>
        cases defs with
        | success => rfl
        | ready routines =>
          simp only [Option.bind_some]
          cases scan d none d.main reader with
          | invalid | success => rfl
          | code main =>
            dsimp only
            rw [Control.program_eq (ok.compiler d) routines main _ _
              (ok.start d (budget-cost)) _ _ ok.exhausted]
            unfold initial
            cases execList ((services {host with program}).located d)
                (invoke ((services {host with program}).located d) routines) [] 0
                {banks := ReleaseInterpreter.initialBanks d.banks
                 ages := List.replicate d.cursorBanks.length 0
                 stream := w.toList
                 remaining := budget-cost} main with
            | none => rfl
            | some t =>
              simp only [Option.map_some,Option.getD_some,Option.bind_some]
              cases t.stream.isEmpty <;> rfl
    · rfl

theorem rows_eq (reader : FrameReader) (host : Host) (program : Bytes) (budget : Nat) (w : Vector UInt8 n)
    (ok : Correct b services {host with program} w R)
    (i : Nat) (rows : Array WordSchedule.Row)
    (compiled : WordSchedule.compile (predicate reader b host program n budget) = .ok (i,rows)) :
    (WordSchedule.reconstruct i rows).map (BVLogicalExpr.eval (assignment w)) =
      some (ReleaseInterpreter.runWithEffects services reader host program w.toList budget).isSome := by
  rw [WordSchedule.compile_correct _ _ _ compiled,predicate_eq reader host program budget w ok]

end RegScript.NanoBase.Symbolic.Program
