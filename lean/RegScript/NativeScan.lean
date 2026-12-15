import RegScript.NativeScanGrammar
import RegScript.ScanEquation

namespace RegScript.Native.Scan
open Wire

private def flat : Grammar where
  read := fun _ => frame
  part := scanPart
  empty := scanPart_nil
  parts := fun _ => frame_partitions
  next := scanPart_cons

def result := flat.result

/-- One physical scanner step. A marked return is terminal; otherwise the
next cursor and stack are the fields consumed by the following step. -/
def step (wire : Bytes) (s : State) : Sum PreflightResult State :=
  if s.pc = s.limit then
    match s.frames with
    | [] => .inl .complete
    | f :: fs =>
      if !f.loop && s.pc < f.resume then .inr {s with limit := f.resume}
      else .inr ⟨f.resume, f.parentEnd, fs⟩
  else
    match rangeBytes wire s.pc s.limit with
    | [] => .inl .malformed
    | header :: tail =>
      match CHeader.fromAction header tail with
      | none => .inl .malformed
      | some .success => .inl .marker
      | some (.op args _) => .inr {s with pc := s.pc + 1 + args.length}
      | some (.loop _ body _) =>
        if loops s.frames ≥ 4 then .inl .malformed else
          let start := s.pc + 3
          let stop := start + body.length
          .inr ⟨start, stop, ⟨true, stop, s.limit⟩ :: s.frames⟩
      | some (.branch _ size yes no _) =>
        if ifs s.frames ≥ 32 then .inl .malformed else
          let start := s.pc + size
          let split := start + yes.length
          .inr ⟨start, split, ⟨false, split + no.length, s.limit⟩ :: s.frames⟩

private theorem step_flat (wire : Bytes) (s : State) : step wire s = flat.step wire s := by
  simp only [step, Grammar.step, flat, CHeader.fromAction_eq]
  split <;> rfl

theorem step_result (wire : Bytes) (s : State) (valid : s.pc ≤ s.limit) (bounded : s.limit ≤ wire.length) :
    (step wire s).elim id (result wire) = result wire s := by
  rw [step_flat]
  exact flat.step_result wire s valid bounded

theorem Valid.next {wire : Bytes} {s t : State} (h : Valid wire.length s)
    (move : step wire s = .inr t) : Valid wire.length t :=
  flat.valid_next h (by rwa [← step_flat])

/-- Execute the absolute-cursor scanner with a bound on native transitions. -/
def run (wire : Bytes) : Nat → State → Option PreflightResult
  | 0, _ => none
  | fuel+1, s => match step wire s with
    | .inl outcome => some outcome
    | .inr next => run wire fuel next

private theorem run_flat (wire : Bytes) (fuel : Nat) (s : State) :
    run wire fuel s = flat.run wire fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    simp only [run, Grammar.run, step_flat]
    cases flat.step wire s <;> simp [ih]

def classify (wire : Bytes) := run wire (74 * wire.length + 2) (initial wire)

theorem classify_eq (wire : Bytes) :
    classify wire = some (PreflightResult.ofScan (Wire.scan wire)) := by
  rw [classify, run_flat, ← preflight_eq wire]
  exact flat.classify_part wire

end RegScript.Native.Scan
