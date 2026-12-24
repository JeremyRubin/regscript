import RegScript.CSourceReleaseScan

namespace RegScript.CSource.RoutineWalk
open Native Wire Driver

private theorem complete_iff (g : Scan.Grammar) (wire : Bytes) (s : Scan.State) :
    g.step wire s = .inl .complete ↔ s.pc = s.limit ∧ s.frames.isEmpty := by
  by_cases e : s.pc = s.limit
  · cases fs : s.frames with
    | nil => simp [Scan.Grammar.step, e, fs]
    | cons f rest =>
      simp only [Scan.Grammar.step, e, if_true, fs, List.isEmpty_cons, Bool.false_eq_true,
        and_false, iff_false]
      split <;> simp
  · simp only [Scan.Grammar.step, e, if_false, false_and, iff_false]
    cases bs : rangeBytes wire s.pc s.limit with
    | nil => simp
    | cons h tail =>
      dsimp only
      cases raw : g.read (Scan.loops s.frames) h tail with
      | none => simp
      | some f =>
        cases f <;> dsimp only <;> (try split) <;> simp

/-- Actual loop guard and maxima recorded after every continuing walk_step. -/
def pending (c : Step.State μ) : Bool := c.depth != 0 || c.pos < c.limit

def depths (c : Step.State μ) : RoutineDepth.Frames := ⟨c.loops.toNat, (c.depth-c.loops).toNat⟩

private theorem ready {c : Step.State μ} {s : Scan.State} (rep : ScanStack.Rep c s)
    {wire : Bytes} (safe : Scan.Valid wire.length s) :
    pending c = false ↔ s.pc = s.limit ∧ s.frames.isEmpty := by
  have le := safe.window.1
  simp only [pending, Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not,
    UInt64.lt_iff_toNat_lt, rep.pos, rep.limit, List.isEmpty_iff]
  constructor
  · rintro ⟨zero, stopped⟩
    have hl := rep.depth.symm
    rw [zero] at hl
    exact ⟨by omega, List.length_eq_zero_iff.mp hl⟩
  · rintro ⟨e, nil⟩
    exact ⟨UInt32.toNat_inj.mp (by rw [rep.depth, nil]; rfl), by omega⟩

/-- A terminating execution of the definition's actual while loop.
A successful result carries the depths observed after its continuing calls.
Malformed bytecode and success markers both stop this summary pass. -/
inductive Runs (step : Step.State μ → Option (Status × Step.State μ)) :
    Step.State μ → Option (List RoutineDepth.Frames) → Prop where
  | done {c} : pending c = false → Runs step c (some [])
  | fail {c t tag} : pending c = true → step c = some (tag,t) → tag ≠ .more → Runs step c none
  | next {c t out} : pending c = true → step c = some (.more,t) → Runs step t out →
      Runs step c (out.map (depths t :: ·))

private def success : PreflightResult → Bool
  | .complete => true
  | _ => false

private theorem runs_of_native (decoder : ScanEngine.Decoder) (wire : Bytes)
    (size : wire.length ≤ 4000000) (fuel : Nat) {c : Step.State μ} {s : Scan.State} {tag}
    (rep : ScanStack.Rep c s) (safe : Scan.Valid wire.length s)
    (finished : decoder.grammar.run wire fuel s = some tag) :
    ∃ out, Runs (ScanEngine.step decoder wire) c out ∧ out.isSome = success tag := by
  induction fuel generalizing c s with
  | zero => cases finished
  | succ fuel ih =>
    have boundary := (ready rep safe).trans (complete_iff decoder.grammar wire s).symm
    have same := ScanEngine.step_agrees decoder rep safe size
    unfold ScanEngine.Agrees at same
    rw [Scan.Grammar.run] at finished
    cases act : decoder.grammar.step wire s with
    | inl value =>
      rw [act] at same finished
      cases finished
      cases tag with
      | complete => exact ⟨some [], .done (boundary.mpr act), rfl⟩
      | malformed | marker =>
        all_goals
          have live : pending c = true := by
            cases e : pending c with
            | false => have stop := boundary.mp e; rw [act] at stop; cases stop
            | true => rfl
          obtain ⟨t, call, _⟩ := same
          exact ⟨none, .fail live call (by decide), rfl⟩
    | inr n =>
      rw [act] at same finished
      obtain ⟨t, call, rel, _⟩ := same
      have live : pending c = true := by
        cases e : pending c with
        | false => have stop := boundary.mp e; rw [act] at stop; cases stop
        | true => rfl
      obtain ⟨out, trace, ok⟩ := ih rel (decoder.grammar.valid_next safe act) finished
      exact ⟨out.map (depths t :: ·), .next live call trace, by cases out <;> exact ok⟩

/-- Definition preflight stops before another walk_step when its reader and
frames are exhausted. The permitted status is achieved on exactly those
inputs accepted by the recursive definition parser. -/
theorem scan (d : ReleaseControl.Directory) (start : Nat) (wire : Bytes) (scratch : Scratch) (m : μ)
    (size : wire.length ≤ 4000000) :
    ∃ out, Runs (ScanEngine.step (ReleaseScan.decoder d (some start)) wire) (Walk.start wire scratch m) out ∧
      out.isSome = decide ((ReleaseControl.scan d (some start) wire).status = .complete) := by
  let decoder := ReleaseScan.decoder d (some start)
  obtain ⟨out, trace, ok⟩ := runs_of_native decoder wire size _ (ScanStack.Rep.start
    (Walk.start wire scratch m) _ rfl (UInt64.toNat_ofNat_of_lt' (by change wire.length < 2^64; omega))
    rfl rfl) (Scan.valid_initial wire) (decoder.grammar.classify_part wire)
  refine ⟨out, trace, ok.trans ?_⟩
  have eq := ReleaseScan.root_part d (some start) wire
  change (decoder.grammar.part 0 0 wire) = _ at eq
  cases h : decoder.grammar.part 0 0 wire <;> rw [h] at eq <;>
    cases k : (ReleaseControl.scan d (some start) wire).status <;> rw [k] at eq <;> first | rfl | contradiction

end RegScript.CSource.RoutineWalk
