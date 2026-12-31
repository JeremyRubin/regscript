import RegScript.CSourceRoutineWalk
import RegScript.ReleaseScanDepth

namespace RegScript.CSource.DepthWalk
open Native Wire ReleaseControl

private theorem depths_eq {s : Scan.State} {c : Step.State μ} (rep : ScanStack.Rep c s) :
    RoutineWalk.depths c = depths s := by
  have count := Scan.count_depth s.frames
  have le : c.loops ≤ c.depth := by rw [UInt32.le_iff_toNat_le, rep.loops, rep.depth]; omega
  have cond : (c.depth-c.loops).toNat = Scan.ifs s.frames := by
    rw [UInt32.toNat_sub_of_le _ _ le, rep.depth, rep.loops]; omega
  simp only [RoutineWalk.depths, depths, rep.loops, cond]

private theorem from_source (source : ReleaseScan.Source) (d : Directory) (start : Nat) (wire : Bytes) (size : wire.length ≤ 4000000)
    {c : Step.State μ} {out}
    (trace : RoutineWalk.Runs (ScanEngine.step (ReleaseScan.decoder d (some start) source) wire) c out) :
    ∀ (s : Scan.State) (visits : List Depth), out = some visits →
      ScanStack.Rep c s → Scan.Valid wire.length s →
      Visits (ReleaseScan.grammar source.decode d (some start)) wire s visits := by
  let g := ReleaseScan.grammar source.decode d (some start)
  induction trace with
  | @done c stopped =>
    intro s visits eq rep safe
    cases eq
    have same := safe.window.1
    have stop : c.depth = 0 ∧ ¬c.pos < c.limit := by simpa [RoutineWalk.pending] using stopped
    have fs : s.frames = [] := List.length_eq_zero_iff.mp (by rw [← rep.depth, stop.1]; rfl)
    have pc : s.pc = s.limit := by
      have h := stop.2
      rw [UInt64.lt_iff_toNat_lt, rep.pos, rep.limit] at h
      omega
    exact .done pc fs
  | fail => intros; contradiction
  | @next c t out previous act trace ih =>
    intro s visits eq rep safe
    cases out with
    | none => cases eq
    | some rest =>
      cases eq
      have same := ScanEngine.step_agrees (ReleaseScan.decoder d (some start) source) rep safe size
      unfold ScanEngine.Agrees at same
      change (match g.step wire s with
        | .inl tag => _
        | .inr n => _) at same
      cases go : g.step wire s with
      | inl tag =>
        rw [go] at same
        obtain ⟨u, call, _⟩ := same
        rw [act] at call
        cases tag <;> cases call
      | inr n =>
        rw [go] at same
        obtain ⟨u, call, nextRep, _⟩ := same
        rw [act] at call
        cases call
        rw [depths_eq nextRep]
        exact .next go (ih n rest rfl nextRep (g.valid_next safe go))

/-- The C definition scanner's actual per-step depth maxima are exactly the
maxima computed from the decoded body, including empty nested ranges. -/
theorem maxima (source : ReleaseScan.Source) (d : Directory) (start : Nat) (wire : Bytes) (scratch : Driver.Scratch) (m : μ)
    (size : wire.length ≤ 4000000) (code : List ReleaseControl.Instr) (parsed : ReleaseControl.scan d (some start) wire source.decode = .code code) :
    ∃ visits, RoutineWalk.Runs (ScanEngine.step (ReleaseScan.decoder d (some start) source) wire)
      (Walk.start wire scratch m) (some visits) ∧
      RoutineDepth.bounds visits = RoutineDepth.bounds (traceList ⟨0,0⟩ code) := by
  obtain ⟨out, ran, admitted⟩ := RoutineWalk.scan d start wire scratch m size source
  rw [parsed] at admitted
  cases out with
  | none => cases admitted
  | some visits =>
    refine ⟨visits, ran, ?_⟩
    have initial : ScanStack.Rep (Walk.start wire scratch m) (Scan.initial wire) :=
      ScanStack.Rep.start _ _ rfl (UInt64.toNat_ofNat_of_lt' (by change wire.length < 2^64; omega)) rfl rfl
    exact (from_source source d start wire size ran _ _ rfl initial (Scan.valid_initial wire)).maxima parsed

end RegScript.CSource.DepthWalk
