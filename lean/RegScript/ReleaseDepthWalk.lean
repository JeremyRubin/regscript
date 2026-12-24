import RegScript.CSourceRoutineWalk
import RegScript.ReleaseRoutineDepth

namespace RegScript.CSource.DepthWalk
open Native Wire ReleaseControl

/-- The parent's outermost end survives every push, pop and IF transition. -/
def edge (limit : Nat) : List Scan.Saved → Nat
  | [] => limit
  | f::fs => edge f.parentEnd fs

def add (s : Scan.State) (pad : List Scan.Saved) : Scan.State := {s with frames := s.frames ++ pad}

def inside (s : Scan.State) (pad : List Scan.Saved) : Prop :=
  Scan.loops (s.frames++pad) ≤ 4 ∧ Scan.ifs (s.frames++pad) ≤ 32

private theorem reads (d : Directory) (start : Nat) (fs extra : List Scan.Saved) (h : UInt8) (tail : Bytes) :
    (ReleaseScan.grammar d (some start)).read (Scan.loops (fs++extra)) h tail =
      (ReleaseScan.grammar d (some start)).read (Scan.loops fs) h tail := by
  change ReleaseRange.physical d (some start) _ h tail = ReleaseRange.physical d (some start) _ h tail
  unfold ReleaseRange.physical
  rw [frame_definition_depth d start _ (Scan.loops fs)]

set_option linter.unusedSimpArgs false in
/-- Starting with extra inert outer frames simulates an inherited floor until
one of the two physical frame limits is exceeded. All frame ends and byte
offsets within the routine stay identical during this comparison. -/
theorem step_added (d : Directory) (start : Nat) (wire : Bytes) (s n : Scan.State) (pad : List Scan.Saved)
    (live : inside s pad) (go : (ReleaseScan.grammar d (some start)).step wire s = .inr n) :
    edge n.limit n.frames = edge s.limit s.frames ∧
    (inside n pad → (ReleaseScan.grammar d (some start)).step wire (add s pad) = .inr (add n pad)) ∧
    (¬inside n pad → (ReleaseScan.grammar d (some start)).step wire (add s pad) = .inl .malformed) := by
  obtain ⟨pc,lim,fs⟩ := s
  dsimp only at go live ⊢
  by_cases end_ : pc = lim
  · subst pc
    cases fs with
    | nil => simp [Scan.Grammar.step] at go
    | cons f fs =>
      have upper : inside ⟨lim,f.resume,f::fs⟩ pad := live
      have lower : inside ⟨f.resume,f.parentEnd,fs⟩ pad := by
        unfold inside at live ⊢
        cases t : f.loop <;> simp [Scan.loops, Scan.ifs, t] at live ⊢ <;> omega
      cases fl : f.loop <;> by_cases cmp : lim < f.resume <;>
        simp [Scan.Grammar.step, fl, cmp] at go <;> subst n <;>
        simp [Scan.Grammar.step, add, edge, fl, cmp, upper, lower]
  · simp only [Scan.Grammar.step, end_, if_false] at go
    simp only [add, Scan.Grammar.step, end_, if_false]
    cases bytes : rangeBytes wire pc lim with
    | nil => rw [bytes] at go; cases go
    | cons h tail =>
      rw [bytes] at go
      dsimp only at go ⊢
      rw [reads]
      cases rd : (ReleaseScan.grammar d (some start)).read (Scan.loops fs) h tail with
      | none => rw [rd] at go; cases go
      | some f =>
        rw [rd] at go
        cases f with
        | success => cases go
        | op args rest =>
          cases go
          simp only [inside] at live ⊢
          simp [live]
        | loop last body rest =>
          dsimp only at go ⊢
          split at go
          · cases go
          · cases go
            simp [edge, inside, Scan.loops, Scan.ifs] at *
            omega
        | branch sel width yes no rest =>
          dsimp only at go ⊢
          split at go
          · cases go
          · cases go
            simp [edge, inside, Scan.loops, Scan.ifs] at *
            omega

private def padding (edge : Nat) (base : Depth) : List Scan.Saved :=
  List.replicate base.loops ⟨true,edge,edge⟩ ++ List.replicate base.branches ⟨false,edge,edge⟩

private theorem loop_pad (edge : Nat) (base : Depth) : Scan.loops (padding edge base) = base.loops := by
  simp [Scan.loops, padding, List.countP_replicate]

private theorem if_pad (edge : Nat) (base : Depth) : Scan.ifs (padding edge base) = base.branches := by
  simp [Scan.ifs, padding, List.countP_replicate]

private theorem padding_ends (edge : Nat) (base : Depth) (f : Scan.Saved) (mem : f ∈ padding edge base) :
    f.resume = edge ∧ f.parentEnd = edge := by
  simp [padding, List.mem_replicate] at mem
  rcases mem with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact ⟨rfl,rfl⟩

private theorem empty_floors (g : Scan.Grammar) (wire : Bytes) (e : Nat) (bound : e ≤ wire.length)
    (fs : List Scan.Saved) (ends : ∀ f ∈ fs, f.resume = e ∧ f.parentEnd = e) :
    g.result wire ⟨e,e,fs⟩ = .complete := by
  induction fs with
  | nil => simpa [Scan.Grammar.step] using (g.step_result wire ⟨e,e,[]⟩ (Nat.le_refl _) bound).symm
  | cons f fs ih =>
    obtain ⟨lo,hi⟩ := ends f (by simp)
    have step : g.step wire ⟨e,e,f::fs⟩ = .inr ⟨e,e,fs⟩ := by
      simp [Scan.Grammar.step, lo, hi]
    have res := g.step_result wire ⟨e,e,f::fs⟩ (Nat.le_refl _) bound
    rw [step] at res
    exact res.symm.trans (ih (fun k mem => ends k (by simp [mem])))

private theorem initial_result (g : Scan.Grammar) (wire : Bytes) (base : Depth) :
    g.result wire (add (Scan.initial wire) (padding wire.length base)) =
      g.part base.branches base.loops wire := by
  have end_ := empty_floors g wire wire.length (Nat.le_refl _) _ (padding_ends wire.length base)
  unfold Scan.Grammar.result at end_ ⊢
  simp only [rangeBytes, Nat.sub_self, List.take_zero, g.empty, PreflightResult.continueWith] at end_
  simp only [add, Scan.initial, List.nil_append, rangeBytes, List.drop_zero, Nat.sub_zero, List.take_length,
    loop_pad, if_pad, end_]
  cases g.part base.branches base.loops wire <;> rfl

def depths (s : Scan.State) : Depth := ⟨Scan.loops s.frames, Scan.ifs s.frames⟩

/-- Successful routine preflight records the depth after each continuing
step. The final empty reader and empty stack require no additional call. -/
inductive Visits (g : Scan.Grammar) (wire : Bytes) : Scan.State → List Depth → Prop where
  | done {s} : s.pc = s.limit → s.frames = [] → Visits g wire s []
  | next {s n rest} : g.step wire s = .inr n → Visits g wire n rest →
      Visits g wire s (depths n :: rest)

private theorem represented (s : Scan.State) (base : Depth) (limit : Nat) :
    inside s (padding limit base) ↔ room base (depths s) := by
  have loops : Scan.loops (s.frames++padding limit base) = Scan.loops s.frames + base.loops := by
    rw [← loop_pad limit base]; simp only [Scan.loops, List.countP_append]
  have ifs : Scan.ifs (s.frames++padding limit base) = Scan.ifs s.frames + base.branches := by
    rw [← if_pad limit base]; simp only [Scan.ifs, List.countP_append]
  simp only [inside, room, depths, loops, ifs]
  change _ ↔ base.loops+Scan.loops s.frames ≤ 4 ∧ base.branches+Scan.ifs s.frames ≤ 32
  omega

private theorem compare_trace (d : Directory) (start : Nat) (wire : Bytes) (base : Depth)
    {s : Scan.State} {visits : List Depth}
    (trace : Visits (ReleaseScan.grammar d (some start)) wire s visits)
    (safe : Scan.Valid wire.length s) (edgeEq : edge s.limit s.frames = wire.length)
    (live : inside s (padding wire.length base)) :
      ((ReleaseScan.grammar d (some start)).result wire (add s (padding wire.length base)) = .complete ↔
        ∀ v ∈ visits, room base v) := by
  let g := ReleaseScan.grammar d (some start)
  let pad := padding wire.length base
  induction trace with
  | @done s pc fs =>
    rw [fs] at edgeEq
    change s.limit = wire.length at edgeEq
    have terminal := empty_floors g wire wire.length (Nat.le_refl _) pad (padding_ends _ _)
    simpa [add, fs, pc, edgeEq, g, pad] using terminal
  | @next s n rest go trace ih =>
    have advance := step_added d start wire s n pad live go
    have kept := g.step_result wire (add s pad) safe.window.1 safe.window.2
    have window := represented n base wire.length
    by_cases enough : inside n pad
    · rw [advance.2.1 enough] at kept
      have tail := ih (g.valid_next safe go) (advance.1.trans edgeEq) enough
      rw [← kept]
      simpa [pad, window.mp enough] using tail
    · rw [advance.2.2 enough] at kept
      have missed : ¬room base (depths n) := fun h => enough (window.mpr h)
      rw [← kept]
      simp [missed]

private theorem initial_room (base : Depth) (wire : Bytes) (hl : base.loops ≤ 4) (hb : base.branches ≤ 32) :
    inside (Scan.initial wire) (padding wire.length base) := by
  simpa [inside, Scan.initial, loop_pad, if_pad] using And.intro hl hb

private theorem part_complete (d : Directory) (start : Nat) (base : Depth) (wire : Bytes) :
    (ReleaseScan.grammar d (some start)).part base.branches base.loops wire = .complete ↔
      scanBytes d (some start) wire.length base wire = .complete := by
  have eq := ReleaseRange.scanFuel_eq d (some start) wire.length base.branches base.loops wire
  change ((ReleaseScan.grammar d (some start)).part base.branches base.loops wire) =
    ReleaseRange.status (scanBytes d (some start) wire.length base wire) at eq
  cases a : (ReleaseScan.grammar d (some start)).part base.branches base.loops wire <;> rw [a] at eq <;>
    cases b : scanBytes d (some start) wire.length base wire <;> rw [b] at eq <;> simp_all [ReleaseRange.status]

/-- The peak depths are independent of how the scanner stores its stack. -/
theorem Visits.maxima {d : Directory} {start : Nat} {wire : Bytes} {visits : List Depth}
    (ran : Visits (ReleaseScan.grammar d (some start)) wire (Scan.initial wire) visits)
    {code : List ReleaseControl.Instr} (parsed : ReleaseControl.scan d (some start) wire = .code code) :
    RoutineDepth.bounds visits = RoutineDepth.bounds (traceList ⟨0,0⟩ code) := by
  let p := RoutineDepth.bounds visits
  let q := RoutineDepth.bounds (traceList ⟨0,0⟩ code)
  have fitsBoth (base : Depth) (hl : base.loops ≤ 4) (hb : base.branches ≤ 32) :
      (p.loops+base.loops ≤ 4 ∧ p.branches+base.branches ≤ 32) ↔
      (q.loops+base.loops ≤ 4 ∧ q.branches+base.branches ≤ 32) := by
    have traced := compare_trace d start wire base ran
      (Scan.valid_initial wire) rfl (initial_room _ _ hl hb)
    rw [initial_result, part_complete] at traced
    exact (RoutineDepth.guard_iff base visits hl hb).trans
      (traced.symm.trans (inherited_scan d start wire code parsed base hl hb).symm)
  have zero : p.loops ≤ 4 ∧ p.branches ≤ 32 := by
    have accepted := scanBytes_eq d (some start) wire.length ⟨0,0⟩ 0 wire []
    change _ = (ReleaseControl.scan d (some start) wire).status at accepted
    rw [parsed] at accepted
    have pre := (inherited_scan d start wire code parsed ⟨0,0⟩ (by decide) (by decide)).mpr accepted
    exact (fitsBoth ⟨0,0⟩ (by decide) (by decide)).mpr pre
  have zq := (fitsBoth ⟨0,0⟩ (by decide) (by decide)).mp zero
  change q.loops ≤ 4 ∧ q.branches ≤ 32 at zq
  have toQ := (fitsBoth ⟨4-p.loops,32-p.branches⟩ (by dsimp; omega) (by dsimp; omega)).mp
    (by dsimp only; omega)
  have toP := (fitsBoth ⟨4-q.loops,32-q.branches⟩ (by dsimp; omega) (by dsimp; omega)).mpr
    (by dsimp only; omega)
  change p = q
  dsimp only at toQ toP
  obtain ⟨pl,pb⟩ := p
  obtain ⟨ql,qb⟩ := q
  dsimp only at zero zq toQ toP
  congr <;> omega

private theorem depths_eq {s : Scan.State} {c : Step.State μ} (rep : ScanStack.Rep c s) :
    RoutineWalk.depths c = depths s := by
  have count := Scan.count_depth s.frames
  have le : c.loops ≤ c.depth := by rw [UInt32.le_iff_toNat_le, rep.loops, rep.depth]; omega
  have cond : (c.depth-c.loops).toNat = Scan.ifs s.frames := by
    rw [UInt32.toNat_sub_of_le _ _ le, rep.depth, rep.loops]; omega
  simp only [RoutineWalk.depths, depths, rep.loops, cond]

private theorem from_source (d : Directory) (start : Nat) (wire : Bytes) (size : wire.length ≤ 4000000)
    {c : Step.State μ} {out}
    (trace : RoutineWalk.Runs (ScanEngine.step (ReleaseScan.decoder d (some start)) wire) c out) :
    ∀ (s : Scan.State) (visits : List Depth), out = some visits →
      ScanStack.Rep c s → Scan.Valid wire.length s →
      Visits (ReleaseScan.grammar d (some start)) wire s visits := by
  let g := ReleaseScan.grammar d (some start)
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
      have same := ScanEngine.step_agrees (ReleaseScan.decoder d (some start)) rep safe size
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
theorem maxima (d : Directory) (start : Nat) (wire : Bytes) (scratch : Driver.Scratch) (m : μ)
    (size : wire.length ≤ 4000000) (code : List ReleaseControl.Instr) (parsed : ReleaseControl.scan d (some start) wire = .code code) :
    ∃ visits, RoutineWalk.Runs (ScanEngine.step (ReleaseScan.decoder d (some start)) wire)
      (Walk.start wire scratch m) (some visits) ∧
      RoutineDepth.bounds visits = RoutineDepth.bounds (traceList ⟨0,0⟩ code) := by
  obtain ⟨out, ran, admitted⟩ := RoutineWalk.scan d start wire scratch m size
  rw [parsed] at admitted
  cases out with
  | none => cases admitted
  | some visits =>
    refine ⟨visits, ran, ?_⟩
    have initial : ScanStack.Rep (Walk.start wire scratch m) (Scan.initial wire) :=
      ScanStack.Rep.start _ _ rfl (UInt64.toNat_ofNat_of_lt' (by change wire.length < 2^64; omega)) rfl rfl
    exact (from_source d start wire size ran _ _ rfl initial (Scan.valid_initial wire)).maxima parsed

end RegScript.CSource.DepthWalk
