import RegScript.CSource.ReleaseScanGrammar
import RegScript.ReleaseRoutineDepth

namespace RegScript.CSource.DepthWalk
open Native Wire ReleaseControl

variable {decode : FrameReader} [FrameGrammar decode]

/-- The parent's outermost end survives every push, pop and IF transition. -/
def edge (limit : Nat) : List Scan.Saved → Nat
  | [] => limit
  | f::fs => edge f.parentEnd fs

def add (s : Scan.State) (pad : List Scan.Saved) : Scan.State := {s with frames := s.frames ++ pad}

def inside (s : Scan.State) (pad : List Scan.Saved) : Prop :=
  Scan.loops (s.frames++pad) ≤ 4 ∧ Scan.ifs (s.frames++pad) ≤ 32

private theorem reads (d : Directory) (start : Nat) (fs extra : List Scan.Saved) (h : UInt8) (tail : Bytes) :
    (ReleaseScan.grammar decode d (some start)).read (Scan.loops (fs++extra)) h tail =
      (ReleaseScan.grammar decode d (some start)).read (Scan.loops fs) h tail := by
  change ReleaseRange.physical decode d (some start) _ h tail = ReleaseRange.physical decode d (some start) _ h tail
  unfold ReleaseRange.physical
  rw [FrameGrammar.inherited (read := decode) d start _ (Scan.loops fs)]

set_option linter.unusedSimpArgs false in
/-- Starting with extra inert outer frames simulates an inherited floor until
one of the two physical frame limits is exceeded. All frame ends and byte
offsets within the routine stay identical during this comparison. -/
theorem step_added (d : Directory) (start : Nat) (wire : Bytes) (s n : Scan.State) (pad : List Scan.Saved)
    (live : inside s pad) (go : (ReleaseScan.grammar decode d (some start)).step wire s = .inr n) :
    edge n.limit n.frames = edge s.limit s.frames ∧
    (inside n pad → (ReleaseScan.grammar decode d (some start)).step wire (add s pad) = .inr (add n pad)) ∧
    (¬inside n pad → (ReleaseScan.grammar decode d (some start)).step wire (add s pad) = .inl .malformed) := by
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
      cases rd : (ReleaseScan.grammar decode d (some start)).read (Scan.loops fs) h tail with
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
    (trace : Visits (ReleaseScan.grammar decode d (some start)) wire s visits)
    (safe : Scan.Valid wire.length s) (edgeEq : edge s.limit s.frames = wire.length)
    (live : inside s (padding wire.length base)) :
      ((ReleaseScan.grammar decode d (some start)).result wire (add s (padding wire.length base)) = .complete ↔
        ∀ v ∈ visits, room base v) := by
  let g := ReleaseScan.grammar decode d (some start)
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
    (ReleaseScan.grammar decode d (some start)).part base.branches base.loops wire = .complete ↔
      scanBytes d (some start) wire.length base wire decode = .complete := by
  have eq := ReleaseRange.scanFuel_eq decode d (some start) wire.length base.branches base.loops wire
  change ((ReleaseScan.grammar decode d (some start)).part base.branches base.loops wire) =
    ReleaseRange.status (scanBytes d (some start) wire.length base wire decode) at eq
  cases a : (ReleaseScan.grammar decode d (some start)).part base.branches base.loops wire <;> rw [a] at eq <;>
    cases b : scanBytes d (some start) wire.length base wire decode <;> rw [b] at eq <;> simp_all [ReleaseRange.status]

/-- The peak depths are independent of how the scanner stores its stack. -/
theorem Visits.maxima {d : Directory} {start : Nat} {wire : Bytes} {visits : List Depth}
    (ran : Visits (ReleaseScan.grammar decode d (some start)) wire (Scan.initial wire) visits)
    {code : List ReleaseControl.Instr} (parsed : ReleaseControl.scan d (some start) wire decode = .code code) :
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
    have accepted := scanBytes_eq d (some start) wire.length ⟨0,0⟩ 0 wire [] decode
    change _ = (ReleaseControl.scan d (some start) wire decode).status at accepted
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

end RegScript.CSource.DepthWalk
