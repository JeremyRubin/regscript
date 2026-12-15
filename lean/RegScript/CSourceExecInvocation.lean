import RegScript.CSourceExecRangeRun
import RegScript.ReleaseRoutineDepth

namespace RegScript.CSource.ExecRange
open Driver ReleaseExecHeader ReleaseControl

private theorem unguard {floor : Nat} {step : Transition σ} {s} {out : Driver.Status × Machine σ}
    (act : guarded floor step s = some out) :
    (floor < s.depth.toNat ∨ s.pos < s.limit) ∧ step s = some out := by
  unfold guarded at act
  split at act <;> simp_all

/-- Source call_deque_routine tests the reader and its saved frame baseline
before each call. A return observes the payload and drops local scratch. -/
inductive Callee (floor : Nat) (step : Transition σ) : Machine σ → Option σ → Prop where
  | done {s} : ¬(floor < s.depth.toNat ∨ s.pos < s.limit) → Callee floor step s (some s.payload)
  | fail {s t} : (floor < s.depth.toNat ∨ s.pos < s.limit) → step s = some (.invalid,t) →
      Callee floor step s none
  | more {s t out} : (floor < s.depth.toNat ∨ s.pos < s.limit) → step s = some (.more,t) →
      Callee floor step t out → Callee floor step s out

private theorem callee_trace {floor : Nat} {step : Transition σ} {s out}
    (ran : Runs (guarded floor step) s out) :
    match out with
    | none => Callee floor step s none
    | some b => ¬(floor < b.depth.toNat ∨ b.pos < b.limit) → Callee floor step s (some b.payload) := by
  induction ran with
  | done => exact Callee.done
  | invalid act => exact Callee.fail (unguard act).1 (unguard act).2
  | @more c t out act path ih =>
    cases out with
    | none => exact .more (unguard act).1 (unguard act).2 ih
    | some b => exact fun stop => .more (unguard act).1 (unguard act).2 (ih stop)

private theorem main_trace {step : Transition σ} (fallback : Machine σ → Driver.Status × Machine σ) {s out}
    (ran : Runs (guarded 0 step) s out) :
    let driver := Driver.Runs ⟨true,.more,.outcome⟩ (fun c => (step c).getD (fallback c)) s
    match out with
    | none => ∃ t, driver (.invalid,t)
    | some b => step b = some (.complete,b) → driver (.complete,b) := by
  induction ran with
  | done c =>
    change step c = some (.complete,c) → Driver.Runs ⟨true,.more,.outcome⟩
      (fun st => (step st).getD (fallback st)) c (.complete,c)
    intro close
    exact .stop (tag := .complete) (t := c)
      (show (step c).getD (fallback c) = (.complete,c) by rw [close]; rfl) rfl
  | @invalid c t act => exact ⟨t,.stop (tag := .invalid) (t := t) (by simp [(unguard act).2]) rfl⟩
  | @more c t out act path ih =>
    cases out with
    | none =>
      obtain ⟨t,tail⟩ := ih
      exact ⟨t, .again (tag := .more) (by simp [(unguard act).2]) rfl tail⟩
    | some b => exact fun close => .again (tag := .more) (by simp [(unguard act).2]) rfl (ih close)

theorem definition_range (e : Effects σ) (call : Invoke σ) (d : Directory) (fuel off : Nat)
    (a b : Depth) (bytes : Bytes) :
    ReleaseReplay.range d true e call fuel off a bytes = ReleaseReplay.range d true e call fuel off b bytes := by
  induction fuel generalizing off a b bytes with
  | zero => cases bytes <;> rfl
  | succ fuel ih =>
    cases bytes with
    | nil => rfl
    | cons h tail =>
      funext ords ifs s
      simp only [ReleaseReplay.range, frame_definition_depth d a.loops b.loops]
      cases frame d true b.loops h tail with
      | none => rfl
      | some f =>
        simp only [bind, Option.bind_some]
        congr 1
        funext act
        cases f with
        | special atom rest => cases act <;> dsimp only <;> first | rfl | rw [ih _ a b rest]
        | ordinary f =>
          cases f with
          | success => cases act <;> rfl
          | op args rest => cases act <;> dsimp only <;> first | rfl | rw [ih _ a b rest]
          | loop last body rest =>
            cases act <;> first | rfl | skip
            dsimp only
            rw [ih _ {a with loops := a.loops+1} {b with loops := b.loops+1} body, ih _ a b rest]
          | branch sel n yes no rest =>
            cases act <;> first | rfl | skip
            dsimp only
            rw [ih _ {a with branches := a.branches+1} {b with branches := b.branches+1} yes,
              ih _ {a with branches := a.branches+1} {b with branches := b.branches+1} no, ih _ a b rest]

/-- Each definition has fresh local scratch. Machine values and the caller's
current ordinal are shared. The low frame and ordinal cells remain arbitrary. -/
def startRoutine (wire : Bytes) (scratch : Scratch) (outer : List Nat) (ifs : Nat) (s : σ) :
    Machine σ :=
  {ScanEngine.start wire scratch s with
    depth := (ifs+outer.length).toUInt32
    loops := outer.length.toUInt32
    inLoop := !outer.isEmpty
    ordinal := (outer.headD 0).toUInt8}

theorem callRoutine (e : Effects σ) (d : Directory) (wire : Bytes) (code : List Instr)
    (scratch : Scratch) (outer : List Nat) (ifs : Nat) (s : σ) (size : wire.length ≤ 4000000)
    (r : scan d true wire = .code code)
    (fit : let peak := RoutineDepth.bounds (traceList ⟨0,0⟩ code)
      peak.loops+outer.length ≤ 4 ∧ peak.branches+ifs ≤ 32) :
    let call : Invoke σ := fun _ _ _ _ => none
    Callee (ifs+outer.length) (step e call d true outer wire) (startRoutine wire scratch outer ifs s)
      (ReleaseReplay.range d true e call wire.length 0 ⟨0,0⟩ wire outer ifs s) := by
  dsimp only
  let call : Invoke σ := fun _ _ _ _ => none
  let c := startRoutine wire scratch outer ifs s
  let depth : Depth := ⟨outer.length,ifs⟩
  have hl : outer.length ≤ 4 := Nat.le_trans (Nat.le_add_left _ _) fit.1
  have hb : ifs ≤ 32 := Nat.le_trans (Nat.le_add_left _ _) fit.2
  have scanned := (inherited_scan d wire code r depth hl hb).mp fit
  have loops : c.loops.toNat = outer.length := UInt32.toNat_ofNat_of_lt' (by change outer.length < 2^32; omega)
  have floor : c.depth.toNat = ifs+outer.length := UInt32.toNat_ofNat_of_lt' (by change ifs+outer.length < 2^32; omega)
  have loc : At outer outer ifs 0 wire.length c :=
    ⟨rfl, UInt64.toNat_ofNat_of_lt' (by change wire.length < 2^64; omega), loops, floor,
     activeOrds_inherited outer c loops, rfl, rfl⟩
  have ran := checked e call d true outer wire (ifs+outer.length) size _ 0 wire.length wire outer ifs c loc
    (Nat.le_of_eq floor.symm) (Nat.zero_le _) (Nat.le_refl _) (by simp [Native.rangeBytes]) hl hb scanned
  rw [definition_range e call d _ _ depth ⟨0,0⟩ wire] at ran
  change Result _ c wire.length (ReleaseReplay.range d true e call wire.length 0 ⟨0,0⟩ wire outer ifs s) at ran
  cases answer : ReleaseReplay.range d true e call wire.length 0 ⟨0,0⟩ wire outer ifs s with
  | none => rw [answer] at ran; exact callee_trace ran
  | some v =>
    rw [answer] at ran
    obtain ⟨t, path, end_, retained, payload⟩ := ran
    have stopped : ¬(ifs+outer.length < t.depth.toNat ∨ t.pos < t.limit) := by
      rw [retained.depth, floor, UInt64.lt_iff_toNat_lt, end_, retained.limit, loc.endPC]
      omega
    exact payload ▸ callee_trace path stopped

/-- The imported unbounded do/while's execution result, including its full
machine state, after an admitted main preflight on any 4 MB-bounded program. -/
theorem mainWalk (e : Effects σ) (call : Invoke σ) (d : Directory) (wire : Bytes) (scratch : Scratch) (s : σ)
    (fallback : Machine σ → Driver.Status × Machine σ) (size : wire.length ≤ 4000000)
    (scanned : scanBytes d false wire.length ⟨0,0⟩ wire = .complete) :
    ∃ tag t, CallsWalk (ScanEngine.start wire scratch)
      (fun c => (step e call d false [] wire c).getD (fallback c)) s (tag,t) ∧
      match ReleaseReplay.range d false e call wire.length 0 ⟨0,0⟩ wire [] 0 s with
      | none => tag = .invalid
      | some u => tag = .complete ∧ t.payload = u := by
  let c := ScanEngine.start wire scratch s
  let tr := step e call d false [] wire
  have loc : At [] [] 0 0 wire.length c :=
    ⟨rfl,UInt64.toNat_ofNat_of_lt' (by change wire.length < 2^64; omega),rfl,rfl,
      activeOrds_inherited [] c rfl,rfl,rfl⟩
  have ran := checked e call d false [] wire 0 size _ 0 wire.length wire [] 0 c loc
    (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _) (by simp [Native.rangeBytes]) (by decide) (by decide) scanned
  change Result (guarded 0 tr) c wire.length (ReleaseReplay.range d false e call wire.length 0 ⟨0,0⟩ wire [] 0 s) at ran
  cases answer : ReleaseReplay.range d false e call wire.length 0 ⟨0,0⟩ wire [] 0 s with
  | none =>
    rw [answer] at ran
    obtain ⟨t,loop⟩ := main_trace fallback ran
    exact ⟨.invalid,t,⟨_,production_eq,loop⟩,rfl⟩
  | some u =>
    rw [answer] at ran
    obtain ⟨t,path,end_,retained,payload⟩ := ran
    have atEnd : t.pos = t.limit := by
      apply UInt64.toNat_inj.mp
      rw [end_,retained.limit,loc.endPC]
    have depth : t.depth = 0 := retained.depth
    have stop : tr t = some (.complete,t) := Step.call_complete _ _ _ atEnd depth
    exact ⟨.complete,t,⟨_,production_eq,main_trace fallback path stop⟩,rfl,payload⟩

end RegScript.CSource.ExecRange
