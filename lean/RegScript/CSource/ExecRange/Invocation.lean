import RegScript.CSource.Walk.Invoke
import RegScript.CSource.Walk.Main
import RegScript.CSource.ExecRange.Run
import RegScript.ReleaseRoutineDepth

namespace RegScript.CSource.ExecRange
open Driver ReleaseExecHeader ReleaseControl

private theorem unguard {floor : Nat} {step : Transition σ} {s} {out : Driver.Status × Machine σ}
    (act : guarded floor step s = some out) :
    (floor < s.depth.toNat ∨ s.pos < s.limit) ∧ step s = some out := by
  unfold guarded at act
  split at act <;> simp_all

private theorem callee_trace {floor : Nat} {step : Transition σ} {s out}
    (ran : Runs (guarded floor step) s out) :
    match out with
    | none => RoutineCall.Runs floor step s none
    | some b => ¬(floor < b.depth.toNat ∨ b.pos < b.limit) →
        RoutineCall.Runs floor step s (some b.payload) := by
  have test (c : Machine σ) : RoutineCall.pending floor c = true ↔
      floor < c.depth.toNat ∨ c.pos < c.limit := by
    rw [RoutineCall.pending, RoutineCall.selected_eq, RoutineCall.pending_eq]
  have more : RoutineCall.selected.loop.reject .more = false := by
    rw [RoutineCall.selected_eq, RoutineCall.reject_eq]
  induction ran with
  | done c =>
    intro stop
    exact .done (Bool.eq_false_iff.mpr (mt (test c).mp stop))
  | invalid act =>
    refine .fail ((test _).mpr (unguard act).1) (unguard act).2 ?_
    rw [RoutineCall.selected_eq]
    have rejects : ∀ b : Bool, (b = false ↔ Driver.Status.invalid = .more) → b = true := by decide
    exact rejects _ (RoutineCall.reject_eq .invalid)
  | @more c t out act path ih =>
    obtain ⟨pending,next⟩ := unguard act
    cases out with
    | none => exact .more ((test c).mpr pending) next more ih
    | some b => exact fun stop => .more ((test c).mpr pending) next more (ih stop)

private theorem main_trace {step : Transition σ} {s out}
    (ran : Runs (guarded 0 step) s out) :
    match out with
    | none => ∃ t, Walk.Returned step s (.invalid,t)
    | some b => step b = some (.complete,b) → Walk.Returned step s (.complete,b) := by
  induction ran with
  | done c =>
    intro close
    exact .stop (tag := .complete) (Walk.advance_some close) rfl
  | @invalid c t act =>
    exact ⟨t,.stop (tag := .invalid) (Walk.advance_some (unguard act).2) rfl⟩
  | @more c t out act path ih =>
    cases out with
    | none =>
      obtain ⟨t,tail⟩ := ih
      exact ⟨t, .again (tag := .more) (Walk.advance_some (unguard act).2) rfl tail⟩
    | some b =>
      exact fun close => .again (tag := .more) (Walk.advance_some (unguard act).2) rfl (ih close)

theorem definition_range {decode : FrameReader} [FrameGrammar decode] (e : Effects σ) (call : Invoke σ) (d : Directory) (start fuel off : Nat)
    (a b : Depth) (bytes : Bytes) (ords : List Nat) (ifs : Nat) (s : σ) :
    ReleaseReplay.range d (some start) e call fuel off a bytes ords ifs s decode =
      ReleaseReplay.range d (some start) e call fuel off b bytes ords ifs s decode := by
  induction fuel generalizing off a b bytes ords ifs s with
  | zero => cases bytes <;> rfl
  | succ fuel ih =>
    cases bytes with
    | nil => rfl
    | cons h tail =>
      simp only [ReleaseReplay.range, FrameGrammar.inherited (read := decode) d start a.loops b.loops]
      cases decode d (some start) b.loops h tail with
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
            simp only [ih _ {a with loops := a.loops+1} {b with loops := b.loops+1} body, ih _ a b rest]
          | branch sel n yes no rest =>
            cases act <;> first | rfl | skip
            dsimp only
            simp only [ih _ {a with branches := a.branches+1} {b with branches := b.branches+1} yes,
              ih _ {a with branches := a.branches+1} {b with branches := b.branches+1} no, ih _ a b rest]

/-- Each definition has fresh local scratch. Machine values and the caller's
current ordinal are shared. The low frame and ordinal cells remain arbitrary. -/
theorem callRoutine {decode : FrameReader} [FrameGrammar decode] (e : Effects σ) (call : Invoke σ) (d : Directory) (start : Nat) (wire : Bytes) (code : List Instr)
    (scratch : Scratch) (outer : List Nat) (ifs : Nat) (s : σ) (size : wire.length ≤ 4000000)
    {reader : Transition σ} (agree : OnFrame decode e call d (some start) outer wire reader)
    (r : scan d (some start) wire decode = .code code)
    (fit : let peak := RoutineDepth.bounds (traceList ⟨0,0⟩ code)
      peak.loops+outer.length ≤ 4 ∧ peak.branches+ifs ≤ 32) :
    RoutineCall.Runs (ifs+outer.length) (stepWith reader) (RoutineCall.start wire scratch outer ifs s)
      (ReleaseReplay.range d (some start) e call wire.length 0 ⟨0,0⟩ wire outer ifs s decode) := by
  let c := RoutineCall.start wire scratch outer ifs s
  let depth : Depth := ⟨outer.length,ifs⟩
  have hl : outer.length ≤ 4 := Nat.le_trans (Nat.le_add_left _ _) fit.1
  have hb : ifs ≤ 32 := Nat.le_trans (Nat.le_add_left _ _) fit.2
  have scanned := (inherited_scan d start wire code r depth hl hb).mp fit
  have stored := RoutineCall.start_eq wire scratch outer ifs s
  have loops : c.loops.toNat = outer.length := by
    rw [show c = _ from stored]
    exact UInt32.toNat_ofNat_of_lt' (by change outer.length < 2^32; omega)
  have floor : c.depth.toNat = ifs+outer.length := by
    rw [show c = _ from stored]
    exact UInt32.toNat_ofNat_of_lt' (by change ifs+outer.length < 2^32; omega)
  have loc : At outer outer ifs 0 wire.length c :=
    ⟨rfl, UInt64.toNat_ofNat_of_lt' (by change wire.length < 2^64; omega), loops, floor,
     activeOrds_inherited outer c loops, rfl, rfl⟩
  have ran := checked e call d (some start) outer wire agree
    (ifs+outer.length) size _ 0 wire.length wire outer ifs c loc
    (Nat.le_of_eq floor.symm) (Nat.zero_le _) (Nat.le_refl _) (by simp [Native.rangeBytes]) hl hb scanned
  rw [definition_range (decode := decode) e call d start _ _ depth ⟨0,0⟩ wire] at ran
  change Result _ c wire.length (ReleaseReplay.range d (some start) e call wire.length 0 ⟨0,0⟩ wire outer ifs s decode) at ran
  cases answer : ReleaseReplay.range d (some start) e call wire.length 0 ⟨0,0⟩ wire outer ifs s decode with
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
theorem mainWalk {decode : FrameReader} [FrameGrammar decode] (e : Effects σ) (call : Invoke σ) (d : Directory) (wire : Bytes) (scratch : Scratch) (s : σ)
    {reader : Transition σ} (agree : OnFrame decode e call d none [] wire reader)
    (size : wire.length ≤ 4000000)
    (scanned : scanBytes d none wire.length ⟨0,0⟩ wire decode = .complete) :
    ∃ tag t, Walk.Returned (stepWith reader)
      (Walk.start wire scratch s) (tag,t) ∧
      match ReleaseReplay.range d none e call wire.length 0 ⟨0,0⟩ wire [] 0 s decode with
      | none => tag = .invalid
      | some u => tag = .complete ∧ t.payload = u := by
  let c := Walk.start wire scratch s
  let tr := stepWith reader
  have loc : At [] [] 0 0 wire.length c :=
    ⟨rfl,UInt64.toNat_ofNat_of_lt' (by change wire.length < 2^64; omega),rfl,rfl,
      activeOrds_inherited [] c rfl,rfl,rfl⟩
  have ran := checked e call d none [] wire agree 0 size _ 0 wire.length wire [] 0 c loc
    (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _) (by simp [Native.rangeBytes]) (by decide) (by decide) scanned
  change Result (guarded 0 tr) c wire.length (ReleaseReplay.range d none e call wire.length 0 ⟨0,0⟩ wire [] 0 s decode) at ran
  cases answer : ReleaseReplay.range d none e call wire.length 0 ⟨0,0⟩ wire [] 0 s decode with
  | none =>
    rw [answer] at ran
    obtain ⟨t,loop⟩ := main_trace ran
    exact ⟨.invalid,t,loop,rfl⟩
  | some u =>
    rw [answer] at ran
    obtain ⟨t,path,end_,retained,payload⟩ := ran
    have atEnd : t.pos = t.limit := by
      apply UInt64.toNat_inj.mp
      rw [end_,retained.limit,loc.endPC]
    have depth : t.depth = 0 := retained.depth
    have stop : tr t = some (.complete,t) := Step.call_complete _ _ _ atEnd depth
    exact ⟨.complete,t,main_trace path stop,rfl,payload⟩

end RegScript.CSource.ExecRange
