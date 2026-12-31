import WalkExecDriverState

/-! Follow consecutive returns until rs_walk_step runs again, a new
  batch ID reaches its descriptor, or the verifier must reject.
  Every recursion removes exactly one saved reader. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {cur f : Suspended} {fs : List Suspended} {l : Site}

inductive Route where
  | walk
  | routine (id : UInt8)
  | invalid

structure Next where
  route : Route
  current : Suspended
  stack : List Suspended

def drive (program : List UInt8) (count : Nat) : List Suspended → Suspended → Next
  | [], cur => ⟨.walk, cur, []⟩
  | f::fs, cur =>
    if cur.pos = cur.len ∧ cur.depth = f.depth then
      if f.batch then
        let next := f.afterId program
        match Batch.onWire true count (f.rest program) with
        | .complete => drive program count fs next
        | .routine id => ⟨.routine id, next, fs⟩
        | .invalid => ⟨.invalid, next, fs⟩
      else drive program count fs f
    else ⟨.walk, cur, f::fs⟩

def Driven (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (l : Site) (origin : Nat)
    (program : List UInt8) (count : Nat) (next : Next) :=
  ∃ a, DriverWrites v a m ∧ DriverState domain v a origin program count next.current next.stack ∧
    match next.route with
    | .walk => FirstExec text domain s v caller pc a site start owner
    | .routine id => VisitOutcome text domain s v caller pc a site owner l count (.routine id)
    | .invalid => ThroughFree text domain s v caller pc a site owner false

theorem Driven.before {next : Next}
    (out : Driven text domain s v caller pc a site start owner l origin program count next)
    (same : DriverWrites v a m) :
    Driven text domain s v caller pc m site start owner l origin program count next := by
  obtain ⟨_, writes, state, hit⟩ := out
  exact ⟨_, writes.trans same, state, hit⟩

theorem DriverState.walk (state : DriverState domain v m origin program count cur fs)
    (step : FirstExec text domain s v caller pc m site start owner) :
    Driven text domain s v caller pc m site start owner l origin program count ⟨.walk, cur, fs⟩ :=
  ⟨_, fun _ _ _ _ _ => rfl, state, step⟩

theorem AtLoop.pop (loop : AtLoop text domain s v caller pc m site owner)
    (code : DriverCode text site start l) (entry : DequeCaller domain v caller pc)
    (state : DriverState domain v m origin program count cur (f::fs))
    (ready : cur.pos = cur.len ∧ cur.depth = f.depth) :
    let a := returnRAM v m fs.length origin f
    DriverState domain v a origin program count f fs ∧
      AfterPop text domain s v caller pc a site owner f.batch := by
  have valid := state.valid f List.mem_cons_self
  have := valid.2
  have := state.data.bytes.range
  have inspected := loop.inspect code.entry code.check code.image entry state.stack
  rw [if_pos (state.ready.mpr ready)] at inspected
  obtain ⟨remaining, saved, hit⟩ := inspected.unwind code.check code.image entry state.stack
    state.data.programBase (by omega)
  exact ⟨state.pop entry ready.2 remaining saved, hit⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
