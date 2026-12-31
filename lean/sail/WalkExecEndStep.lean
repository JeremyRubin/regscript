import WalkExecEndWrites

/-! Compose a rs_walk_step on an exhausted range with the return
  driver. Only the control transition depends on the frame kind. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : Prefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site}
variable {j left pos width parent value origin : Nat} {b : RAM} {t : Cpu}
  {next : List Saved} {outer : List Nat}

structure EndAt (domain : Nat → Prop) (t : Cpu) (v w : Registers) (m : RAM)
    (site start owner origin : Nat) (cur : Suspended) (frames : List Saved) (ids : List Nat) :
    Prop where
  args : TableArgs domain v w
  call : ExecCall v w site owner
  low : 4000 ≤ v 2
  ready : Ready t w (ptr start)
  ram : Covers t m domain
  abi : Caller domain w (site+216) (origin+cur.first) cur.len
  input : OperandReader (w 12) (origin+cur.first) cur.len m []
  stack : WalkBatch.Stack domain w
  machine : Ordinals w
  state : Resident w m ⟨cur.len, cur.len, frames, ids⟩
  ordinal : readLE m 1 (w 10+64) = ids.headD 0
  active : ids ≠ [] → readLE m 1 (w 10+65) = 1
  small : frames.length ≤ 36
  bound : ids.length ≤ 4

/-- The additional direction needed to reject loop-only sources.
    LiveFrames already supplies the activation bit for nonempty stacks. -/
def Inactive (v : Registers) (m : RAM) (ids : List Nat) :=
  ids = [] → readLE m 1 (v 10+65) = 0

theorem Inactive.cons (v : Registers) (m : RAM) (i : Nat) (ids : List Nat) :
    Inactive v m (i::ids) := by simp [Inactive]

def EndBack (text : List Nat) (domain : Nat → Prop) (t : Cpu) (v w : Registers)
    (m : RAM) (site : Nat) (f : Suspended) (next : List Saved) (ids outer : List Nat) :=
  ∃ a, EndWrites v a m ∧ More text domain t w (site+216) a ∧
    Resident w a ⟨f.pos, f.len, next, outer⟩ ∧ readLE a 1 (w 10+64) = outer.headD 0 ∧
      (outer ≠ [] → readLE a 1 (w 10+65) = 1) ∧ (Inactive w m ids → Inactive w a outer)

theorem EndAt.savedOrdinal (atEnd : EndAt domain t v w m site start owner origin cur frames ids)
    (i : Nat) (lo : w 10+64 ≤ i) (hi : i < w 10+66) : saved w m i = m i := by
  have := atEnd.machine.stack
  have := atEnd.abi.top
  apply Spill.untouched_byte
  intro r present
  have := spills r present
  unfold WalkBatch.base at *
  omega

theorem AtWalk.resume
    (walk : AtWalk text domain s v caller pc m site start owner program count addr bytes
      work calls cur fs)
    (code : ExecExit (loadLinked text 0) site) (image : Link.Image text)
    (entry : DequeCaller domain v caller pc) (data : LiveFrames v m cur frames ids)
    (done : cur.pos = cur.len) (base : f.first = cur.first) (valid : f.valid program)
    (level : f.depth = next.length) (countEq : loops next = outer.length)
    (limited : outer.length ≤ 4) (branches : ifs next ≤ 32)
    (run : ∀ {t w}, EndAt domain t v w m site start owner (caller 11) cur frames ids →
      EndBack text domain t v w m site f next ids outer) :
    ∃ a, ControlWrites v a m ∧ AtLoop text domain s v caller pc a site owner ∧
      ExecutionState domain v a (caller 11) program count addr bytes work calls f fs ∧
      LiveFrames v a f next outer ∧ (Inactive v m ids → Inactive v a outer) := by
  obtain ⟨⟨fuel, w, ⟨t, steps, ready, ram⟩, args, frame, call⟩, state⟩ := walk
  obtain ⟨abi, input⟩ := call.active args entry state.driver
  rw [List.length_eq_zero_iff.mp (state.driver.unread.trans (by omega))] at input
  obtain ⟨stack, machine, _⟩ := call.loopStack args entry
  have fields : ExecStack w m frames ids :=
    execStackAt (v := execView v) call.reader call.machine data.stack
  have current : Resident w m ⟨cur.len, cur.len, frames, ids⟩ := by
    refine ⟨?_, ?_, fields.depth, fields.count, fields.frames, fields.slots⟩
    · rw [call.reader]
      exact state.driver.current.position.trans done
    rw [call.reader]
    exact state.driver.current.length
  obtain ⟨a, change, ⟨cost, r, saved, status, _, tail, hit, mem⟩, result, ordinal, active, idle⟩ :=
    run (t := t) (w := w) ⟨args, call, entry.low, ready, ram, abi, input, stack,
      machine, current, fields.outer, by rw [call.machine]; exact data.active, data.small, data.limited⟩
  have writes := change.control
  have back : Link.AtPC text domain s (fuel+cost) (site+216) r a :=
    ⟨_, steps.append tail, hit, mem⟩
  have held : Restores w r := fun i _ free => saved i free
  have out : AtStatus text domain s v caller pc a site owner 3 :=
    ⟨_, _, back, args.restored held back,
      (frame.steady (.ofRestores held)).keepAboveReturns (writes.spills entry),
      call.toExecRegs.after held, status⟩
  have live : ExecStack w a next outer :=
    ⟨result.depth, result.loops, result.frames, result.ids, ordinal⟩
  have final := execStackAt (w := execView v) call.reader.symm call.machine.symm live
  refine ⟨a, writes, out.more code image, ?_, ⟨level, final, ?_, countEq, limited, branches,
    by rw [← call.machine]; exact active⟩, ?_⟩
  · apply writes.state entry state (change.counters entry state.budget) base valid
    · have h := result.limit
      rw [call.reader] at h
      exact h
    · have h := result.cursor
      rw [call.reader] at h
      exact h
    exact final.depth.trans level.symm
  · have := entry.machine
    have := entry.top
    have := entry.high
    exact (read_same _ _ (fun k lo hi => change k (by omega) (by omega) (by omega))).trans
      data.definition
  unfold Inactive at idle
  rwa [call.machine] at idle

theorem AtLoop.nested (loop : AtLoop text domain s v caller pc m site owner)
    (driver : DriverCode text site start l) (entry : DequeCaller domain v caller pc)
    (state : ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs)
    (deeper : ∀ f ∈ fs, f.depth < cur.depth) :
    AtWalk text domain s v caller pc m site start owner program count addr bytes work calls cur fs := by
  refine ⟨?_, state⟩
  cases fs with
  | nil => exact loop.noCalls driver.entry driver.image entry state.driver.stack.count
  | cons f fs =>
    have checked := loop.inspect driver.entry driver.check driver.image entry state.driver.stack
    have ne := Nat.ne_of_gt (deeper f List.mem_cons_self)
    rw [if_neg (mt state.driver.ready.mp (fun h => ne h.2))] at checked
    exact checked

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
