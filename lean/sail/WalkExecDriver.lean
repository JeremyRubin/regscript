import WalkExecReturnCode

/-! Invariant at the execution loop and its branches. The owner,
  pool, status constants and the saved outer frame must survive a
  rs_walk_step return as well as each unwind of a suspended reader. -/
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

variable {loc next : Nat}

structure Driver (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w caller : Registers)
    (pc : Nat) (m : RAM) (owner loc : Nat) : Prop where
  hit : ∃ fuel, Link.AtPC text domain s fuel loc w m
  args : TableArgs domain v w
  frame : DequeFrame domain v w caller pc m
  regs : ExecRegs v w owner

theorem DequeFrame.keepAboveReturns (frame : DequeFrame domain v w caller pc m)
    (same : ∀ k, v 2+22472 ≤ k → k < v 2+22576 → a k = m k) :
    DequeFrame domain v w caller pc a := by
  refine ⟨frame.sp, frame.top, frame.room, frame.link, frame.fixed, ?_⟩
  intro x mem
  obtain ⟨mapped, stored⟩ := frame.saved x mem
  have := dequeSlots.inside x mem
  have low : ∀ y ∈ dequeSlots, 1928 ≤ y.2 := by decide
  have := low x mem
  exact ⟨mapped, (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans stored⟩

theorem Driver.update (d : Driver text domain s v w caller pc m owner loc)
    (hit : Link.AtPC text domain s fuel next t a) (same : Restores w t)
    (spills : ∀ k, v 2+22472 ≤ k → k < v 2+22576 → a k = m k) :
    Driver text domain s v t caller pc a owner next :=
  ⟨⟨_, hit⟩, d.args.restored same hit, (d.frame.steady (.ofRestores same)).keepAboveReturns spills,
    d.regs.after same⟩

theorem Driver.advance (d : Driver text domain s v w caller pc m owner loc)
    (hit : Link.AtPC text domain s fuel next t m) (same : Restores w t) :
    Driver text domain s v t caller pc m owner next :=
  d.update hit same (fun _ _ _ => rfl)

def AtLoop (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site owner : Nat) :=
  ∃ w, Driver text domain s v w caller pc m owner (site+217)

theorem AtStatus.more (out : AtStatus text domain s v caller pc m site owner 3)
    (code : ExecExit (loadLinked text 0) site) (image : Link.Image text) :
    AtLoop text domain s v caller pc m site owner := by
  obtain ⟨_, _, hit, args, frame, regs, status⟩ := out
  exact ⟨_, ⟨_, code.more image hit regs status⟩, args, frame, regs⟩

theorem Driver.invoke (d : Driver text domain s v w caller pc m owner (site+266))
    (code : ExecEntry (loadLinked text 0) site start) (image : Link.Image text) :
    FirstExec text domain s v caller pc m site start owner := by
  obtain ⟨_, hit⟩ := d.hit
  obtain ⟨_, call, same, input⟩ := code.invoke image d.args hit d.regs
  exact ⟨_, _, call, d.args.restored same call, d.frame.steady (.ofRestores same), input⟩

theorem AtLoop.noCalls (loop : AtLoop text domain s v caller pc m site owner)
    (code : ExecEntry (loadLinked text 0) site start) (image : Link.Image text)
    (entry : DequeCaller domain v caller pc)
    (empty : readLE m 4 (v 2+10032) = 0) :
    FirstExec text domain s v caller pc m site start owner := by
  obtain ⟨w, d⟩ := loop
  obtain ⟨_, hit⟩ := d.hit
  have := entry.low
  have step := code.noCalls image d.args hit d.regs
    (fun k lo hi => entry.stack k (by omega) (by omega)) empty
  have same : Restores w (put w 10 0) := by
    intro k _ quiet
    have free : k ≠ 10 := by simp [volatile] at quiet; omega
    exact if_neg free
  exact (d.advance step same).invoke code image

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
