import WalkExecStart

/-! When there is no pending call, resident mode skips the page probe.
  The call uses the execution reader and passes a zero scan flag. -/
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

structure ExecCall (v w : Registers) (site owner : Nat) : Prop extends ExecRegs v w owner where
  link : w 1 = address (site+216)
  machine : w 10 = v 10
  execute : w 11 = 0
  reader : w 12 = v 2+10088

theorem ExecEntry.noCalls (code : ExecEntry (loadLinked text 0) site start)
    (image : Link.Image text) (args : TableArgs domain v w)
    (hit : Link.AtPC text domain s fuel (site+217) w m)
    (regs : ExecRegs v w owner) (mapped : Mapped domain 4 (v 2+10032))
    (empty : readLE m 4 (v 2+10032) = 0) :
    Link.AtPC text domain s (fuel+2) (site+266) (put w 10 0) m := by
  have := args.stack.room
  have := args.state
  apply hit.then_segment image (by decide)
  rw [code.count, regs.pool, poolBase,
    show rv.plus (v 2+8184) 1848 = v 2+10032 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load mapped empty (Link.Reaches.tail _ _ _ _)

private theorem execValues (op : Alu) (w : Registers) (pc : Nat) :
    let t := put (execArgs op w) 1 (address pc)
    Restores w t ∧ t 1 = address pc ∧ t 10 = op.plus (w 8) 0 ∧ t 11 = op.plus 0 0 ∧
      t 12 = op.plus (w 2) (op.plus 8192 1896) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro k ne quiet
  have free : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 := by simp [volatile] at quiet; omega
  simp only [execArgs, put, ne, free, ↓reduceIte]

theorem ExecEntry.invoke (code : ExecEntry (loadLinked text 0) site start)
    (image : Link.Image text) (args : TableArgs domain v w)
    (hit : Link.AtPC text domain s fuel (site+266) w m) (regs : ExecRegs v w owner) :
    ∃ t, Link.AtPC text domain s (fuel+1+7) start t m ∧ Restores w t ∧ ExecCall v t site owner := by
  obtain ⟨same, link, machine, mode, reader⟩ := execValues rv w (site+216)
  have := args.stack.room
  have := args.state
  rw [args.sp, show rv.plus 8192 1896 = 10088 by decide] at reader
  have input : rv.plus (w 8) 0 = w 8 := Nat.mod_eq_of_lt (args.fits 8)
  refine ⟨_, ?_, same, regs.after same, link, machine.trans (input.trans args.machine),
    mode, reader.trans (Nat.mod_eq_of_lt (by omega))⟩
  have direct : Link.AtPC text domain s (fuel+1) (site+209) w m := by
    apply hit.then_tail image (by decide)
    rw [code.pages, regs.resident, if_pos rfl]
  apply direct.then_tail image (by decide)
  rw [code.setup, Replay.direct_call code.call]

theorem ExecEntry.first (code : ExecEntry (loadLinked text 0) site start)
    (image : Link.Image text) (args : TableArgs domain v w)
    (frame : DequeFrame domain v w caller pc m) (owned : w 9 = owner)
    (hit : Link.AtPC text domain s fuel (site+187) w m) (fields : ExecFields domain v m p n)
    (mode : ResidentMode domain v m) :
    ∃ t, Link.AtPC text domain s (fuel+32) start t (execRAM v m p n) ∧ TableArgs domain v t ∧
      DequeFrame domain v t caller pc (execRAM v m p n) ∧ ExecCall v t site owner := by
  obtain ⟨r, loop, ctx, spilled, regs⟩ := code.loop image args frame owned hit fields mode
  have step := code.noCalls image ctx loop regs
    (fun k lo hi => fields.frame k (by omega) (by omega)) (execRAM.empty fields)
  have saved : Restores r (put r 10 0) := by
    intro k _ quiet
    have free : k ≠ 10 := by simp [volatile] at quiet; omega
    exact if_neg free
  obtain ⟨_, call, same, input⟩ := code.invoke image (ctx.restored saved step) step (regs.after saved)
  have kept := composeSaved saved same
  exact ⟨_, call, ctx.restored kept call, spilled.steady (.ofRestores kept), input⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
