import WalkExecMemory

/-! Execute the eight stores and start the return-stack test with
  the actual pool address, owner pointer and two status constants. -/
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

structure ExecRegs (v w : Registers) (owner : Nat) : Prop where
  owned : w 9 = owner
  pool : w 18 = poolBase v
  resident : w 19 = 0
  more : w 21 = 3
  complete : w 22 = 1

theorem ExecRegs.after (regs : ExecRegs v w owner) (saved : Restores w t) : ExecRegs v t owner :=
  ⟨(saved 9 (by decide) rfl).trans regs.owned, (saved 18 (by decide) rfl).trans regs.pool,
    (saved 19 (by decide) rfl).trans regs.resident, (saved 21 (by decide) rfl).trans regs.more,
    (saved 22 (by decide) rfl).trans regs.complete⟩

theorem ExecEntry.initialize (code : ExecEntry (loadLinked text 0) site start)
    (image : Link.Image text) (args : TableArgs domain v w)
    (hit : Link.AtPC text domain s fuel (site+198) w m) (regs : SetupRegs v w p n)
    (owned : w 9 = owner) :
    Link.AtPC text domain s (fuel+11) (site+217) (execRegs rv w) (execRAM v m p n) ∧
    Steady w (execRegs rv w) ∧ ExecRegs v (execRegs rv w) owner := by
  have := args.state
  have := args.stack.room
  refine ⟨?_, ?_, owned, regs.pool, regs.resident, rfl, rfl⟩
  · apply hit.then_segment image (by decide)
    rw [code.init, regs.main, regs.length, regs.pool, regs.returns, regs.shadow,
      args.baseAddress, poolBase,
      show rv.plus (v 2+9728) 820 = v 2+10548 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 2+9728) 824 = v 2+10552 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 2+9728) 828 = v 2+10556 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 2+8184) 1856 = v 2+10040 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 2+8184) 1864 = v 2+10048 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 2+9728) 360 = v 2+10088 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 2+9728) 368 = v 2+10096 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 2+9728) 376 = v 2+10104 from Nat.mod_eq_of_lt (by omega)]
    rw [← execRAM.order]
    iterate 8 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  intro k _ _ _ _ _ a b
  simp only [execRegs, put, a, b, ↓reduceIte]

theorem ExecEntry.loop (code : ExecEntry (loadLinked text 0) site start)
    (image : Link.Image text) (args : TableArgs domain v w)
    (frame : DequeFrame domain v w caller pc m) (owned : w 9 = owner)
    (hit : Link.AtPC text domain s fuel (site+187) w m) (fields : ExecFields domain v m p n)
    (mode : ResidentMode domain v m) :
    ∃ t, Link.AtPC text domain s (fuel+11+11) (site+217) t (execRAM v m p n) ∧
      TableArgs domain v t ∧ DequeFrame domain v t caller pc (execRAM v m p n) ∧
      ExecRegs v t owner := by
  obtain ⟨_, step, same, ownerReg, setup⟩ := code.reload image args frame hit fields mode
  obtain ⟨next, held, regs⟩ := code.initialize image (args.after same step) step setup (ownerReg.trans owned)
  have keep := same.trans held
  exact ⟨_, next, args.after keep next, (frame.steady keep).keepSpills
    (fun _ _ _ => execRAM.keep (by omega) (by omega)), regs⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
