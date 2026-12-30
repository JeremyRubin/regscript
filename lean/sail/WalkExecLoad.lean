import WalkExecFields

/-! Load the verifier table, page mode, pool and main span and compute the stack locations of
  ReturnFrame and RegisterShadow arrays. The latter reuses the region
  that previously held the preflight reader. -/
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

/-- Resident verification uses a null page tracker. The driver reads the
    slot once before entering the loop and keeps it in a saved register. -/
def ResidentMode (domain : Nat → Prop) (v : Registers) (m : RAM) :=
  ∃ table, Mapped domain 8 (v 10+8) ∧ readLE m 8 (v 10+8) = table ∧
    table+80 ≤ 2^64 ∧ Mapped domain 8 (table+72) ∧ readLE m 8 (table+72) = 0

structure SetupRegs (v w : Registers) (p n : Nat) : Prop where
  main : w 10 = p
  length : w 11 = n
  pool : w 18 = poolBase v
  resident : w 19 = 0
  returns : w 13 = v 2+18392
  shadow : w 14 = v 2+10560

private theorem setupValues (op : Alu) (w : Registers) (p n table pool : Nat) :
    let t := execSetup op w p n table pool 0
    Steady w t ∧ t 9 = w 9 ∧ t 10 = p ∧ t 11 = n ∧ t 18 = pool ∧
      t 19 = 0 ∧ t 13 = op.plus (w 2) (op.plus 16384 2008) ∧
      t 14 = op.plus (w 2) (op.plus 12288 (2^64-1728)) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro k _ quiet _ a b _ _
  have free : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 := by simp [volatile] at quiet; omega
  simp only [execSetup, put, a, b, free, ↓reduceIte]

theorem ExecEntry.reload (code : ExecEntry (loadLinked text 0) site start)
    (image : Link.Image text) (args : TableArgs domain v w)
    (frame : DequeFrame domain v w caller pc m)
    (hit : Link.AtPC text domain s fuel (site+187) w m) (fields : ExecFields domain v m p n)
    (mode : ResidentMode domain v m) :
    ∃ t, Link.AtPC text domain s (fuel+11) (site+198) t m ∧
      Steady w t ∧ t 9 = w 9 ∧ SetupRegs v t p n := by
  have := frame.top
  have := frame.room
  have := fields.room
  obtain ⟨table, machine, pointer, room, mapped, pages⟩ := mode
  obtain ⟨same, owned, main, len, pool, resident, ret, shadow⟩ :=
    setupValues rv w p n table (poolBase v)
  rw [args.sp, show rv.plus 16384 2008 = 18392 by decide] at ret
  rw [args.sp, show rv.plus 12288 (2^64-1728) = 10560 by decide] at shadow
  refine ⟨_, ?_, same, owned, main, len, pool, resident, ret.trans (Nat.mod_eq_of_lt (by omega)),
    shadow.trans (Nat.mod_eq_of_lt (by omega))⟩
  apply hit.then_segment image (by decide)
  rw [code.load, args.sp, args.machine,
    show rv.plus (v 2) 8 = v 2+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2) 16 = v 2+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 8 = v 10+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 344 = v 10+344 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => fields.frame k (by omega) (by omega)) fields.pointer ?_
  refine Link.Reaches.load (fun k lo hi => fields.frame k (by omega) (by omega)) fields.length ?_
  refine Link.Reaches.load machine pointer ?_
  refine Link.Reaches.load fields.machine fields.pool ?_
  rw [show rv.plus table 72 = table+72 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load mapped pages (Link.Reaches.tail _ _ _ _)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
