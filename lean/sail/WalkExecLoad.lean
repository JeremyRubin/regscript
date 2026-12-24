import WalkExecFields

/-! Load the three runtime values and compute the stack locations of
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

structure SetupRegs (v w : Registers) (p n : Nat) : Prop where
  main : w 10 = p
  length : w 11 = n
  pool : w 18 = poolBase v
  returns : w 12 = v 2+18392
  shadow : w 13 = v 2+10560

private theorem setupValues (op : Alu) (w : Registers) (p n pool : Nat) :
    let t := execSetup op w p n pool
    Steady w t ∧ t 9 = w 9 ∧ t 10 = p ∧ t 11 = n ∧ t 18 = pool ∧
      t 12 = op.plus (w 2) (op.plus 16384 2008) ∧
      t 13 = op.plus (w 2) (op.plus 12288 (2^64-1728)) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro k _ quiet _ a _ _ _
  have free : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 := by simp [volatile] at quiet; omega
  simp only [execSetup, put, a, free, ↓reduceIte]

theorem ExecEntry.reload (code : ExecEntry (loadLinked text 0) site start)
    (image : Link.Image text) (args : TableArgs domain v w)
    (frame : DequeFrame domain v w caller pc m)
    (hit : Link.AtPC text domain s fuel (site+187) w m) (fields : ExecFields domain v m p n) :
    ∃ t, Link.AtPC text domain s (fuel+9) (site+196) t m ∧
      Steady w t ∧ t 9 = w 9 ∧ SetupRegs v t p n := by
  have := frame.top
  have := frame.room
  have := fields.room
  obtain ⟨same, owned, main, len, pool, ret, shadow⟩ := setupValues rv w p n (poolBase v)
  rw [args.sp, show rv.plus 16384 2008 = 18392 by decide] at ret
  rw [args.sp, show rv.plus 12288 (2^64-1728) = 10560 by decide] at shadow
  refine ⟨_, ?_, same, owned, main, len, pool, ret.trans (Nat.mod_eq_of_lt (by omega)),
    shadow.trans (Nat.mod_eq_of_lt (by omega))⟩
  apply hit.then_segment image (by decide)
  rw [code.load, args.sp, args.machine,
    show rv.plus (v 2) 8 = v 2+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2) 16 = v 2+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => fields.frame k (by omega) (by omega)) fields.pointer ?_
  refine Link.Reaches.load (fun k lo hi => fields.frame k (by omega) (by omega)) fields.length ?_
  exact Link.Reaches.load fields.machine fields.pool (Link.Reaches.tail _ _ _ _)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
