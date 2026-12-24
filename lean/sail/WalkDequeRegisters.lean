import WalkDequeInput

/-! Compute the live registers at the first memset. The proof uses
  only the ABI guarantee on preserved registers after the call. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace : Nat}
  {program : List UInt8} {work : Work}

def poolCall (op : Alu) (caller : Registers) (site : Nat) :=
  put (poolArgs op (pushedRegs op caller)) 1 (address (site-330))

structure PoolSetup (v caller t : Registers) : Prop where
  sp : t 2 = v 2
  machine : t 8 = v 10
  length : t 9 = caller 12
  pool : t 18 = poolBase v
  base : t 20 = v 2+9728
  fixed : ∀ k, volatile k = false → k ≠ 2 → k ∉ dequeSlots.map Prod.fst → t k = caller k

theorem PoolSetup.after (start : PoolSetup v caller w) (same : Restores w t) :
    PoolSetup v caller t := by
  refine ⟨(same 2 (by decide) rfl).trans start.sp, (same 8 (by decide) rfl).trans start.machine,
    (same 9 (by decide) rfl).trans start.length, (same 18 (by decide) rfl).trans start.pool,
    (same 20 (by decide) rfl).trans start.base, ?_⟩
  intro k quiet sp free
  exact (same k (by intro eq; subst k; exact free (by decide)) quiet).trans
    (start.fixed k quiet sp free)

private theorem fixedPool (op : Alu) (caller : Registers) (site : Nat)
    (k : Nat) (quiet : volatile k = false) (sp : k ≠ 2) (free : k ∉ dequeSlots.map Prod.fst) :
    poolCall op caller site k = caller k := by
  have scratch : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 := by simp [volatile] at quiet; omega
  simp [dequeSlots] at free
  simp only [poolCall, poolArgs, pushedRegs, put, scratch, free, sp, ↓reduceIte]

private theorem poolValues (op : Alu) (caller : Registers) (site : Nat) :
    let t := poolCall op caller site
    t 2 = op.minus (op.plus (caller 2) (2^64-2032)) (op.plus 20480 64) ∧
    t 8 = op.plus (caller 10) 0 ∧ t 9 = op.plus (caller 12) 0 ∧
    t 18 = op.plus (t 2) (op.plus 8192 (2^64-8)) ∧
    t 20 = op.plus (t 2) (op.left (op.plus 0 19) 9) ∧
    t 10 = t 18 ∧ t 11 = op.plus 0 0 ∧ t 12 = op.plus 0 1880 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem DequeCaller.pushSP (args : DequeCaller domain v caller pc) :
    pushedRegs rv caller 2 = v 2+20544 := by
  have := args.top
  have := args.fits 2
  have reg (op : Alu) : pushedRegs op caller 2 = op.plus (caller 2) (2^64-2032) := rfl
  simp only [reg, rv, add]
  omega

theorem DequeCaller.pool (args : DequeCaller domain v caller pc) (site : Nat) :
    let t := poolCall rv caller site
    PoolSetup v caller t ∧ t 10 = poolBase v ∧ t 11 = 0 ∧ t 12 = 1880 := by
  obtain ⟨sp, machine, length, pool, base, dest, zero, size⟩ := poolValues rv caller site
  have := args.top
  have := args.fits 2
  have bottom : rv.minus (rv.plus (caller 2) (2^64-2032)) (rv.plus 20480 64) = v 2 := by
    simp only [rv, add, sub]; omega
  rw [bottom] at sp
  rw [sp, show rv.plus 8192 (2^64-8) = 8184 by decide,
    show rv.plus (v 2) 8184 = poolBase v from Nat.mod_eq_of_lt (by omega)] at pool
  rw [sp, show rv.left (rv.plus 0 19) 9 = 9728 by decide] at base
  exact ⟨⟨sp, (machine.trans (Nat.mod_eq_of_lt (args.fits 10))).trans args.machine.symm,
    length.trans (Nat.mod_eq_of_lt (args.fits 12)), pool, base.trans (Nat.mod_eq_of_lt (show v 2+9728 < 2^64 by omega)),
    fixedPool _ _ _⟩, dest.trans pool, zero, size⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
