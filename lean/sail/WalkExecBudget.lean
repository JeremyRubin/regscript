import WalkExecReader

/-! A funded directory fixes both physical counters before main.
  The descriptor charge excludes the implicit bank. The call counter
  and machine pool pointer survive the same local writes. -/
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

variable {cost : Nat} {calls : UInt32}

theorem preflightRAM.paid (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (enough : cost ≤ work.remaining.toNat) :
    preflightRAM v m program work = receipt v m (bodyCost work cost) := by
  unfold preflightRAM admitHeader
  unfold ReleaseDirectory.parse ReleaseDirectory.layout at parsed
  cases read : Compute.readHeader (program.map UInt8.toFin) with
  | none => simp [read] at parsed
  | some pair =>
    obtain ⟨hdr, xs⟩ := pair
    rw [read] at parsed
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at parsed
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := parsed
    simp only [Option.bind_eq_bind, Option.bind_some, headerCost, debit_eq,
      if_neg (Nat.not_lt.mpr enough)]
    rfl

structure ExecBudget (v : Registers) (m : RAM) (work : Work) (calls : UInt32) : Prop where
  spent : readLE m 4 (v 10+16) = work.spent.toNat
  balance : readLE m 4 (v 10+20) = work.remaining.toNat
  dispatched : readLE m 4 (v 10+24) = calls.toNat
  pool : readLE m 8 (v 10+344) = poolBase v

theorem ExecBudget.keep (data : ExecBudget v m work calls)
    (same : ∀ k, v 10 ≤ k → k < v 10+352 → a k = m k) : ExecBudget v a work calls :=
  ⟨(read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.spent,
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.balance,
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.dispatched,
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.pool⟩

theorem RuntimeDirectory.budget
    (data : RuntimeDirectory domain v a program (caller 11) addr bytes dir)
    (writes : LocalWrites v a (arenaReference v caller m program work))
    (entry : DequeCaller domain v caller pc)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (enough : cost ≤ work.remaining.toNat) (initial : readLE m 4 (v 10+24) = calls.toNat) :
    ExecBudget v a (bodyCost work cost) calls := by
  have := entry.top
  have := entry.high
  have := entry.machine
  unfold arenaReference at writes
  rw [preflightRAM.paid parsed enough] at writes
  let paid := receipt v (dequeInstalled v caller m) (bodyCost work cost)
  refine ⟨(read_same _ _ (other := paid) ?_).trans ?_, (read_same _ _ (other := paid) ?_).trans ?_,
    (read_same _ _ ?_).trans initial,
    data.machine.read⟩
  · exact fun k lo hi => writes k (by omega)
  · unfold paid receipt
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (UInt32.toNat_lt _)
  · exact fun k lo hi => writes k (by omega)
  · exact read_store _ _ _ _ (UInt32.toNat_lt _)
  intro k lo hi
  rw [writes k (by omega), receipt, store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega), entry.keepMachine (by omega) (by omega)]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
