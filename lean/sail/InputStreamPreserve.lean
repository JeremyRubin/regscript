import InputStreamPayload
import InputDebitLayout
import WalkExecCallerBytes
import WalkExecStoreWrites

/-! The stream occupies caller bytes through the scan, scratch allocation
  and main entry. Register writes preserve the descriptor and payload. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {m a : RAM} {v : Registers} {p len pos : Nat}
  {xs ys : List UInt8}

open Verifier CSource.Charge

variable {caller : Registers} {pc workspace slots width storage size : Nat}

def StreamSafe (v : Registers) (workspace width p len : Nat) :=
  ∀ k, p ≤ k → k < p+len → CallerByte v workspace width k

theorem StreamSafe.pooled {base : Nat} (room : 22576 ≤ base)
    (sp : caller 2 = base) (machine : caller 10 = base+80)
    (away : len ≠ 0 → Input.OutsideInput base p len)
    (apart : len ≠ 0 → AwayFromWorkspace workspace slots width p len) :
    StreamSafe (dequeView caller) workspace width p len := by
  intro k lo hi
  have gap := away (by omega)
  have work := apart (by omega)
  have top : dequeView caller 2 = base-22576 := by change caller 2-22576 = _; rw [sp]
  have arg : dequeView caller 10 = base+80 := machine
  unfold Input.OutsideInput at gap
  unfold AwayFromWorkspace workspaceSize at work
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem StreamView.scanned {program : List UInt8} {work : Work}
    (h : StreamView domain v m p len pos xs)
    (safe : StreamSafe v workspace width p len)
    (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width)
    (writes : LocalWrites v a (arenaReference v caller m program work)) :
    StreamView domain v (clearLengths a workspace) p len pos xs := by
  have := entry.top
  have := entry.high
  have := entry.machine
  refine h.keep ?_ (fun k lo hi => (safe k (by omega) hi).scanned writes)
  intro k lo hi
  rw [clearLengths.machine space k (by omega) (by omega), writes k (by omega), arenaReference,
    preflightRAM.keep (by omega), entry.keepMachine (by omega) (by omega)]

theorem StreamView.allocated {zero : Bool} {contents : RAM}
    (h : StreamView domain v m p len pos xs)
    (outside : OutsideDeque v storage size)
    (fresh : pos < len → p+len ≤ storage ∨ storage+size ≤ p+pos) :
    StreamView domain v (allocationRAM m zero storage size contents) p len pos xs := by
  have := outside.2
  refine h.keep (fun k lo hi => allocationRAM.outside (by omega)) ?_
  intro k lo hi
  have := fresh (by omega)
  exact allocationRAM.outside (by omega)

theorem StreamView.first {count wire n : Nat}
    (h : StreamView domain v m p len pos xs)
    (safe : StreamSafe v workspace width p len)
    (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width) (small : count ≤ 255) :
    StreamView domain v (firstRAM v m workspace count storage wire n) p len pos xs :=
  h.keep (fun k lo hi => firstRAM.machine entry space small (by omega) (by omega))
    (fun k lo hi => (safe k (by omega) hi).ready small)

/-- At a main boundary the counters are supplied directly. Of the
    machine fields only the pointer must be carried from entry. -/
theorem StreamView.fromCaller {owner : Nat} (h : StreamView domain v m p len pos xs)
    (safe : StreamSafe v workspace width p len)
    (counters : StreamCounters v a len pos)
    (pointer : ∀ k, v 10+40 ≤ k → k < v 10+48 → a k = m k)
    (kept : CallerBytes v workspace width owner size m a)
    (fresh : pos < len → p+len ≤ bankBase workspace width owner ∨
      bankBase workspace width owner+size ≤ p+pos) :
    StreamView domain v a p len pos xs := by
  refine ⟨counters, (read_same _ _ pointer).trans h.pointer,
    h.nonnull, h.remaining, h.payload.keep ?_⟩
  intro k lo hi
  have := h.remaining
  have := fresh (by omega)
  exact kept k (safe k (by omega) (by omega)) (by omega)

theorem StreamView.stored (h : StreamView domain v m p len pos xs)
    (safe : StreamSafe v workspace width p len)
    (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width)
    (writes : StoreWrites v workspace width a m) :
    StreamView domain v a p len pos xs := by
  refine h.keep (fun k lo hi => writes.machine space entry (by omega) (by omega)) ?_
  intro k lo hi
  obtain ⟨stack, machine, tables, data⟩ := safe k (by omega) hi
  exact writes k (by omega) (by omega) (by omega) (by omega) (by omega) data

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
