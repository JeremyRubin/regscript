import WalkDequeTransfer

/-! The 1880-byte pool ends exactly at the first reader word. The
  saved registers sit above both. Only the installed pool pointer
  changes in the caller's machine before the header debit. -/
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

variable {k p size : Nat}

theorem dequeInstalled.outside
    (stack : k < v 2 ∨ v 2+22576 ≤ k)
    (pool : k < v 10+352 ∨ v 10+360 ≤ k) :
    dequeInstalled v caller m k = m k := by
  rw [dequeInstalled, store_outside _ _ _ _ _ pool, dequeCleared, Link.fillBytes,
    poolBase, if_neg (by omega), dequeReader]
  iterate 3 rw [store_outside _ _ _ _ _ (by omega)]
  apply Spill.untouched_byte
  intro x mem
  have := dequeSlots.inside x mem
  omega

theorem OutsideDeque.keep (safe : OutsideDeque v p size) :
    ∀ k, p ≤ k → k < p+size → dequeInstalled v caller m k = m k := by
  intro k lo hi
  unfold OutsideDeque at safe
  exact dequeInstalled.outside (by omega) (by omega)

theorem DequeCaller.keepMachine (args : DequeCaller domain v caller pc)
    (lo : v 10 ≤ k) (hi : k < v 10+352) : dequeInstalled v caller m k = m k := by
  have := args.high
  have := args.top
  have := args.machine
  exact dequeInstalled.outside (by omega) (by omega)

theorem DequeCaller.keepReader (args : DequeCaller domain v caller pc)
    (lo : v 2+10064 ≤ k) (hi : k < v 2+10088) :
    dequeInstalled v caller m k = dequeReader v caller m k := by
  have := args.high
  have := args.top
  have := args.machine
  rw [dequeInstalled, store_outside _ _ _ _ _ (by omega), dequeCleared, Link.fillBytes,
    poolBase, if_neg (by omega)]

theorem DequeCaller.keepSaved (args : DequeCaller domain v caller pc)
    (lo : v 2+20544 ≤ k) (hi : k < v 2+22576) :
    dequeInstalled v caller m k = dequeSaved v caller m k := by
  have := args.high
  have := args.top
  have := args.machine
  rw [dequeInstalled, store_outside _ _ _ _ _ (by omega), dequeCleared, Link.fillBytes,
    poolBase, if_neg (by omega), dequeReader]
  iterate 3 rw [store_outside _ _ _ _ _ (by omega)]

theorem DequeCaller.empty (args : DequeCaller domain v caller pc) (m : RAM) (size : Nat)
    (lo : v 2+8184 ≤ p) (hi : p+size ≤ v 2+10064) :
    readLE (dequeInstalled v caller m) size p = 0 := by
  have := args.high
  have := args.top
  have := args.machine
  have zero : ∀ k, p ≤ k → k < p+size → dequeInstalled v caller m k = (0 : UInt8) := by
    intro k left right
    rw [dequeInstalled, store_outside _ _ _ _ _ (by omega), dequeCleared, Link.fillBytes,
      poolBase, if_pos (by omega)]
    rfl
  have zeros (n p : Nat) : readLE (fun _ => 0) n p = 0 := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp [readLE, ih]
  exact (read_same _ _ (other := fun _ => 0) zero).trans (zeros _ _)

theorem DequeInput.reader (input : DequeInput domain v caller pc m program addr bytes work workspace) :
    FieldReader v (dequeInstalled v caller m) (caller 11) program.length
      (program.map UInt8.toFin) := by
  have wire : ReleaseDirectory.bytes (program.map UInt8.toFin) = program := by
    rw [ReleaseDirectory.bytes, List.map_map]
    exact List.map_id _
  unfold FieldReader
  rw [wire]
  have := input.bounds.room
  have := input.endPtr
  have := input.bounds.apart
  unfold programReader
  refine ⟨by omega, by omega, by omega, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
  · rw [read_same _ _ (other := dequeReader v caller m) (fun k lo hi => input.keepReader
      (by omega) (by omega)), dequeReader]
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (input.fits 11)
  · rw [read_same _ _ (other := dequeReader v caller m) (fun k lo hi => input.keepReader
      (by omega) (by omega)), dequeReader, read_disjoint _ _ _ _ _ _ (by omega)]
    exact (read_store _ _ _ _ (input.fits 12)).trans input.length
  · rw [read_same _ _ (other := dequeReader v caller m) (fun k lo hi => input.keepReader
      (by omega) (by omega)), Nat.sub_self]
    exact read_store _ _ _ _ (by decide)
  intro i b found
  rw [Nat.sub_self, Nat.add_zero]
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  exact (read_same _ _ (fun k lo hi => input.wireSafe.keep k (by omega) (by omega))).trans
    (input.byte i b found)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
