import WalkHeaderDebit

/-! Preserve the wire, constants, saved registers and pool through
  header decoding. The debit is the only change outside the local frame. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n : Nat}
  {hdr : Compute.Header} {xs : ReleaseDirectory.Wire} {program : List UInt8}
  {work next : Work}

structure HeaderMemory (domain : Nat → Prop) (v : Registers) (m : RAM) (program : List UInt8)
    (origin addr : Nat) (bytes : List Nat) (work : Work) (workspace : Nat) : Prop where
  source : Source domain v origin addr bytes program m
  constants : OutsideFields v bytes.length addr
  high : v 2+22576 ≤ v 10
  programSafe : origin+program.length ≤ v 10+16 ∨ v 10+24 ≤ origin
  romSafe : addr+bytes.length ≤ v 10+16 ∨ v 10+24 ≤ addr
  meter : HeaderMeter domain v m work
  pointer : Cell domain v m 8 (v 10) workspace
  room : workspace+1066 < 2^64
  machine : Cell domain v m 8 (v 10+344) (poolBase v)
  cursors : readLE m 4 (v 2+9736) = 0
  calls : readLE m 4 (v 2+10032) = 0
  masksClear : readLE m 4 (v 2+10056) = 0
  clear : readLE m 1 (v 2+9720) = 0
  noTable : readLE m 8 (v 2+9744) = 0

theorem HeaderMemory.balance (data : HeaderMemory domain v m program origin addr bytes work workspace)
    (write : HeaderWrites v a m) : HeaderMeter domain v a work := by
  have := data.high
  refine ⟨⟨data.meter.spent.toRegion, (read_same _ _ ?_).trans data.meter.spent.read⟩,
    ⟨data.meter.remaining.toRegion, (read_same _ _ ?_).trans data.meter.remaining.read⟩⟩
  all_goals
    intro k lo hi
    apply write <;> omega

private theorem sameStores {k : Nat} (same : a k = m k) (n p x : Nat) :
    storeLE a n p x k = storeLE m n p x k := by
  induction n generalizing p x with
  | zero => exact same
  | succ n ih => simp only [storeLE, ih]

theorem paidRAM.localOnly (write : HeaderWrites v a m) :
    LocalWrites v (paidRAM v a next hdr) (receipt v m next) := by
  intro k outside
  rw [paidRAM, store_outside _ _ _ _ _ (by omega)]
  exact sameStores (sameStores (write.localOnly k outside) _ _ _) _ _ _

theorem paidRAM.keep (k : Nat) (count : k < v 2+9728 ∨ v 2+9732 ≤ k)
    (meter : k < v 10+16 ∨ v 10+24 ≤ k) : paidRAM v a next hdr k = a k := by
  unfold paidRAM receipt
  iterate 3 rw [store_outside _ _ _ _ _ (by omega)]

theorem paidRAM.frame (high : v 2+22576 ≤ v 10) (saved : DequeFrame domain v w caller pc a) :
    DequeFrame domain v w caller pc (paidRAM v a next hdr) := by
  refine ⟨saved.sp, saved.top, saved.room, saved.link, saved.fixed, ?_⟩
  intro x mem
  have := dequeSlots.inside x mem
  obtain ⟨mapped, value⟩ := saved.saved x mem
  exact ⟨mapped, (read_same _ _ (fun k lo hi => paidRAM.keep k (by omega) (by omega))).trans value⟩

theorem paidRAM.input (data : HeaderMemory domain v m program origin addr bytes work workspace)
    (bounds : FieldBounds domain v origin program.length)
    (input : FieldReader v a origin program.length xs) :
    FieldReader v (paidRAM v a next hdr) origin program.length xs := by
  have := data.high
  have := data.programSafe
  have := bounds.apart
  apply input.keep
  intro k inside
  unfold programReader at inside
  apply paidRAM.keep <;> omega

theorem HeaderMemory.banks (data : HeaderMemory domain v m program origin addr bytes work workspace)
    (bounds : FieldBounds domain v origin program.length) (write : HeaderWrites v a m)
    (small : hdr.routines ≤ 255) (next : Work) :
    let z := paidRAM v a next hdr
    BankState domain v z program origin addr bytes hdr.routines ∧
      Cell domain v z 8 (v 10) workspace ∧ readLE z 4 (v 2+9736) = 0 ∧
      readLE z 1 (v 2+9720) = 0 ∧ readLE z 8 (v 2+9744) = 0 := by
  have := data.high
  have outside {p n : Nat} (stack : OutsideFields v n p)
      (safe : p+n ≤ v 10+16 ∨ v 10+24 ≤ p) :
      ∀ k, p ≤ k → k < p+n → paidRAM v a next hdr k = m k := by
    intro k lo hi
    refine (paidRAM.keep k ?_ (by omega)).trans (write.outside stack k lo hi)
    unfold OutsideFields at stack
    omega
  have source := data.source.keepImages (outside bounds.apart data.programSafe)
    (outside data.constants data.romSafe)
  have pool : OutsideFields v 8 (v 10+344) := .inr (by omega)
  refine ⟨⟨source, data.constants, ⟨data.machine.toRegion,
    (read_same _ _ (outside pool (by omega))).trans data.machine.read⟩, pool,
    read_store _ _ _ _ (by change hdr.routines < 2^32; omega),
    (read_same _ _ ?_).trans data.calls,
    (read_same _ _ ?_).trans data.masksClear⟩, ⟨data.pointer.toRegion,
      (read_same _ _ (outside (.inr (by omega)) (by omega))).trans data.pointer.read⟩,
    (read_same _ _ ?_).trans data.cursors, (read_same _ _ ?_).trans data.clear,
    (read_same _ _ ?_).trans data.noTable⟩
  all_goals
    intro k lo hi
    exact (paidRAM.keep k (by omega) (by omega)).trans
      (write k (by omega) (by omega) (by omega) (by omega))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
