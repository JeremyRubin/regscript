import WalkExplicitCursors

/-! The final stores can only touch the current record, array flag
  and running offset. The routine count lies between those regions. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {base layout raw cap cursors count : Nat}

theorem placedRAM.keep (small : i < 64) (k : Nat)
    (outside : k < v 2+8184 ∨ v 2+9724 ≤ k) :
    placedRAM v m i used cap base k = m k := by
  have unchanged : bankRecord v m i used cap base k = m k := by
    unfold bankRecord bankSlot
    iterate 6 rw [store_outside _ _ _ _ _ (by omega)]
  unfold placedRAM
  split
  · exact (store_outside _ _ _ _ _ (by omega)).trans unchanged
  exact unchanged

theorem placedRAM.offset (small : i < 64) (loaded : readLE m 4 (v 2+9732) = used) :
    readLE (placedRAM v m i used cap base) 4 (v 2+9732) = used :=
  (read_same _ _ (fun k lo hi => placedRAM.keep small k (by omega))).trans loaded

def committedRAM (v : Registers) (m : RAM) (i used cap base : Nat) :=
  offsetRAM v (placedRAM v m i used cap base) (used+cap*strideOf base)

theorem committedRAM.keep (small : i < 64) (k : Nat)
    (record : k < v 2+8184 ∨ v 2+9724 ≤ k) (size : k < v 2+9732 ∨ v 2+9736 ≤ k) :
    committedRAM v m i used cap base k = m k :=
  (store_outside _ _ _ _ _ size).trans (placedRAM.keep small k record)

theorem committedRAM.writes (small : i < 64) :
    BankWrites v (committedRAM v m i used cap base) m :=
  fun k a b _ _ _ => committedRAM.keep small k (by omega) (by omega)

theorem BankTape.commit (tape : BankTape domain v m program origin addr bytes n ids used xs)
    (bounds : FieldBounds domain v origin program.length) (small : i < 64)
    (fits : used+cap*strideOf base ≤ 520000) :
    BankTape domain v (committedRAM v m i used cap base) program origin addr bytes n
      ids (used+cap*strideOf base) xs := by
  refine ⟨⟨tape.data.toBankState.keep (committedRAM.writes small) bounds,
    (read_same _ _ ?_).trans tape.data.cursors, ?_⟩, tape.limit,
    read_store _ _ _ _ (by change used+cap*strideOf base < 2^32; omega), fits, ?_⟩
  · intro k lo hi; apply committedRAM.keep small <;> omega
  · intro j inside
    exact (read_same _ _ (fun k lo hi => committedRAM.keep small k (by omega)
      (by omega))).trans (tape.data.bank j inside)
  have := bounds.apart
  apply tape.input.keep
  intro k inside
  unfold programReader at inside
  apply committedRAM.keep small <;> omega

theorem BankTape.advance (tape : BankTape domain v m program origin addr bytes n (bankIDs banks) used xs)
    (bounds : FieldBounds domain v origin program.length) (small : banks.length < 64)
    (fits : (bankIDs banks).length+raw/4096 ≤ 255)
    (room : used+cap*strideOf (raw%4096) ≤ 520000) :
    BankTape domain v
      (committedRAM v (boundRAM v m banks.length (bankIDs banks).length raw)
        banks.length used cap (raw%4096)) program origin addr bytes n
      (bankIDs (banks ++ [storedBank used raw cap])) (used+cap*strideOf (raw%4096)) xs := by
  rw [bankIDs_snoc]
  exact (tape.bindIDs bounds fits banks.length).commit bounds small room

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
