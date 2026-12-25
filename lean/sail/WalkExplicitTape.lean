import WalkExplicitPath

/-! Track the exact committed cursor vector and arena usage at each
  bank read. A read only touches the reader and two scratch words. -/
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

structure BankTape (domain : Nat → Prop) (v : Registers) (m : RAM)
    (program : List UInt8) (origin addr : Nat) (bytes : List Nat) (n : Nat)
    (ids : List UInt8) (used : Nat) (xs : ReleaseDirectory.Wire) : Prop where
  data : BankImage domain v m program origin addr bytes n ids
  limit : ids.length ≤ 255
  offset : readLE m 4 (v 2+9732) = used
  room : used ≤ 520000
  input : FieldReader v m origin program.length xs

theorem AtBanks.tape (bank : AtBanks domain v w caller pc m program origin addr bytes workspace hdr xs) :
    BankTape domain v (bankStartRAM v m hdr.banks) program origin addr bytes hdr.routines [] 0 xs := by
  refine ⟨⟨bank.data.keep bankStartRAM.writes bank.bounds, ?_, fun _ h => by cases h⟩,
    by decide, read_store _ _ _ _ (by decide), by decide, bankStartRAM.input bank.bounds bank.input⟩
  unfold bankStartRAM
  iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact bank.cursors

theorem BankTape.read (tape : BankTape domain v m program origin addr bytes n ids used xs)
    (bounds : FieldBounds domain v origin program.length) (scratch : BankScratch v a m)
    (input : FieldReader v a origin program.length ys) :
    BankTape domain v a program origin addr bytes n ids used ys := by
  refine ⟨⟨tape.data.toBankState.keep scratch.writes bounds,
      (read_same _ _ ?_).trans tape.data.cursors, ?_⟩,
    tape.limit, (read_same _ _ ?_).trans tape.offset, tape.room, input⟩
  · intro k lo hi
    apply scratch <;> omega
  · intro j inside
    have := tape.limit
    exact (read_same _ _ (fun k lo hi => scratch k (by omega) (by omega) (by omega))).trans
      (tape.data.bank j inside)
  intro k lo hi
  apply scratch <;> omega

def filledRAM (v : Registers) (m : RAM) (i count raw : Nat) :=
  cursorFill v (maskedRAM v m raw) i count (raw / 4096)

theorem maskedRAM.scratch : BankScratch v (maskedRAM v m raw) m :=
  fun k _ code _ => store_outside _ _ _ _ k code

theorem filledRAM.writes (fits : count+raw/4096 ≤ 255) :
    BankWrites v (filledRAM v m i count raw) m :=
  maskedRAM.scratch.writes.trans (cursorFill.writes fits)

theorem filledRAM.keep (fits : count+raw/4096 ≤ 255) (k : Nat)
    (cursor : k < v 2+9776+count ∨ v 2+10031 ≤ k)
    (code : k < v 2+10560 ∨ v 2+10564 ≤ k) : filledRAM v m i count raw k = m k :=
  (cursorFill.keep k (by omega)).trans (store_outside _ _ _ _ _ code)

theorem filledRAM.fields (fits : count+raw/4096 ≤ 255)
    (cursors : readLE m 4 (v 2+9736) = count)
    (loaded : readLE m 4 (v 2+18392) = cap) :
    let a := filledRAM v m i count raw
    readLE a 4 (v 2+9736) = count ∧ readLE a 4 (v 2+10560) = raw%4096 ∧
      readLE (cursorRAM v a (count+raw/4096)) 4 (v 2+18392) = cap := by
  refine ⟨(read_same _ _ ?_).trans cursors, ?_, ?_⟩
  · intro k lo hi; apply filledRAM.keep fits <;> omega
  · refine (read_same _ _ (other := maskedRAM v m raw) ?_).trans
      (read_store _ _ _ _ (by change raw%4096 < 2^32; omega))
    intro k lo hi; apply cursorFill.keep; omega
  dsimp only [cursorRAM]
  rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact (read_same _ _ (fun k lo hi => filledRAM.keep fits k (by omega) (by omega))).trans loaded

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
