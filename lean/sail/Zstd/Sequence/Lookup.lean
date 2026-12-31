import Zstd.Sequence.Initial
import Zstd.Sequence.Stores
import Zstd.Sequence.Offset

/-! The first table dereference in the loop uses the offset index.
    In particular the check for a symbol greater than 17 runs before
    the next bitstream load. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t v : Registers} {m a z : RAM}
  {q : SequenceStart} {room work fuel : Nat}

theorem TablesReady.initialSlots {setup : TableSetup u m}
    (ready : TablesReady u m work t z q.tables q.input setup)
    (region : Region domain u m work) (ok : startExit u z = 825) (bounds : q.Bounds) :
    StateSlots u work (loopRAM u t z q) q.input q.tables q.ll q.off q.ml :=
  ready.slots region ok
    (Nat.lt_of_lt_of_le bounds.lengths (Nat.pow_le_pow_right (by decide)
      (Nat.le_trans ready.ll.limit (by decide))))
    (Nat.lt_of_lt_of_le bounds.offsets (Nat.pow_le_pow_right (by decide)
      (Nat.le_trans ready.off.limit (by decide))))
    (Nat.lt_of_lt_of_le bounds.matchLengths (Nat.pow_le_pow_right (by decide)
      (Nat.le_trans ready.ml.limit (by decide))))

theorem LoopRegs.offset (regs : LoopRegs u v work room q)
    (region : Region domain u m work)
    (slots : StateSlots u work a q.input q.tables q.ll q.off q.ml) (bounds : q.Bounds)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+958) v a) :
    ∃ e r, q.tables.off.entries[q.off]? = some e ∧ r 10 = e.symbol ∧
      r 12 = work+2048+4*q.off ∧ (∀ i, i ∉ [10,11,12] → r i = v i) ∧
      Link.AtPC text domain s (fuel+8) (if 17 < e.symbol then ZstdPC.block+502 else ZstdPC.block+966) r a := by
  have := region.input.top
  have := region.input.fits 2
  have := region.dest
  have := regs.stack
  have small : q.off < 256 :=
    Nat.lt_of_lt_of_le bounds.offsets (Nat.pow_le_pow_right (by decide) slots.off.limit)
  have valid : q.off < q.tables.off.entries.size := by
    rw [slots.off.rows.1]
    exact bounds.offsets
  have row := getElem?_pos q.tables.off.entries q.off valid
  have sym : readLE a 1 (work+2048+4*q.off+2) = q.tables.off.entries[q.off].symbol :=
    (slots.off.rows.2 _ _ row).2.1
  obtain ⟨r,val,_,ptr,same,done⟩ := zstdOffsetGuard hit (by omega)
    (fun i lo hi => region.input.mapped i (by omega) (by omega))
    (by rw [regs.stack]; exact slots.offsetIndex)
    (fun i lo hi => region.input.mapped i (by omega) (by omega))
    (by rw [regs.stack]; exact slots.offsets) small (by omega : work+3072 < 2^64)
    (fun i lo hi => region.table i (by omega) (by omega))
  rw [val,sym] at done
  exact ⟨_,r,row,val.trans sym,ptr,same,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
