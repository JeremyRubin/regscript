import RegScript.RV.Load.Writes
import RegScript.RV.Load.ReuseParsed
import RegScript.RV.Load.SingleFields
import RegScript.RV.Emit.Source

namespace RegScript.RVReadLiterals
open RV64 Zstd
open RVCopyLiterals (TableMemory)
open RVEmitLiterals (StableSpan)

set_option maxRecDepth 16384
set_option maxHeartbeats 900000

/-- The existing frame and table must survive loader writes before the
emitter can use them. The two calls can have different stack frames. -/
structure ReuseArea (r : Registers) (f src n sp out base cap work : Nat) : Prop where
  emit : RVCopyLiterals.Layout sp (r 13) (r 10) work base cap
  frameStack : r 10+12 ≤ f ∨ f+640 ≤ r 10
  tableStack : work+9216 ≤ f ∨ f+640 ≤ work+5120
  frameReader : r 10+12 ≤ r 11 ∨ r 11+16 ≤ r 10
  tableReader : work+9216 ≤ r 11 ∨ r 11+16 ≤ work+5120
  frame : StableSpan sp out (r 10) 12
  table : StableSpan sp out (work+5120) 4096
  source : StableSpan sp out src n
  buffer : src+n ≤ base ∨ base+cap ≤ src

variable {r : Registers} {m after : RAM} {f src n sp out base cap work : Nat}
  {tree : Huffman} {ss : List LiteralSource.Segment} {tail : ByteArray}

theorem ReuseArea.prior (area : ReuseArea r f src n sp out base cap work)
    (table : TableMemory m tree (r 10) work) : FrameLog r m f tree.log := by
  have := area.frameStack
  have := area.frameReader
  have := area.emit.frameSafe
  exact ⟨area.emit.header, by omega, by omega, by omega, table.logAt⟩

theorem Reused.writes (result : Reused r m after f src n tree ss tail) :
    LoaderWrites r f m after := by
  obtain ⟨payload, count, bits, _, _, _, _, _, _, _, _, memory⟩ := result
  rw [memory]
  exact payload_writes (src := src) (n := n) 3 count payload.size fun _ h => single_outside h

theorem LoaderWrites.table (result : LoaderWrites r f m after)
    (area : ReuseArea r f src n sp out base cap work)
    (table : TableMemory m tree (r 10) work) : TableMemory after tree (r 10) work := by
  have frame (p : Nat) (lo : r 10 ≤ p) (hi : p < r 10+12) : after p = m p := by
    have := area.frameStack
    have := area.frameReader
    have := area.emit.frameSafe
    exact result p (by omega) (by omega) (by omega)
  refine ⟨table.filled, (read_same _ _ fun p _ _ => frame p (by omega) (by omega)).trans table.logAt,
    (read_same _ _ fun p _ _ => frame p (by omega) (by omega)).trans table.workAt,
    table.stored.same table.filled ?_⟩
  intro p lo hi
  have := area.tableStack
  have := area.tableReader
  have := area.emit.tableSafe
  exact result p (by omega) (by omega) (by omega)

end RegScript.RVReadLiterals
