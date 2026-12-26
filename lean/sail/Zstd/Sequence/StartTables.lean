import Zstd.Sequence.Start
import Zstd.Sequence.Tables

/-! Transfer the table parser's postcondition to the bitstream setup.
    The have_sequences flag and three local words are disjoint from
    the cursor, the unread input slice and all installed table rows. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {domain : Nat → Prop} {u v : Registers} {m z : RAM}
  {work i : Nat} {tables : ThreeTables} {tail : ByteArray} {table : Zstd.Table}

theorem TablesReady.startInput {setup : TableSetup u m}
    (ready : TablesReady u m work v z tables tail setup)
    (h : Region domain u m work) (bound : u 12 ≤ 131072) :
    StartInput domain u v z := by
  have := ready.cursor.bound
  have := h.input.range
  have := h.data
  have base : startBase u z = u 11+u 12-tail.size := ready.cursor.ptr
  have len : startSize u z = tail.size := ready.cursor.len
  refine ⟨h.input.toStack,ready.toFixed,ready.frame,h.frame,h.header,by omega,by omega,
    fun p lo hi => h.input.source p (by omega) (by omega),by omega,?_,?_,?_⟩
  · change readLE z 4 (tableLog u 0) ≤ 9
    rw [ready.ll.log]
    exact ready.ll.limit
  · change readLE z 4 (tableLog u 1) ≤ 9
    rw [ready.off.log]
    exact Nat.le_trans ready.off.limit (by decide)
  · change readLE z 4 (tableLog u 2) ≤ 9
    rw [ready.ml.log]
    exact ready.ml.limit

private theorem Installed.afterStart (row : Installed u work z i table)
    (h : Region domain u m work) (valid : i < 3) :
    Installed u work (startRAM u v z) i table := by
  have := h.input.top
  have := h.frame
  have := h.above
  apply row.congr
  · intro p lo hi
    unfold tableLog at lo hi
    exact startRAM.outside u v z p (by omega) (by omega) (by omega)
  intro p lo hi
  exact startRAM.outside u v z p (by omega) (by omega) (by omega)

private theorem Cursor.afterStart (cur : Cursor u z tail) (h : Region domain u m work) :
    Cursor u (startRAM u v z) tail := by
  have := h.input.top
  have := h.frame
  have := h.data
  have := cur.bound
  refine ⟨cur.bound,?_,?_,?_⟩
  · refine (read_same _ _ ?_).trans cur.ptr
    exact fun p lo hi => startRAM.outside u v z p (by omega) (by omega) (by omega)
  · refine (read_same _ _ ?_).trans cur.len
    exact fun p lo hi => startRAM.outside u v z p (by omega) (by omega) (by omega)
  intro j hi
  rw [startRAM.outside u v z _ (by omega) (by omega) (by omega), cur.bytes j hi]

theorem TablesReady.startTables {setup : TableSetup u m}
    (ready : TablesReady u m work v z tables tail setup)
    (h : Region domain u m work) :
    Cursor u (startRAM u v z) tail ∧
    Installed u work (startRAM u v z) 0 tables.ll ∧
    Installed u work (startRAM u v z) 1 tables.off ∧
    Installed u work (startRAM u v z) 2 tables.ml :=
  ⟨ready.cursor.afterStart h, ready.ll.afterStart h (by decide),
    ready.off.afterStart h (by decide), ready.ml.afterStart h (by decide)⟩

theorem TablesReady.startWidth_eq {setup : TableSetup u m}
    (ready : TablesReady u m work v z tables tail setup) :
    startWidth u z = tables.ll.log + tables.off.log + tables.ml.log := by
  rw [← ready.ll.log, ← ready.off.log, ← ready.ml.log]
  rfl

theorem TablesReady.startWire {setup : TableSetup u m}
    (ready : TablesReady u m work v z tables tail setup) :
    startExit u z = 825 ↔ Zstd.startBits tail = some (startLeft u z) ∧
      tables.ll.log + tables.off.log + tables.ml.log ≤ startLeft u z := by
  rw [← ready.startWidth_eq]
  refine startExit.wire tail ready.cursor.len ?_
  intro j valid
  rw [startBase,ready.cursor.ptr,ready.cursor.bytes j valid]

theorem TablesReady.startWords {setup : TableSetup u m}
    (ready : TablesReady u m work v z tables tail setup)
    (h : Region domain u m work) (live : startSize u z ≠ 0) :
    readLE (startRAM u v z) 8 (sp u+48) = work+3072 ∧
    readLE (startRAM u v z) 8 (sp u+56) = work+2048 ∧
    readLE (startRAM u v z) 8 (sp u+88) = startBase u z := by
  have := h.dest
  have bound : startBase u z < 256^8 := read_fits z 8 _
  rw [startRAM, if_neg live, startSpills, ready.matchPtr, ready.offsets]
  refine ⟨?_,?_,read_store _ _ _ _ bound⟩
  · refine (read_same _ _ ?_).trans (read_store (startFlag u z) 8 (sp u+48)
      (work+3072) (by omega))
    intro p lo hi
    rw [store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
  refine (read_same _ _ ?_).trans (read_store (storeLE (startFlag u z) 8 (sp u+48) (work+3072))
    8 (sp u+56) (work+2048) (by omega))
  intro p lo hi
  exact store_outside _ _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
