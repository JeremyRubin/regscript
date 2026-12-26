import Zstd.Sequence.StatesRun
import Zstd.Sequence.StartTables

/-! The four stores before the sequence loop install the recent-offset
    pointer and the three initial state indices. The cursor, table rows,
    table pointers and bitstream base retain their earlier values. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 200000

structure StateSlots (u : Registers) (work : Nat) (m : RAM) (input : ByteArray)
    (tables : ThreeTables) (l o mlIndex : Nat) : Prop where
  cursor : Cursor u m input
  ll : Installed u work m 0 tables.ll
  off : Installed u work m 1 tables.off
  ml : Installed u work m 2 tables.ml
  matchPtr : readLE m 8 (sp u+48) = work+3072
  offsets : readLE m 8 (sp u+56) = work+2048
  base : readLE m 8 (sp u+88) = u 11 + u 12 - input.size
  recent : readLE m 8 (sp u+16) = u 10+24
  matchIndex : readLE m 8 (sp u+64) = mlIndex
  lengthIndex : readLE m 8 (sp u+72) = l
  offsetIndex : readLE m 8 (sp u+80) = o

theorem statesRAM.outside (m : RAM) (stack recent l o ml i : Nat)
    (ptr : i < stack+16 ∨ stack+24 ≤ i) (indices : i < stack+64 ∨ stack+88 ≤ i) :
    statesRAM m stack recent l o ml i = m i := by
  unfold statesRAM
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

variable {domain : Nat → Prop} {u t : Registers} {m a z : RAM}
  {work i l o ml recent : Nat} {tables : ThreeTables} {input : ByteArray} {table : Zstd.Table}

private theorem readOtherWord {p q : Nat} (m : RAM) (x : Nat) (apart : p+8 ≤ q ∨ q+8 ≤ p) :
    readLE (storeLE m 8 q x) 8 p = readLE m 8 p :=
  read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))

private theorem statesRAM.words (m : RAM) (stack : Nat) (ptr : recent < 2^64)
    (lowL : l < 2^64) (lowO : o < 2^64) (lowM : ml < 2^64) :
    let z := statesRAM m stack recent l o ml
    readLE z 8 (stack+16) = recent ∧ readLE z 8 (stack+64) = ml ∧
    readLE z 8 (stack+72) = l ∧ readLE z 8 (stack+80) = o := by
  dsimp only [statesRAM]
  refine ⟨?_,read_store _ _ _ _ lowM,?_,?_⟩
  · rw [readOtherWord _ _ (by omega),readOtherWord _ _ (by omega),
      readOtherWord _ _ (by omega),read_store _ _ _ _ ptr]
  · rw [readOtherWord _ _ (by omega),readOtherWord _ _ (by omega),read_store _ _ _ _ lowL]
  rw [readOtherWord _ _ (by omega),read_store _ _ _ _ lowO]

private theorem statesRAM.keep (m : RAM) (stack recent l o ml : Nat) {p : Nat}
    (lo : stack+24 ≤ p) (apart : p+8 ≤ stack+64 ∨ stack+88 ≤ p) :
    readLE (statesRAM m stack recent l o ml) 8 p = readLE m 8 p :=
  read_same _ _ (fun i low high => statesRAM.outside m stack recent l o ml i (by omega) (by omega))

private theorem Cursor.afterStates (cur : Cursor u a input) (h : Region domain u m work) :
    Cursor u (statesRAM a (sp u) recent l o ml) input := by
  have := h.input.top
  have := h.frame
  have := h.data
  have := cur.bound
  refine ⟨cur.bound,?_,?_,?_⟩
  · rw [statesRAM.keep _ _ _ _ _ _ (by omega) (by omega), cur.ptr]
  · rw [statesRAM.keep _ _ _ _ _ _ (by omega) (by omega), cur.len]
  intro j hi
  rw [statesRAM.outside _ _ _ _ _ _ _ (by omega) (by omega), cur.bytes j hi]

private theorem Installed.afterStates (row : Installed u work a i table) (h : Region domain u m work) :
    Installed u work (statesRAM a (sp u) recent l o ml) i table := by
  have := h.input.top
  have := h.frame
  have := h.above
  apply row.congr
  · intro p lo hi
    unfold tableLog at lo
    exact statesRAM.outside _ _ _ _ _ _ _ (by omega) (by omega)
  intro p lo hi
  exact statesRAM.outside _ _ _ _ _ _ _ (by omega) (by omega)

theorem TablesReady.slots {setup : TableSetup u m}
    (ready : TablesReady u m work t z tables input setup)
    (region : Region domain u m work) (ok : startExit u z = 825)
    (lowL : l < 2^64) (lowO : o < 2^64) (lowM : ml < 2^64) :
    StateSlots u work (statesRAM (startRAM u t z) (sp u) (u 10+24) l o ml) input tables l o ml := by
  have live : startSize u z ≠ 0 := by
    intro empty
    have fail : startExit u z = 502 := if_pos (Or.inl empty)
    exact (by decide : 502 ≠ 825) (fail.symm.trans ok)
  have ptr : u 10+24 < 2^64 := by
    have := region.above
    have := region.dest
    omega
  obtain ⟨cur,ll,off,matchesTable⟩ := ready.startTables region
  obtain ⟨matchPtr,offsets,base⟩ := ready.startWords region live
  obtain ⟨recentWord,matchIndex,lengthIndex,offsetIndex⟩ :=
    statesRAM.words (startRAM u t z) (sp u) ptr lowL lowO lowM
  refine ⟨cur.afterStates region,ll.afterStates region,off.afterStates region,
    matchesTable.afterStates region,?_,?_,?_,recentWord,matchIndex,lengthIndex,offsetIndex⟩
  · rw [statesRAM.keep _ _ _ _ _ _ (by omega) (by omega), matchPtr]
  · rw [statesRAM.keep _ _ _ _ _ _ (by omega) (by omega), offsets]
  rw [statesRAM.keep _ _ _ _ _ _ (by omega) (by omega), base, startBase, ready.cursor.ptr]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
