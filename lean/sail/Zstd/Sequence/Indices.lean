import Zstd.Sequence.Next

/-! The current indices survive the final sequence. Otherwise the
    three newly computed indices occupy the same slots. The bit
    spill and the repeat history are disjoint from these words. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {u : Registers} {m a z : RAM} {work p x y : Nat}
  {q : SequenceStart} {l o d e : Zstd.Entry}

structure Indices (a : RAM) (stack ll off ml : Nat) : Prop where
  length : readLE a 8 (stack+72) = ll
  offset : readLE a 8 (stack+80) = off
  matchLen : readLE a 8 (stack+64) = ml

def nextLL (q : SequenceStart) (l o : Zstd.Entry) (x y : Nat) :=
  if q.count = 1 then q.ll
  else l.base + Zstd.bitRead q.input (afterFields q o x y-l.bits) l.bits

def nextOff (q : SequenceStart) (l o d : Zstd.Entry) (x y : Nat) :=
  if q.count = 1 then q.off
  else o.base + Zstd.bitRead q.input (afterFields q o x y-(l.bits+d.bits+o.bits)) o.bits

def nextML (q : SequenceStart) (l o d : Zstd.Entry) (x y : Nat) :=
  if q.count = 1 then q.ml
  else d.base + Zstd.bitRead q.input (afterFields q o x y-(l.bits+d.bits)) d.bits

private theorem TransitionRow.index (row : TransitionRow domain a p e)
    (input : ByteArray) (pos : Nat) :
    e.base + Zstd.bitRead input pos e.bits < 2^64 := by
  have := (read_fits a 2 p)
  have : e.base < 2^16 := by rw [← row.base]; exact this
  have bits := Zstd.bitRead_bound input pos e.bits
  have cap : 2^e.bits ≤ 2^9 := Nat.pow_le_pow_right (by decide) row.small
  omega

private theorem transitionRAM.indices (a : RAM) (stack : Nat) {ll off ml : Nat}
    (lit : ll < 2^64) (ofs : off < 2^64) (mat : ml < 2^64) :
    Indices (transitionRAM a stack ll off ml) stack ll off ml := by
  have apart (z : RAM) (v : Nat) {i j : Nat} (sep : i+8 ≤ j ∨ j+8 ≤ i) :
      readLE (storeLE z 8 i v) 8 j = readLE z 8 j :=
    read_same _ _ (fun p lo hi => store_outside _ _ _ _ _ (by omega))
  unfold transitionRAM
  refine ⟨?_,read_store _ _ _ _ ofs,?_⟩
  · rw [apart _ _ (by omega),apart _ _ (by omega),read_store _ _ _ _ lit]
  rw [apart _ _ (by omega),read_store _ _ _ _ mat]

theorem StateSlots.commandIndices (st : StateSlots u work a q.input q.tables q.ll q.off q.ml)
    (region : Region domain u m work) (bounds : q.Bounds)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d)
    (lit : l.bits ≤ 9) (ofs : o.bits ≤ 9) (mat : d.bits ≤ 9) :
    Indices (commandRAM u a q l o d x y) (sp u) (nextLL q l o x y) (nextOff q l o d x y)
      (nextML q l o d x y) := by
  unfold commandRAM nextLL nextOff nextML
  split
  · exact ⟨st.lengthIndex,st.offsetIndex,st.matchIndex⟩
  obtain ⟨lr,orr,dr⟩ := st.transitionRows region bounds ll off ml lit ofs mat
  exact transitionRAM.indices a (sp u) (lr.index _ _) (orr.index _ _) (dr.index _ _)

theorem Indices.afterHistory {ll off ml left : Nat} (st : Indices a (sp u) ll off ml)
    (apart : sp u+88 ≤ u 10) (small : left < 2^64)
    (same : ∀ i, i < u 10+24 ∨ u 10+36 ≤ i → z i = storeLE a 8 (sp u+40) left i) :
    Indices z (sp u) ll off ml ∧ readLE z 8 (sp u+40) = left := by
  have words (p : Nat) (lo : sp u+64 ≤ p) (hi : p+8 ≤ sp u+88) :
      readLE z 8 p = readLE a 8 p := by
    apply read_same
    intro i x y
    rw [same _ (by omega),store_outside _ _ _ _ _ (by omega)]
  refine ⟨⟨(words _ (by omega) (by omega)).trans st.length,
    (words _ (by omega) (by omega)).trans st.offset,
    (words _ (by omega) (by omega)).trans st.matchLen⟩,?_⟩
  exact (read_same _ _ (fun i lo hi => same i (by omega))).trans (read_store _ _ _ _ small)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
