import Zstd.Paged.LoopMemory

/-! Preserve the reverse cursor, all three index slots and their
    installed rows through a successful literal and match transfer. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Loop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

variable {domain : Nat → Prop} {o : Output} {s : Cpu} {u r b t : Registers}
  {initial base seed m a z : RAM} {work room count k pc : Nat} {p rest : Pending}
  {out made : Zstd.Bytes} {stream : Zstd.SeqStream} {recent : Zstd.Recent}
  {cmd : Zstd.Command} {state : Zstd.SeqState} {steps : List ZstdBounds.Sequence}

theorem Stable.fields {q : SequenceStart} (keep : Stable u work m a)
    (st : StateSlots u work m q.input q.tables q.ll q.off q.ml) :
    StateSlots u work a q.input q.tables q.ll q.off q.ml := by
  have row {i : Nat} {table : Zstd.Table} (old : Installed u work m i table) (ok : i < 3) :
      Installed u work a i table := by
    apply old.congr
    · intro p lo hi
      unfold tableLog at lo hi
      exact keep.frame p (by omega) (by omega)
    have offset := tableBounds ok
    have limit : 4 * 2^table.log ≤ Table.capacity i :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) old.limit)
    exact fun p lo hi => keep.table p (by omega) (by omega)
  have payload (i : Nat) (hi : i < q.input.size) :
      (a (u 11+u 12 - q.input.size + i)).toNat = Zstd.byteAt q.input i := by
    have := st.cursor.bound
    rw [keep.input _ (by omega) (by omega),st.cursor.bytes i hi]
  refine ⟨⟨st.cursor.bound,(read_same _ _ ?_).trans st.cursor.ptr,
    (read_same _ _ ?_).trans st.cursor.len,payload⟩,row st.ll (by decide),
    row st.off (by decide),row st.ml (by decide),(read_same _ _ ?_).trans st.matchPtr,
    (read_same _ _ ?_).trans st.offsets,(read_same _ _ ?_).trans st.base,
    (read_same _ _ ?_).trans st.recent,(read_same _ _ ?_).trans st.matchIndex,
    (read_same _ _ ?_).trans st.lengthIndex,(read_same _ _ ?_).trans st.offsetIndex⟩
  all_goals exact fun i lo hi => keep.stack i (by omega) (by omega) (by omega) (by omega)

theorem Stable.slots {q : SequenceStart} {n : Nat} (keep : Stable u work m a)
    (h : Space domain u work o initial pc) (st : Iter.Slots domain u work m q recent n)
    (stored : p.Stored domain (sp u) (u 10) work (u 11) (u 11+u 12) a) :
    Iter.Slots domain u work a q recent p.count := by
  have before := st.history
  refine ⟨keep.fields st.state,⟨before.fits,before.region,(read_same _ _ ?_).trans before.one,
    (read_same _ _ ?_).trans before.two,(read_same _ _ ?_).trans before.three,
    before.low,before.mid,before.high⟩,stored.count,⟨st.rom.mapped,?_⟩⟩
  · exact fun i lo hi => keep.frame i (by omega) (by omega)
  · exact fun i lo hi => keep.frame i (by omega) (by omega)
  · exact fun i lo hi => keep.frame i (by omega) (by omega)
  intro i hi
  have := h.region.below
  have := h.region.room
  rw [keep.below _ (by omega)]
  exact st.rom.bytes i hi

theorem Stable.spill {left : Nat} (keep : Stable u work m a)
    (read : readLE m 8 (sp u+40) = left) : readLE a 8 (sp u+40) = left :=
  (read_same _ _ (fun i l b => keep.stack i (by omega) (by omega)
    (by omega) (by omega))).trans read

theorem Stable.flag (keep : Stable u work a z) (h : Space domain u work o initial pc)
    (command : Iter.Kept u m a) (flag : readLE m 1 (u 10+36) = 1) :
    readLE z 1 (u 10+36) = 1 := by
  have := h.region.input.top
  have := h.region.frame
  refine (read_same _ _ ?_).trans flag
  exact fun i l b => (keep.frame i (by omega) (by omega)).trans
    (command i (by omega) (by omega) (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Loop
