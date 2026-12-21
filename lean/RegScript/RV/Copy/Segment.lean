import RegScript.RV.Copy.Body
import RegScript.RV.Copy.Record

namespace RegScript.RVCopyLiterals
open RV64 Zstd

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

/-- A completed group may leave unused bits only if the caller will
request more bytes from this same stream. -/
def segmentRead (tree : Huffman) (input : ByteArray) (bits : Nat) (old : ByteArray)
    (pending avail : Nat) : Option (Nat × ByteArray) :=
  let count := min pending avail
  match grouped (prepareTable tree.runs) tree.log input bits old count with
  | none => none
  | some (remaining, output) =>
    if avail-count ≠ 0 ∨ remaining = 0 then some (remaining, output) else none

/-- Only the destination, remaining length, current bit cursor, stream
index and availability may change. Later cursors are still readable. -/
def Unwritten (lit stream dst count p : Nat) : Prop :=
  Outside (lit+16*stream) dst count p ∧ (p < lit+12 ∨ lit+16 ≤ p) ∧
    (p < lit+80 ∨ lit+84 ≤ p) ∧ (p < lit+88 ∨ lit+92 ≤ p)

theorem drive_segment {s r : Registers} {mem : RAM} {tree : Huffman} {input : ByteArray}
    {sp base f work lit dst stream pending avail segment left bits k fuel : Nat} (old : ByteArray)
    (start : Ready r s sp f lit dst pending avail)
    (record : lit+92 ≤ 2^64) (index : stream < 4) (more : 0 < pending) (live : 0 < avail)
    (needed : pending ≤ left) (bound : avail < 2^31) (total : left < 2^31)
    (width : segment < 2^31) (segmentAt : readLE mem 4 (lit+84) = segment)
    (separate : dst+min pending avail ≤ lit ∨ lit+92 ≤ dst)
    (streamAt : readLE mem 4 (lit+80) = stream) (leftAt : readLE mem 4 (lit+12) = left)
    (bitsAt : readLE mem 4 (lit+16*stream+24) = bits)
    (w : Window (startMem mem lit avail left (min pending avail)) tree input
      (lit+16*stream) base f work dst (min pending avail) bits)
    (budget : k+31+143*(min pending avail) ≤ fuel) :
    let count := min pending avail
    let next := nextAvail (avail-count) segment (left-count)
    ∃ j t after, k ≤ j ∧
      (∀ p, Unwritten lit stream dst count p → after p = mem p) ∧
      match segmentRead tree input bits old pending avail with
      | none => (execute rv code fuel 55 s).drive mem = (execute rv code j 154 t).drive after ∧
        Frame r sp t ∧ t 10 = 0
      | some (remaining, output) =>
        (execute rv code fuel 55 s).drive mem =
          (execute rv code j (if pending = count then 154 else 55) t).drive after ∧
        Ready r t sp f lit (dst+count) (pending-count) next ∧
        readLE after 4 (lit+80) = (if avail-count = 0 then stream+1 else stream) ∧
        readLE after 4 (lit+84) = segment ∧ readLE after 4 (lit+88) = next ∧
        readLE after 4 (lit+12) = left-count ∧ readLE after 4 (lit+16*stream+24) = remaining ∧
        Appended old output after dst count := by
  intro count next
  obtain ⟨i, u, a, slack, outside, result⟩ :=
    drive_body (k := k+16) (fuel := fuel) old start record index more live needed bound total
      streamAt leftAt bitsAt w (by omega)
  have intact (p : Nat) (away : Unwritten lit stream dst count p) : a p = mem p :=
    (outside p away.1).trans (startMem.outside p away.2.1 away.2.2.2)
  simp only [segmentRead]
  cases decode : grouped (prepareTable tree.runs) tree.log input bits old (min pending avail) with
  | none =>
    rw [decode] at result
    exact ⟨i, u, a, by omega, intact, result⟩
  | some pair =>
    obtain ⟨remaining, output⟩ := pair
    rw [decode] at result
    obtain ⟨ran, ready, pos, size, atEnd, appended⟩ := result
    obtain ⟨idx, seg, available, last, _⟩ := group_fields index bound total streamAt segmentAt
      separate (fun p dstAway bitsAway => outside p ⟨dstAway, bitsAway⟩) atEnd
    have state : NextState u a lit stream pending count (avail-count) segment (left-count) remaining :=
      ⟨ready.cursor.ptr, pos, ready.cursor.count, size, record, index,
        Nat.min_le_left .., by omega, by omega, width, by omega, idx, seg, available, last, atEnd⟩
    by_cases ok : avail-min pending avail ≠ 0 ∨ remaining = 0
    · obtain ⟨j, t, fuel', run, request, avail', flag, keep⟩ := drive_next (i-16) state ok
      rw [show i-16+16 = i by omega] at run
      let after := nextMem a lit stream (avail-count) segment (left-count)
      have stable (p : Nat) (away : Unwritten lit stream dst count p) : after p = mem p :=
        (nextMem.outside p away.2.2.1 away.2.2.2).trans (intact p away)
      obtain ⟨cur, width', left', total', bits'⟩ := state.fields
      simp only [if_pos ok]
      refine ⟨j, t, after, by omega, stable, ran.trans run, ?_, cur, width', left', total',
        bits', appended.same ?_⟩
      · refine ⟨⟨?_, request, (keep 9 (by decide)).trans ready.cursor.ptr⟩, avail',
          flag.trans ready.flag, (keep 11 (by decide)).trans ready.header,
          (keep 12 (by decide)).trans ready.out,
          (keep 13 (by decide)).trans ready.small, (keep 14 (by decide)).trans ready.bits,
          (keep 15 (by decide)).trans ready.offset, (keep 16 (by decide)).trans ready.width⟩
        apply ready.cursor.frame.keep
        intro p hp
        unfold fixed at hp
        exact keep p (by simp; omega)
      · intro p hp
        exact nextMem.outside _ (by omega) (by omega)
    · obtain ⟨t, run, flag, keep⟩ := drive_leftover (i-5) state (by omega) (by omega)
      rw [show i-5+5 = i by omega] at run
      simp only [if_neg ok]
      refine ⟨i-5, t, a, by omega, intact, ran.trans run, ?_, flag⟩
      apply ready.cursor.frame.keep
      intro p hp
      unfold fixed at hp
      exact keep p (by simp; omega)

end RegScript.RVCopyLiterals
