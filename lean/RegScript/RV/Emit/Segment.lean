import RegScript.RV.Emit.Latch
import RegScript.RV.Copy.Segment

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVCopyLiterals (NextState nextAvail nextMem Unwritten segmentRead startMem Appended Window
  group_fields)

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

theorem drive_segment {s r : Registers} {mem : RAM} {tree : Huffman} {input : ByteArray}
    {sp base work lit dst stream pending avail segment left bits k fuel : Nat} (old : ByteArray)
    (start : Ready r s sp lit dst pending avail)
    (record : lit+92 ≤ 2^64) (index : stream < 4) (more : 0 < pending) (live : 0 < avail)
    (needed : pending ≤ left) (bound : avail < 2^31) (total : left < 2^31)
    (width : segment < 2^31) (segmentAt : readLE mem 4 (lit+84) = segment)
    (separate : dst+min pending avail ≤ lit ∨ lit+92 ≤ dst)
    (streamAt : readLE mem 4 (lit+80) = stream) (leftAt : readLE mem 4 (lit+12) = left)
    (bitsAt : readLE mem 4 (lit+16*stream+24) = bits)
    (w : Window (startMem mem lit avail left (min pending avail)) tree input
      (lit+16*stream) base (r 10) work dst (min pending avail) bits)
    (budget : k+31+143*(min pending avail) ≤ fuel) :
    let count := min pending avail
    let next := nextAvail (avail-count) segment (left-count)
    ∃ j t after, k ≤ j ∧
      (∀ p, Unwritten lit stream dst count p → after p = mem p) ∧
      match segmentRead tree input bits old pending avail with
      | none => (execute rv code fuel 249 s).drive mem = (execute rv code j 360 t).drive after ∧
        Frame r sp t ∧ t 20 = 0
      | some (remaining, output) =>
        (execute rv code fuel 249 s).drive mem =
          (execute rv code j (if pending = count then 360 else 249) t).drive after ∧
        Ready r t sp lit (dst+count) (pending-count) next ∧
        readLE after 4 (lit+80) = (if avail-count = 0 then stream+1 else stream) ∧
        readLE after 4 (lit+84) = segment ∧ readLE after 4 (lit+88) = next ∧
        readLE after 4 (lit+12) = left-count ∧ readLE after 4 (lit+16*stream+24) = remaining ∧
        Appended old output after dst count := by
  intro count next
  obtain ⟨i, u, a, slack, frame, outside, result⟩ :=
    drive_body (k := k+17) (fuel := fuel) old start record index more live needed bound total
      streamAt leftAt bitsAt w (by omega)
  have intact (p : Nat) (away : Unwritten lit stream dst count p) : a p = mem p :=
    (outside p away.1).trans (startMem.outside p away.2.1 away.2.2.2)
  simp only [segmentRead]
  cases decode : grouped (prepareTable tree.runs) tree.log input bits old (min pending avail) with
  | none =>
    rw [decode] at result
    obtain ⟨t, failed, saved, zero⟩ := reject (i-2) frame
    rw [show i-2+2 = i by omega] at failed
    exact ⟨i-2, t, a, by omega, intact, result.trans (congrArg (fun x => Trace.drive x a) failed),
      saved, zero⟩
  | some pair =>
    obtain ⟨remaining, output⟩ := pair
    rw [decode] at result
    obtain ⟨ran, ready, pos, size, atEnd, appended⟩ := result
    obtain ⟨idx, seg, available, last, _⟩ := group_fields index bound total streamAt segmentAt
      separate (fun p dstAway bitsAway => outside p ⟨dstAway, bitsAway⟩) atEnd
    have state : NextState (Site.project .contiguous u) a lit stream pending count (avail-count)
        segment (left-count) remaining :=
      ⟨ready.ptr, pos, ready.count, size, record, index,
        Nat.min_le_left .., by omega, by omega, width, by omega, idx, seg, available, last, atEnd⟩
    by_cases ok : avail-min pending avail ≠ 0 ∨ remaining = 0
    · obtain ⟨j, t, fuel', run, avail', keep⟩ := drive_next (s := u) (i-13) state ok
      rw [show i-13+13 = i by omega] at run
      let after := nextMem a lit stream (avail-count) segment (left-count)
      have stable (p : Nat) (away : Unwritten lit stream dst count p) : after p = mem p :=
        (nextMem.outside p away.2.2.1 away.2.2.2).trans (intact p away)
      obtain ⟨cur, width', left', total', bits'⟩ := state.fields
      have short : nextAvail (avail-count) segment (left-count) < 2^31 := by
        unfold nextAvail
        split <;> omega
      obtain ⟨v, step, done⟩ := drive_latch (j-4) ready size (Nat.min_le_left ..)
        (by omega) avail' short keep
      rw [show j-4+4 = j by omega] at step
      simp only [if_pos ok]
      rw [step] at run
      refine ⟨j-4, v, after, by omega, stable, ran.trans run, done, cur, width', left', total',
        bits', appended.same ?_⟩
      intro p hp
      exact nextMem.outside _ (by omega) (by omega)
    · obtain ⟨t, run, keep⟩ := drive_leftover (s := u) (i-4) state (by omega) (by omega)
      obtain ⟨v, failed, saved, zero⟩ := reject (i-4-2) (frame.stream keep)
      rw [show i-4-2+2 = i-4 by omega] at failed
      rw [show i-4+4 = i by omega, failed] at run
      simp only [if_neg ok]
      exact ⟨i-4-2, v, a, by omega, intact, ran.trans run, saved, zero⟩

end RegScript.RVEmitLiterals
