import RegScript.RV.Emit.Coded
import RegScript.RV.Emit.Groups
import RegScript.RV.Copy.Start

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVCopyLiterals (Appended AtGroup Outside Window startMem)

set_option maxRecDepth 16384
set_option maxHeartbeats 750000

variable {r s : Registers} {sp lit dst pending avail : Nat}

private theorem begin_stream {m : RAM} {stream left bits : Nat}
    (k : Nat) (start : Ready r s sp lit dst pending avail)
    (record : lit+92 ≤ 2^64) (index : stream < 4)
    (more : 0 < avail) (needed : pending ≤ left) (bound : avail < 2^31) (total : left < 2^31)
    (streamAt : readLE m 4 (lit+80) = stream) (leftAt : readLE m 4 (lit+12) = left)
    (bitsAt : readLE m 4 (lit+16*stream+24) = bits) :
    let count := min pending avail
    ∃ j t, k ≤ j ∧ (execute rv code (k+14) 249 s).drive m =
        (execute rv code j 263 t).drive (startMem m lit avail left count) ∧
      AtGroup (Site.project .contiguous t) (lit+16*stream) (r 10) dst count bits ∧
      Frame r sp t ∧ t 8 = pending ∧ t 9 = lit ∧ t 15 = count := by
  intro count
  obtain ⟨j, t, ge, run, pos, size, taken, cursor, keep⟩ :=
    RVCopyLiterals.drive_start (Site.groupExit .contiguous) (s := Site.project .contiguous s)
      k start.ptr start.count start.available record index (by omega) bound total (by omega)
      streamAt leftAt bitsAt
  rw [streamRegion_emit, if_neg (by omega)] at run
  rw [if_neg (by omega)] at cursor
  simp only [Site.groupExit, Site.restore_project] at run
  have stable (i : Nat) (hi : i ∉ [5,6,15,16,17]) : Site.restore .contiguous t i = s i := by
    have mapped : ∀ a ∈ [5,6,7,17,28], Site.reg .contiguous a ∈ [5,6,15,16,17] := by decide +kernel
    have fixed : Site.inverse .contiguous i ∉ [5,6,7,17,28] := by
      intro bad
      exact hi (Site.reg_inverse .contiguous i ▸ mapped _ bad)
    rw [Site.restore, keep _ fixed, Site.project, Site.reg_inverse]
  refine ⟨j, Site.restore .contiguous t, ge, run, ?_, ?_, (stable 8 (by decide)).trans start.count,
    (stable 9 (by decide)).trans start.ptr, taken⟩
  · rw [Site.project_restore]
    exact ⟨pos, size, cursor, (keep 11 (by decide)).trans start.header,
      (keep 12 (by decide)).trans start.out, (keep 13 (by decide)).trans start.small,
      (keep 14 (by decide)).trans start.bits, (keep 15 (by decide)).trans start.offset,
      (keep 16 (by decide)).trans start.width⟩
  · refine ⟨(stable 2 (by decide)).trans start.frame.sp, ?_⟩
    intro i hi
    exact (stable _ (by unfold fixed at hi; simp; omega)).trans (start.frame.same i hi)

/-- Execute the debits and Huffman groups of a nonempty stream.
A successful read still needs the stream boundary check at word 335. -/
theorem drive_body {mem : RAM} {tree : Huffman} {input : ByteArray}
    {base work stream left bits k fuel : Nat} (old : ByteArray)
    (start : Ready r s sp lit dst pending avail)
    (record : lit+92 ≤ 2^64) (index : stream < 4) (more : 0 < pending) (live : 0 < avail)
    (needed : pending ≤ left) (bound : avail < 2^31) (total : left < 2^31)
    (streamAt : readLE mem 4 (lit+80) = stream) (leftAt : readLE mem 4 (lit+12) = left)
    (bitsAt : readLE mem 4 (lit+16*stream+24) = bits)
    (w : Window (startMem mem lit avail left (min pending avail)) tree input
      (lit+16*stream) base (r 10) work dst (min pending avail) bits)
    (budget : k+14+143*(min pending avail) ≤ fuel) :
    let count := min pending avail
    ∃ j t after, k ≤ j ∧ Frame r sp t ∧
      (∀ p, Outside (lit+16*stream) dst count p →
        after p = startMem mem lit avail left count p) ∧
      match grouped (prepareTable tree.runs) tree.log input bits old count with
      | none => (execute rv code fuel 249 s).drive mem = (execute rv code j 347 t).drive after
      | some (remaining, output) =>
        (execute rv code fuel 249 s).drive mem = (execute rv code j 335 t).drive after ∧
        Ready r t sp lit (dst+count) pending 0 ∧ t 16 = lit+16*stream ∧ t 15 = count ∧
        readLE after 4 (lit+16*stream+24) = remaining ∧ Appended old output after dst count := by
  intro count
  obtain ⟨i, u, slack, begin', group, frame, len, ptr, taken⟩ :=
    begin_stream (fuel-14) start record index live needed bound total streamAt leftAt bitsAt
  rw [show fuel-14+14 = fuel by omega] at begin'
  obtain ⟨j, t, after, room, keep, outside, run⟩ :=
    drive_groups false (k := k) (fuel := i) old group w (by omega) (by omega)
  have saved : Frame r sp t := by
    refine ⟨(keep 2 (by decide)).trans frame.sp, ?_⟩
    intro p hp
    exact (keep _ (by simp [groupWrites]; unfold fixed at hp; omega)).trans (frame.same p hp)
  refine ⟨j, t, after, room, saved, outside, ?_⟩
  rw [begin']
  cases result : grouped (prepareTable tree.runs) tree.log input bits old count with
  | none =>
    rw [result] at run
    exact run
  | some value =>
    obtain ⟨remaining, output⟩ := value
    rw [result] at run
    obtain ⟨eq, final, atEnd, written⟩ := run
    exact ⟨eq, ⟨saved, (keep 8 (by decide)).trans len, (keep 9 (by decide)).trans ptr,
      final.frame, final.target, final.small, final.bits, final.offset, final.width,
      final.pending, fun empty => (Nat.ne_of_gt more empty).elim⟩, final.pos, (keep 15 (by decide)).trans taken, atEnd, written⟩

end RegScript.RVEmitLiterals
