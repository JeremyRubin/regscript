import RegScript.RV.Copy.Coded
import RegScript.RV.Copy.Start
import RegScript.RV.Copy.Groups

namespace RegScript.RVCopyLiterals
open RV64 Zstd

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem Frame.keep {r s t : Registers} {sp : Nat} (frame : Frame r sp s)
    (stable : ∀ i, i = 2 ∨ fixed i → t i = s i) : Frame r sp t :=
  ⟨(stable 2 (.inl rfl)).trans frame.sp, fun i hi => (stable i (.inr hi)).trans (frame.same i hi)⟩

/-- The leading count stores precede all symbol writes. A bit overdraw
goes straight to the failure epilogue. A completed read still needs
the stream boundary check at word 141. -/
theorem drive_body {s r : Registers} {mem : RAM} {tree : Huffman} {input : ByteArray}
    {sp base f work lit dst stream pending avail left bits k fuel : Nat} (old : ByteArray)
    (start : Ready r s sp f lit dst pending avail)
    (record : lit+92 ≤ 2^64) (index : stream < 4) (more : 0 < pending) (live : 0 < avail)
    (needed : pending ≤ left) (bound : avail < 2^31) (total : left < 2^31)
    (streamAt : readLE mem 4 (lit+80) = stream) (leftAt : readLE mem 4 (lit+12) = left)
    (bitsAt : readLE mem 4 (lit+16*stream+24) = bits)
    (w : Window (startMem mem lit avail left (min pending avail)) tree input
      (lit+16*stream) base f work dst (min pending avail) bits)
    (budget : k+15+143*(min pending avail) ≤ fuel) :
    let count := min pending avail
    ∃ j t after, k ≤ j ∧
      (∀ p, Outside (lit+16*stream) dst count p →
        after p = startMem mem lit avail left count p) ∧
      match grouped (prepareTable tree.runs) tree.log input bits old count with
      | none => (execute rv code fuel 55 s).drive mem = (execute rv code j 154 t).drive after ∧
        Frame r sp t ∧ t 10 = 0
      | some (remaining, output) =>
        (execute rv code fuel 55 s).drive mem = (execute rv code j 141 t).drive after ∧
        Ready r t sp f lit (dst+count) pending 0 ∧ t 5 = lit+16*stream ∧ t 17 = count ∧
        readLE after 4 (lit+16*stream+24) = remaining ∧ Appended old output after dst count := by
  intro count
  obtain ⟨i, u, slack, begin', cursor, size, taken, loaded, same⟩ :=
    drive_start (execute rv code) (fuel-14) start.cursor.ptr start.cursor.count start.count record index
      (by omega) bound total (by omega) streamAt leftAt bitsAt
  rw [streamRegion_code, show fuel-14+14 = fuel by omega, if_neg (by omega)] at begin'
  rw [if_neg (by omega)] at loaded
  have atGroup : AtGroup u (lit+16*stream) f dst count bits :=
    ⟨cursor, size, loaded, (same 11 (by decide)).trans start.header,
      (same 12 (by decide)).trans start.out, (same 13 (by decide)).trans start.small,
      (same 14 (by decide)).trans start.bits, (same 15 (by decide)).trans start.offset,
      (same 16 (by decide)).trans start.width⟩
  obtain ⟨j, t, after, room, keep, outside, run⟩ :=
    drive_groups (execute rv code) (k := k+1) (fuel := i) old atGroup w (by omega) (by omega)
  rw [region_code] at run
  have frame : Frame r sp t := by
    apply start.cursor.frame.keep
    intro a safe
    unfold fixed at safe
    exact (keep a (by simp; omega)).trans (same a (by simp; omega))
  rw [begin']
  cases result : grouped (prepareTable tree.runs) tree.log input bits old count with
  | none =>
    rw [result] at run
    refine ⟨j-1, put t 10 0, after, by omega, outside, ?_, frame.write (by decide), rfl⟩
    have end' : execute rv code j 153 t = execute rv code (j-1) 154 (put t 10 0) := by
      have step := reject t (j-1)
      rwa [show j-1+1 = j by omega] at step
    rw [← end']
    exact run
  | some pair =>
    obtain ⟨remaining, output⟩ := pair
    rw [result] at run
    obtain ⟨ran, done, final, appended⟩ := run
    have stable (a : Nat) (ha : a = 8 ∨ a = 9 ∨ a = 10) : t a = s a :=
      (keep a (by simp; omega)).trans (same a (by simp; omega))
    refine ⟨j, t, after, by omega, outside, ran, ?_, done.pos,
      (keep 17 (by decide)).trans taken, final, appended⟩
    exact ⟨⟨frame, (stable 8 (by decide)).trans start.cursor.count,
      (stable 9 (by decide)).trans start.cursor.ptr⟩, done.pending,
      (stable 10 (by decide)).trans start.flag, done.frame, done.target, done.small,
      done.bits, done.offset, done.width⟩

end RegScript.RVCopyLiterals
