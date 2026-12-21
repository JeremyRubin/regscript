import RegScript.RV.Emit.PagedStart
import RegScript.RV.Emit.Groups

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVCopyLiterals (Appended Outside Window startMem)

set_option maxRecDepth 16384
set_option maxHeartbeats 750000

/-- At word 98 the original piece length and the pending portion of it
occupy different registers. Only the pending portion shrinks per stream. -/
structure PagedReady (r s : Registers) (sp out lit remaining n dst pending avail : Nat) : Prop where
  loop : Loop r sp out lit remaining s
  piece : s 20 = n
  target : s 10 = dst
  request : s 11 = pending
  available : s 14 = avail

variable {r s : Registers} {sp out lit remaining n dst pending avail : Nat}

/-- Debit the segment and read its symbols. Overdraw reaches the shared
failure branch. On success the next instruction reloads the segment
balance for the stream boundary check. -/
theorem drive_paged_body {mem : RAM} {tree : Huffman} {input : ByteArray}
    {base work stream left bits k fuel : Nat} (old : ByteArray)
    (start : PagedReady r s sp out lit remaining n dst pending avail)
    (record : lit+92 ≤ 2^64) (index : stream < 4) (more : 0 < pending) (live : 0 < avail)
    (needed : pending ≤ left) (bound : avail < 2^31) (total : left < 2^31)
    (streamAt : readLE mem 4 (lit+80) = stream) (leftAt : readLE mem 4 (lit+12) = left)
    (bitsAt : readLE mem 4 (lit+16*stream+24) = bits)
    (w : Window (startMem mem lit avail left (min pending avail)) tree input
      (lit+16*stream) base (r 10) work dst (min pending avail) bits)
    (budget : k+14+143*(min pending avail) ≤ fuel) :
    let count := min pending avail
    ∃ j t after, k ≤ j ∧ Loop r sp out lit remaining t ∧ t 20 = n ∧
      (∀ p, Outside (lit+16*stream) dst count p →
        after p = startMem mem lit avail left count p) ∧
      match grouped (prepareTable tree.runs) tree.log input bits old count with
      | none => (execute rv code fuel 98 s).drive mem = (execute rv code j 347 t).drive after
      | some (rest, output) =>
        (execute rv code fuel 98 s).drive mem = (execute rv code j 184 t).drive after ∧
        t 10 = dst+count ∧ t 11 = pending ∧ t 13 = lit+16*stream ∧ t 12 = count ∧
        readLE after 4 (lit+16*stream+24) = rest ∧ Appended old output after dst count := by
  intro count
  obtain ⟨i, u, slack, begin', loop, piece, request, taken, group⟩ :=
    drive_paged_start (fuel-14) start.loop start.piece start.target start.request start.available
      record index more live needed bound total streamAt leftAt bitsAt
  rw [show fuel-14+14 = fuel by omega] at begin'
  obtain ⟨j, t, after, room, keep, outside, run⟩ :=
    drive_groups true (k := k) (fuel := i) old group w (by omega) (by omega)
  have saved : Loop r sp out lit remaining t := by
    apply loop.host
    intro p _ fixed
    exact keep p (by simp [groupWrites]; simp [volatile] at fixed; omega)
  refine ⟨j, t, after, room, saved, (keep 20 (by decide)).trans piece, outside, ?_⟩
  rw [begin']
  cases result : grouped (prepareTable tree.runs) tree.log input bits old count with
  | none =>
    rw [result] at run
    exact run
  | some value =>
    obtain ⟨rest, output⟩ := value
    rw [result] at run
    obtain ⟨eq, final, atEnd, written⟩ := run
    exact ⟨eq, final.target, (keep 11 (by decide)).trans request, final.pos,
      (keep 12 (by decide)).trans taken, atEnd, written⟩

private theorem paged_latch_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 96 s =
      let pending := a.subWord (s 11) (s 12)
      let t := put s 11 pending
      if pending = 0 then execute a code k 206 t else execute a code k 98 t := by rfl

/-- Finishing the entire piece transfers to output advancement. Otherwise
the next stream resumes at word 98 with the same piece length. -/
theorem drive_paged_latch {count : Nat} (k : Nat)
    (start : PagedReady r s sp out lit remaining n dst pending avail)
    (taken : s 12 = count) (fits : count ≤ pending) (small : pending < 2^31) :
    ∃ t, execute rv code (k+2) 96 s = execute rv code k (if pending = count then 206 else 98) t ∧
      PagedReady r t sp out lit remaining n dst (pending-count) avail := by
  have sub : rv.subWord pending count = pending-count := by
    change subw pending count = _
    rw [subw, sx, if_pos (by omega)]
    omega
  refine ⟨put s 11 (pending-count), ?_, start.loop.scratch (by decide),
    start.piece, start.target, rfl, start.available⟩
  rw [paged_latch_step, start.request, taken, sub]
  dsimp only
  by_cases done : pending = count
  · rw [if_pos done, if_pos (by omega)]
  · rw [if_neg done, if_neg (by omega)]

end RegScript.RVEmitLiterals
