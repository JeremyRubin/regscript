import RegScript.RV.Copy.Cursors

namespace RegScript.RVCopyLiterals
open RV64 Zstd

/-- The machine's current record describes the exact remaining sources
of the reference decoder. The same destination allocation may receive
another request starting at the new output pointer. -/
def Remainder (m : RAM) (tree : Huffman) (sp lit dst capacity segment left : Nat)
    (rest : List LiteralSource.Segment) : Prop :=
  ∃ ls stream avail, rest = ls.map (Lane.literal tree) ∧
    Cursors m sp lit dst capacity segment stream left avail ls ∧
    readLE m 4 (lit+80) = stream ∧ readLE m 4 (lit+84) = segment ∧
    readLE m 4 (lit+88) = avail

/-- A page transition may change the destination allocation. Keep the
physical source of every surviving lane, including a partial head, so
its separation from the next output page follows from the original lanes. -/
def LiveSuffix (m : RAM) (tree : Huffman) (sp lit dst capacity segment left : Nat)
    (ls : List Lane) (rest : List LiteralSource.Segment) : Prop :=
  ∃ ls' stream avail, rest = ls'.map (Lane.literal tree) ∧
    Cursors m sp lit dst capacity segment stream left avail ls' ∧
    readLE m 4 (lit+80) = stream ∧ readLE m 4 (lit+84) = segment ∧
    readLE m 4 (lit+88) = avail ∧
    ∀ l' ∈ ls', ∃ l ∈ ls, l'.base = l.base ∧ l'.input = l.input

variable {m after : RAM} {tree : Huffman} {sp lit f work dst capacity n i left segment bits : Nat}
  {l : Lane} {ls : List Lane}

theorem LiveSuffix.remainder {rest : List LiteralSource.Segment}
    (h : LiveSuffix m tree sp lit dst capacity segment left ls rest) :
    Remainder m tree sp lit dst capacity segment left rest := by
  obtain ⟨lanes, stream, avail, eq, cursors, atStream, seg, count, _⟩ := h
  exact ⟨lanes, stream, avail, eq, cursors, atStream, seg, count⟩

theorem LiveSuffix.cons {rest : List LiteralSource.Segment}
    (h : LiveSuffix m tree sp lit dst capacity segment left ls rest) (head : Lane) :
    LiveSuffix m tree sp lit dst capacity segment left (head :: ls) rest := by
  obtain ⟨lanes, stream, avail, eq, cursors, atStream, seg, count, source⟩ := h
  refine ⟨lanes, stream, avail, eq, cursors, atStream, seg, count, ?_⟩
  intro l' live
  obtain ⟨old, member, same⟩ := source l' live
  exact ⟨old, .tail _ member, same⟩

theorem Layout.take (layout : Layout sp lit f work dst capacity) (fits : n ≤ capacity) :
    Layout sp lit f work dst n := by
  obtain ⟨rec', h, t, room, sep, stack, out, fa, ta, fs, ts, fh, th⟩ := layout
  exact ⟨rec', h, t, by omega, by omega, stack, by omega, by omega, by omega, fs, ts, fh, th⟩

theorem LaneAt.take (lane : LaneAt m sp lit dst capacity i l) (fits : n ≤ capacity) :
    LaneAt m sp lit dst n i l :=
  { lane with away := by have := lane.away; omega }

/-- The tail's compressed bytes and bit cursors survive even on a
partial read. The next call can use all remaining destination space. -/
theorem Cursors.tail_after {remaining avail : Nat}
    (tail : Cursors m sp lit dst capacity segment (i+1) remaining avail ls)
    (layout : Layout sp lit f work dst capacity) (idx : i < 4) (fits : n ≤ capacity)
    (intact : ∀ p, Unwritten lit i dst n p → after p = m p) :
    Cursors after sp lit (dst+n) (capacity-n) segment (i+1) remaining avail ls := by
  have sep := layout.separate
  apply tail.advance n fits
  · intro p hp
    obtain ⟨_, rec', out⟩ := hp
    exact segment_outside idx fits intact p out (by omega)
  · intro p lo hi
    exact intact p (by unfold Unwritten Outside; omega)

/-- A partial read changes the current bit count and availability.
On an exact boundary the next stream becomes the head. -/
theorem remainder_after (layout : Layout sp lit f work dst capacity)
    (lane : LaneAt m sp lit dst capacity i l) (bound : l.avail ≤ left)
    (tail : Cursors m sp lit dst capacity segment (i+1) (left-l.avail)
      (min segment (left-l.avail)) ls)
    (fits : n ≤ capacity) (stop : n ≤ l.avail) (debit : bits ≤ l.bits)
    (intact : ∀ p, Unwritten lit i dst n p → after p = m p)
    (idx : readLE after 4 (lit+80) = if l.avail-n = 0 then i+1 else i)
    (seg : readLE after 4 (lit+84) = segment)
    (avail : readLE after 4 (lit+88) = nextAvail (l.avail-n) segment (left-n))
    (bitCount : readLE after 4 (lit+16*i+24) = bits) :
    LiveSuffix after tree sp lit (dst+n) (capacity-n) segment (left-n) (l :: ls)
      ((if l.avail-n = 0 then ls else l.drop n bits :: ls).map (Lane.literal tree)) := by
  have index := lane.index
  have next := tail.tail_after layout index fits intact
  by_cases done : l.avail-n = 0
  · have eq : n = l.avail := by omega
    rw [if_pos done] at idx ⊢
    rw [nextAvail, if_pos done, eq] at avail
    rw [eq] at next ⊢
    exact ⟨ls, i+1, _, rfl, next, idx, seg, avail,
      fun a ha => ⟨a, .tail _ ha, rfl, rfl⟩⟩
  rw [if_neg done] at idx ⊢
  rw [nextAvail, if_neg done] at avail
  have away := lane.away
  have safe := lane.safe
  have sep := layout.separate
  have same (p : Nat) (lo : l.base ≤ p) (hi : p < l.base+l.input.size) : after p = m p :=
    segment_outside index fits intact p (by omega) (by omega)
  have active : LaneAt after sp lit (dst+n) (capacity-n) i (l.drop n bits) := by
    refine ⟨index, by change 0 < l.avail-n; omega, lane.buffer, Nat.le_trans debit lane.backed,
      Nat.lt_of_le_of_lt debit lane.fits, ?_, lane.safe, lane.stack, ?_, bitCount, ?_⟩
    · unfold Lane.drop
      dsimp only
      omega
    · refine Eq.trans (read_same _ _ ?_) lane.address
      intro p lo hi
      exact intact p (by unfold Unwritten Outside; omega)
    · intro j hj
      change j < l.input.size at hj
      exact (congrArg UInt8.toNat (same (l.base+j) (by omega) (by omega))).trans (lane.data j hj)
  refine ⟨l.drop n bits :: ls, i, l.avail-n, rfl, .cons active ?_ ?_, idx, seg, avail, ?_⟩
  · change l.avail-n ≤ left-n
    omega
  · rw [show left-n-(l.drop n bits).avail = left-l.avail by
          change left-n-(l.avail-n) = _
          omega]
    exact next
  · intro a member
    rcases List.mem_cons.mp member with rfl | h
    · exact ⟨l, .head _, rfl, rfl⟩
    · exact ⟨a, .tail _ h, rfl, rfl⟩

end RegScript.RVCopyLiterals
