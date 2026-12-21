import RegScript.RV.Match.Live
import RegScript.RV.Match.Fragment

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd
open ZstdMatch (pieceLength)

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def liveEvents (r : Registers) (f out base start pos dist last : Nat) (tape : ByteArray)
    (after : RAM) :=
  checkedEvents r f out base start pos dist tape after (fragmentEvents out base last pos dist)

/-- Continue after the owner comparison at word 97. The copy request
uses the remaining length for this iteration of the loop. -/
theorem prepare_copy {r s : Registers} (k : Nat) {n out base f pos dist last len : Nat}
    {body physical h} {finish : Trace → Prop}
    (ok : admit body physical = some h) (present : pos < h.size)
    (record : out+184 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (table : last + 2*((pos-dist)/2048) + 2 ≤ 2^64) (fits : len < 2^64)
    (fuel : k+19 ≤ n)
    (a : Ready s out base pos dist len (pageSlot wordRead (schedule h) (pos/2048))
      (pageSlot wordRead (schedule h) ((pos-dist)/2048)))
    (frame : CopyFrame r f out len s)
    (next : ∀ m (t : Registers), k ≤ m →
      t 8 = pieceLength pos dist len → t 9 = dist →
      t 20 = RVDestination.address (schedule h) base pos →
      t 21 = RVDestination.address (schedule h) base (pos-dist) →
      CopyFrame r f out len t →
      (execute rv code m 116 t).reaches [] finish) :
    (execute rv code n 97 s).reaches (fragmentEvents out base last pos dist) finish := by
  have small := Nat.lt_of_lt_of_le present (prefix_bounds ok).2.1
  have dst := RVDestination.address_bound (tape := schedule h) present room
  have src := RVDestination.address_bound (tape := schedule h)
    (Nat.lt_of_le_of_lt (Nat.sub_le pos dist) present) room
  rw [RVDestination.address, Physical.address, ← Nat.add_assoc] at dst src
  obtain ⟨j, rfl⟩ : ∃ j, n = j+19 := ⟨n-19, by omega⟩
  rw [← List.append_nil (fragmentEvents ..)]
  refine fragment (s := s) (k := j) (rest := []) (finish := finish) record small
    fits table (pageSlot_bound _ _) dst src a.cursor a.current a.value a.page
    a.slot a.output a.low a.length a.size ?_
  intro m t enough kept len dest source distance output flag
  refine next m t (by omega) len (distance.trans a.offset) (dest.trans (Nat.add_assoc ..))
    (source.trans (Nat.add_assoc ..)) (frame.keep ?_)
  intro i stable
  by_cases o : i = 18
  · subst i
    exact output.trans frame.output.symm
  by_cases b : i = 19
  · subst i
    exact flag
  exact kept i (by unfold carried at stable; omega)

/-- Start at the actual function entry. At the first copy branch the two
addresses are the physical slot addresses and the length is clipped by
the remaining room on both pages. -/
theorem before_copy (r : Registers) (k : Nat) {out base f start pos dist last : Nat}
    {body physical h} {after : RAM} {finish : Trace → Prop}
    (ok : admit body physical = some h) (present : pos < h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (record : out+184 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (table : last + 2*((pos-dist)/2048) + 2 ≤ 2^64)
    (space : f+112 < 2^64) (stack : f+112 = r 2) (fits : ∀ i, r i < 2^64)
    (arg : r 10 = out) (offset : r 11 = dist) (matchLen : r 12 ≠ 0)
    (owners : RVDestination.Owners after out (pageSlot wordRead (schedule h)) (pos/2048+1))
    (live : available (pageSlot wordRead (schedule h)) pos dist)
    (next : ∀ n (t : Registers), k ≤ n →
      t 8 = pieceLength pos dist (r 12) → t 9 = dist →
      t 20 = RVDestination.address (schedule h) base pos →
      t 21 = RVDestination.address (schedule h) base (pos-dist) →
      CopyFrame r f out (r 12) t →
      (execute rv code n 116 t).reaches [] finish) :
    (linked emitPagedMatchBytes (k+19+6+20+29+15+14) r).reaches
      (liveEvents r f out base start pos dist last (schedule h) after) finish := by
  refine lookup_live r (k+19) (rest := fragmentEvents out base last pos dist)
    (finish := finish) ok present positive window valid (by omega) room backing
    space stack fits arg offset matchLen owners live ?_
  intro n s fuel a frame
  exact prepare_copy k ok present record room table (fits 12) fuel a frame next

end RegScript.RVPagedMatch
