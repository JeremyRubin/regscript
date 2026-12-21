import RegScript.RV.Match.Source
import RegScript.RV.Match.Destination

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open RVDestination (ownerPtr)

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def lookupEvents (r : Registers) (f out base start pos dist : Nat) (tape : ByteArray)
    (rest : List Event) :=
  saves r f ++ .read 4 (out+8) pos ::
    (RVDestination.events tape out base start pos ++
      (events tape out start ((pos-dist)/2048) ++ rest))

/-- Live values at the first owner comparison, after both selectors. -/
structure Ready (s : Registers) (out base pos dist len dst src : Nat) : Prop where
  offset : s 9 = dist
  cursor : s 10 = pos
  current : s 11 = base + dst*2048
  value : s 12 = pos-dist
  page : s 13 = (pos-dist)/2048
  slot : s 14 = src
  output : s 18 = out
  low : s 20 = pos%2048
  threshold : s 23 = 3
  limit : s 24 = 62
  length : s 26 = len
  size : s 27 = 2048

/-- Both the initial fragment and each subsequent fragment enter the
slot selectors with the distance, remaining count and loop constants. -/
theorem lookup_loop {s : Registers} (k : Nat) {out base start pos dist len : Nat}
    {body physical h} {rest : List Event} {finish : Trace → Prop}
    (ok : admit body physical = some h) (present : pos < h.size) (valid : dist ≤ pos)
    (record : out+160 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (output : s 18 = out) (distance : s 9 = dist) (threshold : s 23 = 3)
    (limit : s 24 = 62) (length : s 26 = len) (size : s 27 = 2048)
    (next : ∀ n u, k ≤ n → Unchanged s u 8 27 →
      Ready u out base pos dist len (pageSlot wordRead (schedule h) (pos/2048))
        (pageSlot wordRead (schedule h) ((pos-dist)/2048)) →
      (execute rv code n 91 u).reaches rest finish) :
    (execute rv code (k+20+29) 40 s).reaches
      (RVDestination.events (schedule h) out base start pos ++
        (events (schedule h) out start ((pos-dist)/2048) ++ rest)) finish := by
  let src := events (schedule h) out start ((pos-dist)/2048) ++ rest
  refine @destination s out base start pos (k+20) body physical h src finish
    ok present record room backing output threshold ?_
  intro n t fuel keep outEq cursor low current
  obtain ⟨j, rfl⟩ : ∃ j, n = j+20 := ⟨n-20, by omega⟩
  have offsetEq := (keep 9 (by decide)).trans distance
  refine @source t out start pos dist j body physical h rest finish
    ok present valid record backing outEq ((keep 23 (by decide)).trans threshold)
    cursor offsetEq ?_
  intro m u enough same value page slot
  have kept := ((Unchanged.refl s 8 27).then keep (by decide)).then same (by decide)
  refine next _ _ (by omega) kept ⟨(same 9 (by decide)).trans offsetEq,
    (same 10 (by decide)).trans cursor, (same 11 (by decide)).trans current,
    value, page, slot, (same 18 (by decide)).trans outEq, (same 20 (by decide)).trans low,
    ?_, ?_, ?_, ?_⟩
  · exact (same 23 (by decide)).trans ((keep 23 (by decide)).trans threshold)
  · exact (same 24 (by decide)).trans ((keep 24 (by decide)).trans limit)
  · exact (same 26 (by decide)).trans ((keep 26 (by decide)).trans length)
  · exact (same 27 (by decide)).trans ((keep 27 (by decide)).trans size)

theorem lookup (r : Registers) (k : Nat) {out base f start pos dist : Nat}
    {body physical h} {rest : List Event} {finish : Trace → Prop}
    (ok : admit body physical = some h) (present : pos < h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (record : out+160 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (space : f+112 < 2^64) (stack : f+112 = r 2) (fits : ∀ i, r i < 2^64)
    (arg : r 10 = out) (offset : r 11 = dist) (matchLen : r 12 ≠ 0)
    (next : ∀ n u, k ≤ n → Unchanged (put r 2 f) u 8 27 →
      Ready u out base pos dist (r 12) (pageSlot wordRead (schedule h) (pos/2048))
        (pageSlot wordRead (schedule h) ((pos-dist)/2048)) →
      (execute rv code n 91 u).reaches rest finish) :
    (linked emitPagedMatchBytes (k+20+29+15+14) r).reaches
      (lookupEvents r f out base start pos dist (schedule h) rest) finish := by
  let src := events (schedule h) out start ((pos-dist)/2048) ++ rest
  let bodyEvents := RVDestination.events (schedule h) out base start pos ++ src
  have small := Nat.lt_of_lt_of_le present (prefix_bounds ok).2.1
  refine @enter_frame r (k+20+29+15) f (.read 4 (out+8) pos :: bodyEvents) finish
    space stack ?_
  refine @start_loop (put r 2 f) out pos dist (k+20+29) bodyEvents finish
    record small positive window valid arg offset matchLen ?_
  intro s saved output distance threshold limit length size
  have len : s 26 = r 12 := length.trans (show rv.plus (r 12) 0 = r 12 from add_fits (fits _))
  refine lookup_loop (s := s) k (rest := rest) (finish := finish)
    ok present valid record room backing output distance threshold limit len size ?_
  intro m u enough kept ready
  exact next m u enough (saved.then kept (by decide)) ready

end RegScript.RVPagedMatch
