import RegScript.RV.Match.Prepare
import RegScript.RV.Match.Copy

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd
open ZstdMatch (pieceLength piece_bounds)

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

/-- The first call leaves the image with the clipped piece's two
physical addresses, the implementation's first copy width and the
return address for that exact copy site. No host code runs here. -/
theorem transfer_first (r : Registers) {out base f start pos dist last : Nat}
    {body physical h} {after : RAM}
    (ok : admit body physical = some h) (present : pos < h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (record : out+184 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (table : last + 2*((pos-dist)/2048) + 2 ≤ 2^64)
    (space : f+112 < 2^64) (stack : f+112 = r 2) (fits : ∀ i, r i < 2^64)
    (arg : r 10 = out) (offset : r 11 = dist) (matchLen : r 12 ≠ 0)
    (owners : RVDestination.Owners after out (pageSlot wordRead (schedule h)) (pos/2048+1))
    (live : available (pageSlot wordRead (schedule h)) pos dist) :
    (linked emitPagedMatchBytes 120 r).reaches
      (liveEvents r f out base start pos dist last (schedule h) after)
      (CopyRequest r f out (r 12) (RVDestination.address (schedule h) base pos)
        (RVDestination.address (schedule h) base (pos-dist)) dist (pieceLength pos dist (r 12))) := by
  have dst := RVDestination.address_bound (tape := schedule h) present room
  have src := RVDestination.address_bound (tape := schedule h)
    (Nat.lt_of_le_of_lt (Nat.sub_le pos dist) present) room
  have bounds := piece_bounds (p := pos) (d := dist) (Nat.pos_of_ne_zero matchLen)
  refine before_copy r 17 ok present positive window valid record room backing table
    space stack fits arg offset matchLen owners live ?_
  intro n t fuel len distance dest source frame
  obtain ⟨j, rfl⟩ : ∃ j, n = j+17 := ⟨n-17, by omega⟩
  exact first_copy (s := t) (k := j) bounds.1 (by omega) window
    dst src len distance dest source frame

end RegScript.RVPagedMatch
