import RegScript.RV.Match.Prepare
import RegScript.RV.Match.Copy

/-! Subsequent fragments return to word 40 with the same stack frame.
They install the current destination and recheck the owner before
using either physical address for a copy. -/
namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd
open RVDestination (ownerPtr)
open ZstdMatch (pieceLength piece_bounds)

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def loopEvents (out base start pos dist last : Nat) (tape : ByteArray) (after : RAM) :=
  let ptr := ownerPtr out (pageSlot wordRead tape ((pos-dist)/2048))
  RVDestination.events tape out base start pos ++
    (events tape out start ((pos-dist)/2048) ++
      .read 2 ptr (readLE after 2 ptr) :: fragmentEvents out base last pos dist)

theorem reenter {r s : Registers} {out base f start pos dist last len : Nat}
    {body physical h} {after : RAM} (k : Nat)
    (ok : admit body physical = some h) (present : pos < h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (record : out+184 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (table : last+2*((pos-dist)/2048)+2 ≤ 2^64)
    (matchLen : len ≠ 0) (small : len ≤ 4000000)
    (frame : CopyFrame r f out len s) (offset : s 9 = dist)
    (owners : RVDestination.Owners after out (pageSlot wordRead (schedule h)) (pos/2048+1))
    (live : available (pageSlot wordRead (schedule h)) pos dist) :
    (execute rv code (k+91) 40 s).reaches
      (loopEvents out base start pos dist last (schedule h) after)
      (CopyRequest r f out len (RVDestination.address (schedule h) base pos)
        (RVDestination.address (schedule h) base (pos-dist)) dist (pieceLength pos dist len)) := by
  let ptr := ownerPtr out (pageSlot wordRead (schedule h) ((pos-dist)/2048))
  let rest := fragmentEvents out base last pos dist
  refine lookup_loop (s := s) (k+17+19+6) (rest := .read 2 ptr (readLE after 2 ptr) :: rest)
    ok present valid (by omega) room backing frame.output offset frame.threshold frame.limit
    frame.length frame.size ?_
  intro n u fuel kept ready
  obtain ⟨j,rfl⟩ : ∃ j, n = j+6 := ⟨n-6, by omega⟩
  refine accept_live (s := u) (k := j) (rest := rest) (by omega)
    ready.output ready.page ready.slot owners live ?_
  refine prepare_copy (k+17) ok present record room table (by omega) (by omega)
    ready.guarded (ready.resume frame kept) ?_
  intro m t enough length distance dest source current
  obtain ⟨q,rfl⟩ : ∃ q, m = q+17 := ⟨m-17, by omega⟩
  have dst := RVDestination.address_bound (tape := schedule h) present room
  have src := RVDestination.address_bound (tape := schedule h)
    (Nat.lt_trans (show pos-dist < pos by omega) present) room
  have bounds := piece_bounds (p := pos) (d := dist) (Nat.pos_of_ne_zero matchLen)
  exact first_copy (s := t) (k := q) bounds.1 (by omega) window
    dst src length distance dest source current

end RegScript.RVPagedMatch
