import RegScript.RV.Match.Ready

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open RVDestination (ownerPtr)

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def checkedEvents (r : Registers) (f out base start pos dist : Nat) (tape : ByteArray)
    (after : RAM) (rest : List Event) :=
  let ptr := ownerPtr out (pageSlot wordRead tape ((pos-dist)/2048))
  lookupEvents r f out base start pos dist tape (.read 2 ptr (readLE after 2 ptr) :: rest)

/-- On a nonempty match, placing the destination may itself evict
the first source page. Check the owner after that placement. -/
theorem call_stale (r : Registers) (k : Nat) {out base f start pos dist : Nat}
    {body physical h} {after : RAM}
    (ok : admit body physical = some h) (present : pos < h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (record : out+160 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (addr : ReturnAddress code.length (r 1)) (space : f+112 < 2^64)
    (stack : f+112 = r 2) (fits : ∀ i, r i < 2^64)
    (arg : r 10 = out) (offset : r 11 = dist) (matchLen : r 12 ≠ 0)
    (owners : RVDestination.Owners after out (pageSlot wordRead (schedule h)) (pos/2048+1))
    (stale : ¬available (pageSlot wordRead (schedule h)) pos dist) :
    (linked emitPagedMatchBytes (k+16+6+20+29+15+14) r).reaches
      (checkedEvents r f out base start pos dist (schedule h) after (loads r f)) (Returned r 0) := by
  let ptr := ownerPtr out (pageSlot wordRead (schedule h) ((pos-dist)/2048))
  refine lookup r (k+16+6) (rest := .read 2 ptr (readLE after 2 ptr) :: loads r f)
    (finish := Returned r 0) ok present positive window valid record room backing
    space stack fits arg offset matchLen ?_
  intro n u fuel saved ready
  obtain ⟨j, rfl⟩ : ∃ j, n = j+16+6 := ⟨n-22, by omega⟩
  refine reject_stale r u j record addr space stack fits (saved 2 (by decide)) ?_
    ready.output ready.page ready.slot owners stale
  intro i stable
  rw [saved i (by omega), put, if_neg (by omega)]

end RegScript.RVPagedMatch
