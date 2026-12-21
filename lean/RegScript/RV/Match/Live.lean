import RegScript.RV.Match.Reject
import RegScript.RV.Match.Context

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd
open RVDestination (ownerPtr)

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem Ready.guarded {s : Registers} {out base pos dist len dst src : Nat}
    (ready : Ready s out base pos dist len dst src) :
    Ready (RVPagedMatch.guarded rv s (s 13)) out base pos dist len dst src :=
  ⟨ready.offset, ready.cursor, ready.current, ready.value, ready.page, ready.slot,
    ready.output, ready.low, ready.threshold, ready.limit, ready.length, ready.size⟩

private theorem Ready.frame {r s : Registers} {f out base pos dist len dst src : Nat}
    (ready : Ready s out base pos dist len dst src) (kept : Unchanged (put r 2 f) s 8 27) :
    CopyFrame r f out len (RVPagedMatch.guarded rv s (s 13)) := by
  have saved : Unchanged (put r 2 f) (RVPagedMatch.guarded rv s (s 13)) 8 27 := by
    unfold RVPagedMatch.guarded
    repeat first | exact kept | refine Unchanged.write ?_ (by decide)
  refine ⟨?_, saved 2 (by decide), ready.output, ?_, ready.threshold, ready.limit,
    ready.length, ready.size⟩
  · intro i stable
    rw [saved i (by omega), put, if_neg (by omega)]
  · change sltu (s 13 ^^^ s 13) 1 = 1
    simp [sltu]

/-- At reentry the stack pointer already names the original frame.
Volatile registers may have changed across earlier memcpy calls. -/
theorem Ready.resume {r s u : Registers} {f out base pos dist len dst src : Nat}
    (ready : Ready u out base pos dist len dst src) (frame : CopyFrame r f out len s)
    (kept : Unchanged s u 8 27) :
    CopyFrame r f out len (RVPagedMatch.guarded rv u (u 13)) := by
  have saved : Unchanged (put s 2 f) u 8 27 := by
    intro i outside
    rw [kept i outside, put]
    split
    · subst i
      exact frame.sp
    · rfl
  have current := ready.frame saved
  exact {current with fixed := fun i hi => (current.fixed i hi).trans (frame.fixed i hi)}

/-- A successful owner check reaches the length and address calculation
with the original match arguments and the selected physical slots. -/
theorem lookup_live (r : Registers) (k : Nat) {out base f start pos dist : Nat}
    {body physical h} {after : RAM} {rest : List Event} {finish : Trace → Prop}
    (ok : admit body physical = some h) (present : pos < h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (record : out+160 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (space : f+112 < 2^64) (stack : f+112 = r 2) (fits : ∀ i, r i < 2^64)
    (arg : r 10 = out) (offset : r 11 = dist) (matchLen : r 12 ≠ 0)
    (owners : RVDestination.Owners after out (pageSlot wordRead (schedule h)) (pos/2048+1))
    (live : available (pageSlot wordRead (schedule h)) pos dist)
    (next : ∀ n u, k ≤ n →
      Ready u out base pos dist (r 12) (pageSlot wordRead (schedule h) (pos/2048))
        (pageSlot wordRead (schedule h) ((pos-dist)/2048)) →
      CopyFrame r f out (r 12) u →
      (execute rv code n 97 u).reaches rest finish) :
    (linked emitPagedMatchBytes (k+6+20+29+15+14) r).reaches
      (checkedEvents r f out base start pos dist (schedule h) after rest) finish := by
  let ptr := ownerPtr out (pageSlot wordRead (schedule h) ((pos-dist)/2048))
  refine lookup r (k+6) (rest := .read 2 ptr (readLE after 2 ptr) :: rest)
    (finish := finish) ok present positive window valid record room backing
    space stack fits arg offset matchLen ?_
  intro n u fuel kept ready
  obtain ⟨j, rfl⟩ : ∃ j, n = j+6 := ⟨n-6, by omega⟩
  exact accept_live (s := u) (k := j) (rest := rest) (finish := finish) record
    ready.output ready.page ready.slot owners live
    (next j _ (by omega) ready.guarded (ready.frame kept))

end RegScript.RVPagedMatch
