import RegScript.RV.Match.First
import RegScript.RV.Match.Replay
import RegScript.RV.Match.Settle
import RegScript.RV.Match.Preserve

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open RVDestination (Initial post)
open ZstdMatch (pieceLength)

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

/-- From the linked entry through the actual return, for a live match
that fits in one fragment with the visitor disabled. For every permitted
host return, the final memory is exactly the prologue, installation,
optional last-use mark, match write and position update. -/
theorem drive_single (r : Registers) {out base f start pos dist last : Nat}
    {body physical h} {mem initial bytes : RAM}
    (ok : admit body physical = some h) (enough : pos+r 12 ≤ h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (record : out+184 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (table : last + 2*((pos-dist)/2048) + 2 ≤ 2^64)
    (space : f+112 < 2^64) (stack : f+112 = r 2) (fits : ∀ i, r i < 2^64)
    (arg : r 10 = out) (offset : r 11 = dist) (matchLen : r 12 ≠ 0)
    (output : f+112 ≤ out ∨ out+184 ≤ f) (data : f+112 ≤ start ∨ start+h.tape.length ≤ f)
    (separate : out+184 ≤ start ∨ start+h.tape.length ≤ out)
    (apart : last ≠ 0 → last + 2*((pos-dist)/2048) + 2 ≤ out ∨
      out+184 ≤ last + 2*((pos-dist)/2048))
    (frameAway : f+112 ≤ base ∨ base+min h.size 131072 ≤ f)
    (outAway : out+184 ≤ base ∨ base+min h.size 131072 ≤ out)
    (lastAway : last ≠ 0 → last+2*((pos-dist)/2048)+2 ≤ base ∨
      base+min h.size 131072 ≤ last+2*((pos-dist)/2048))
    (init : Initial mem (schedule h) out base start pos) (pointer : readLE mem 8 (out+176) = last)
    (buffer : ∀ i < min h.size 131072, mem (base+i) =
      Physical.replay (pageSlot wordRead (schedule h)) initial bytes pos i)
    (live : available (pageSlot wordRead (schedule h)) pos dist)
    (addr : ReturnAddress code.length (r 1))
    (stackAway : last ≠ 0 → last+2*((pos-dist)/2048)+2 ≤ f ∨
      f+112 ≤ last+2*((pos-dist)/2048))
    (quiet : readLE mem 8 (out+160) = 0)
    (whole : pieceLength pos dist (r 12) = r 12) :
    let run := (linked emitPagedMatchBytes 120 r).drive mem
    let dst := RVDestination.address (schedule h) base pos
    let slot := pageSlot wordRead (schedule h)
    Copies base (min h.size 131072) 30 (fun tr m =>
      let final := tr.drive m
      Returned r 1 final.1 ∧
      readLE final.2 4 (out+8) = pos+r 12 ∧
      (∀ i < min h.size 131072, final.2 (base+i) =
        Physical.replay slot initial (ZstdCopy.copy bytes pos dist (r 12)) (pos+r 12) i) ∧
      ∃ after, post (applyStores (saves r f) mem) after (schedule h) out base pos ∧
        final.2 = storeLE (Physical.filled (markUse after last pos dist)
          bytes pos dist dst (r 12)) 4 (out+8) (pos+r 12)) 12 run.1 run.2 := by
  obtain ⟨request, _, _, history, after, updated, effect⟩ :=
    drive_first r ok enough positive window valid record room backing table space stack
      fits arg offset matchLen output data separate apart frameAway outAway lastAway
      init pointer buffer live
  refine copy_live_piece (k := 14) positive valid matchLen enough room live request history ?_
  dsimp only
  intro fuel t ge frame lenEq _ upper replay
  rw [whole] at lenEq upper replay ⊢
  rw [effect] at replay ⊢
  have lo : base ≤ RVDestination.address (schedule h) base pos := Nat.le_add_right _ _
  obtain ⟨cursor, visitor, agree, _⟩ := preserved (bytes := bytes) init updated lo upper
    output frameAway outAway apart stackAway
  have cap := (prefix_bounds ok).2.1
  obtain ⟨success, stores⟩ := settle frame lenEq ge addr space stack fits record output
    cursor (visitor.trans quiet) enough cap agree
  refine ⟨success, ?_, ?_, after, updated, stores⟩
  · rw [stores]
    exact read_store _ _ _ _ (by omega)
  · intro i hi
    rw [stores, store_outside _ _ _ _ _ (by omega)]
    exact replay i hi

end RegScript.RVPagedMatch
