import RegScript.RV.Match.Loop
import RegScript.RV.Match.Start

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd
open RVDestination (Initial)
open ZstdMatch (pagePieces copyPieces)
open FourHNative (history)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- Execute a live P2 match from the linked entry through the caller's
return through all due page visits. The checked schedule covers
every fragment. All host copy arguments are disjoint and in bounds,
and every allowed sequence of host returns gives the bytewise result. -/
theorem drive_match {r : Registers} {f out base start last pos dist visitor ctx : Nat}
    (watch : Nat → Prop) {body physical h} {mem initial bytes : RAM}
    (ok : admit body physical = some h) (enough : pos+r 12 ≤ h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (layout : Layout r h f out base start last) (arg : r 10 = out) (offset : r 11 = dist)
    (matchLen : r 12 ≠ 0) (init : Initial mem (schedule h) out base start pos)
    (pointer : readLE mem 8 (out+176) = last)
    (observe : Observer mem out h.size visitor ctx)
    (buffer : ∀ i < min h.size 131072, mem (base+i) =
      Physical.replay (pageSlot wordRead (schedule h)) initial bytes pos i)
    (bounded : r 12 ≤ 16384)
    (checked : checkPieces (pageSlot wordRead (schedule h)) pos dist
      (pagePieces pos dist (r 12))) :
    let parts := pagePieces pos dist (r 12)
    let result := copyPieces ZstdCopy.copy bytes pos dist parts
    let stop := pos+r 12
    parts.length ≤ 17 ∧
    LZ4Block.copyMatch dist (r 12) (history bytes pos) = some (history result stop) ∧
    Pieces h f out base start last visitor ctx dist watch (fun tr m =>
      Returned r 1 tr ∧ Initial m (schedule h) out base start stop ∧
      readLE m 8 (out+176) = last ∧ Observer m out h.size visitor ctx ∧
      TableEffect h last pos dist (r 12) mem m ∧
      Respects h f out base last watch mem m ∧
      ∀ i < min h.size 131072, m (base+i) =
        Physical.replay (pageSlot wordRead (schedule h)) initial result stop i)
      pos bytes parts ((linked emitPagedMatchBytes 120 r).drive mem) := by
  intro parts result stop
  have d := Nat.pos_of_ne_zero positive
  refine ⟨(ZstdMatch.scheduled_match bytes d valid bounded).1,
    ZstdCopy.scheduled bytes d valid bounded, ?_⟩
  have live : available (pageSlot wordRead (schedule h)) pos dist := by
    rw [pagePieces, dif_pos (Nat.pos_of_ne_zero matchLen), checkPieces, Bool.and_eq_true] at checked
    exact checked.1
  obtain ⟨state, observer, request, after, updated, effect⟩ := drive_start ok enough positive window
    valid layout arg offset matchLen init pointer observe buffer live
  have all : completed (pageSlot wordRead (schedule h)) pos dist parts = parts :=
    completed_all checked
  rw [← all]
  refine run_pieces ok enough positive window valid layout matchLen state observer
    updated request effect live
    ?_ (fun failed => False.elim (failed checked))
  intro _ t m success fields final table preserved
  exact ⟨success, final.init, final.pointer, fields, table.saved layout,
    Respects.saved.trans preserved, final.history⟩

end RegScript.RVPagedMatch
