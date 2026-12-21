import RegScript.RV.Match.Loop
import RegScript.RV.Match.Start

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open RVDestination (Initial post)
open ZstdMatch (pagePieces copyPieces)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- The first unavailable source aborts the match. Earlier fragments
remain visible, as does any destination installation by the failing
lookup. The failing fragment neither advances the cursor nor copies. -/
theorem drive_evicted {r : Registers} {f out base start last pos dist visitor ctx : Nat}
    (watch : Nat → Prop) {body physical h} {mem initial bytes : RAM}
    (ok : admit body physical = some h) (enough : pos+r 12 ≤ h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (layout : Layout r h f out base start last) (arg : r 10 = out) (offset : r 11 = dist)
    (matchLen : r 12 ≠ 0) (init : Initial mem (schedule h) out base start pos)
    (pointer : readLE mem 8 (out+176) = last)
    (observe : Observer mem out h.size visitor ctx)
    (buffer : ∀ i < min h.size 131072, mem (base+i) =
      Physical.replay (pageSlot wordRead (schedule h)) initial bytes pos i)
    (failed : ¬checkPieces (pageSlot wordRead (schedule h)) pos dist
      (pagePieces pos dist (r 12))) :
    let slot := pageSlot wordRead (schedule h)
    let kept := completed slot pos dist (pagePieces pos dist (r 12))
    let stop := pos+kept.sum
    let result := copyPieces ZstdCopy.copy bytes pos dist kept
    Pieces h f out base start last visitor ctx dist watch (fun tr m =>
      Returned r 0 tr ∧ readLE m 4 (out+8) = stop ∧ ¬available slot stop dist ∧
      (∃ before, Initial before (schedule h) out base start stop ∧
        post before m (schedule h) out base stop) ∧
      TableEffect h last pos dist kept.sum mem m ∧
      ∀ i < min h.size 131072, m (base+i) = Physical.replay slot initial result stop i)
      pos bytes kept ((linked emitPagedMatchBytes 120 r).drive mem) := by
  have nonempty := Nat.pos_of_ne_zero matchLen
  have outside := layout.outAway
  by_cases live : available (pageSlot wordRead (schedule h)) pos dist
  · obtain ⟨state, observer, request, after, updated, effect⟩ := drive_start ok enough positive window
      valid layout arg offset matchLen init pointer observe buffer live
    refine run_pieces ok enough positive window valid layout matchLen state observer
      updated request effect live
      (fun checked => False.elim (failed checked)) ?_
    intro _ _ _ t before m returned cursor stale prior installed table
    refine ⟨returned, cursor, stale, ⟨before, prior.init, installed⟩,
      (table.saved layout).installed layout installed, ?_⟩
    intro i hi
    exact (installed.outside _ (by omega)).trans (prior.history i hi)
  · have output := layout.output
    have separate := layout.separate
    have record := layout.record
    have frame := layout.frameAway
    have first := drive_stale r 20 ok (by omega) positive window valid (by omega)
      layout.room layout.backing layout.addr layout.space layout.stack layout.fits arg
      offset matchLen (by omega) layout.data (by omega) init live
    have saved := saved_initial r (f := f) (by omega)
      (by simpa [schedule, ByteArray.size] using layout.data) init
    dsimp only
    rw [completed_stale nonempty live, Pieces, List.sum_nil, Nat.add_zero,
      copyPieces]
    refine ⟨first.1, ?_, live, ⟨_, saved, first.2⟩,
      .installed layout (.saved layout .empty) first.2, ?_⟩
    · refine Eq.trans (read_same _ _ ?_) init.position
      intro p lo hi
      exact (first.2.outside p (by omega)).trans (saves_outside _ _ _ _ (by omega))
    · intro i hi
      exact (first.2.outside (base+i) (by omega)).trans
        ((saves_outside _ _ _ _ (by omega)).trans (buffer i hi))

end RegScript.RVPagedMatch
