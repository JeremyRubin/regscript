import RegScript.RV.Match.Layout
import RegScript.RV.Match.First
import RegScript.RV.Match.Observer

/-! The prologue saves the caller's registers without disturbing the
output, schedule or byte history needed by the first loop iteration. -/
namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open RVDestination (Initial post)
open ZstdMatch (pieceLength)

set_option maxRecDepth 8192

theorem drive_start {r : Registers} {f out base start last pos dist visitor ctx : Nat}
    {body physical h} {mem initial bytes : RAM}
    (ok : admit body physical = some h) (enough : pos+r 12 ≤ h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (layout : Layout r h f out base start last) (arg : r 10 = out) (offset : r 11 = dist)
    (matchLen : r 12 ≠ 0) (init : Initial mem (schedule h) out base start pos)
    (pointer : readLE mem 8 (out+176) = last)
    (observer : Observer mem out h.size visitor ctx)
    (buffer : ∀ i < min h.size 131072, mem (base+i) =
      Physical.replay (pageSlot wordRead (schedule h)) initial bytes pos i)
    (live : available (pageSlot wordRead (schedule h)) pos dist) :
    let run := (linked emitPagedMatchBytes 120 r).drive mem
    let saved := applyStores (saves r f) mem
    LoopState r h f out base start last pos mem initial bytes saved ∧
      Observer saved out h.size visitor ctx ∧
      CopyRequest r f out (r 12) (RVDestination.address (schedule h) base pos)
        (RVDestination.address (schedule h) base (pos-dist)) dist (pieceLength pos dist (r 12)) run.1 ∧
      ∃ after, post saved after (schedule h) out base pos ∧ run.2 = markUse after last pos dist := by
  intro run saved
  obtain ⟨table, apart, _, _, lastAway⟩ := layout.table ((pos-dist)/2048) (by omega)
  obtain ⟨request, _, _, _, updated⟩ := drive_first r ok enough positive window valid
    layout.record layout.room layout.backing table layout.space layout.stack layout.fits
    arg offset matchLen layout.output layout.data layout.separate apart layout.frameAway
    layout.outAway lastAway init pointer buffer live
  have output := layout.output
  have fields : Observer saved out h.size visitor ctx := by
    apply observer.same
    intro p hp
    exact saves_outside _ _ _ _ (by omega)
  refine ⟨?_, fields, request, updated⟩
  have size : (schedule h).size = h.tape.length := by simp [schedule, ByteArray.size]
  have field (p : Nat) (lo : out ≤ p) (hi : p+8 ≤ out+184) : readLE saved 8 p = readLE mem 8 p :=
    read_same _ _ fun j jl jh => saves_outside r f mem j (by omega)
  refine ⟨saved_initial r (by omega) (by rw [size]; exact layout.data) init,
    (field _ (by omega) (by omega)).trans pointer, fun _ _ _ => rfl, ?_⟩
  intro i hi
  have away := layout.frameAway
  exact (saves_outside r f mem (base+i) (by omega)).trans (buffer i hi)

end RegScript.RVPagedMatch
