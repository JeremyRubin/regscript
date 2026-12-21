import RegScript.RV.Match.Table
import RegScript.RV.Match.Outside
import RegScript.RV.Match.NextStale
import RegScript.RV.Match.Prefix
import RegScript.RV.Match.Run

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd
open ZstdMatch (pieceLength piece_bounds pagePieces copyPieces)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- Induct on remaining length. Each nonfinal piece reaches a new
owner check in the same stack frame. The epilogue returns at the first
stale source or after the final completed fragment. -/
theorem run_pieces {r : Registers} {f out base start last pos dist len visitor ctx : Nat}
    {body physical h} {original initial bytes mem after : RAM} {run : Trace × RAM}
    {watch : Nat → Prop} {finish : Trace → RAM → Prop}
    (ok : admit body physical = some h) (enough : pos+len ≤ h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (layout : Layout r h f out base start last) (matchLen : len ≠ 0)
    (state : LoopState r h f out base start last pos original initial bytes mem)
    (observer : Observer mem out h.size visitor ctx)
    (updated : RVDestination.post mem after (schedule h) out base pos)
    (request : CopyRequest r f out len (RVDestination.address (schedule h) base pos)
      (RVDestination.address (schedule h) base (pos-dist)) dist (pieceLength pos dist len) run.1)
    (marked : run.2 = markUse after last pos dist)
    (live : available (pageSlot wordRead (schedule h)) pos dist)
    (done : checkPieces (pageSlot wordRead (schedule h)) pos dist (pagePieces pos dist len) →
      ∀ t m, Returned r 1 t → Observer m out h.size visitor ctx →
      LoopState r h f out base start last (pos+len) original initial
        (copyPieces ZstdCopy.copy bytes pos dist (pagePieces pos dist len)) m →
      TableEffect h last pos dist len mem m → Respects h f out base last watch mem m → finish t m)
    (reject : ¬checkPieces (pageSlot wordRead (schedule h)) pos dist (pagePieces pos dist len) →
      let kept := completed (pageSlot wordRead (schedule h)) pos dist (pagePieces pos dist len)
      let stop := pos+kept.sum
      ∀ t before m, Returned r 0 t → readLE m 4 (out+8) = stop →
        ¬available (pageSlot wordRead (schedule h)) stop dist →
        LoopState r h f out base start last stop original initial
          (copyPieces ZstdCopy.copy bytes pos dist kept) before →
        RVDestination.post before m (schedule h) out base stop →
        TableEffect h last pos dist kept.sum mem before → finish t m) :
    Pieces h f out base start last visitor ctx dist watch finish pos bytes
      (completed (pageSlot wordRead (schedule h)) pos dist (pagePieces pos dist len)) run := by
  have nonempty := Nat.pos_of_ne_zero matchLen
  let n := pieceLength pos dist len
  let rest := pagePieces (pos+n) dist (len-n)
  have parts : pagePieces pos dist len = n :: rest := by
    rw [pagePieces, dif_pos nonempty]
  let slot := pageSlot wordRead (schedule h)
  let kept := completed slot (pos+n) dist rest
  have take : completed slot pos dist (pagePieces pos dist len) = n :: kept := by
    rw [parts, completed, if_pos live]
  have check : checkPieces slot pos dist (pagePieces pos dist len) =
      checkPieces slot (pos+n) dist rest := by
    rw [parts, checkPieces, live, Bool.true_and]
  rw [check, parts, copyPieces] at done
  rw [check, take] at reject
  simp only [List.sum_cons, ← Nat.add_assoc, copyPieces] at reject
  rw [take, Pieces, marked]
  obtain ⟨someBytes, short, inside, _⟩ := piece_bounds (p := pos) (d := dist) nonempty
  have cap := (prefix_bounds ok).2.1
  refine copy_live_piece (k := 89) positive valid matchLen enough layout.room live
    request (state.marked layout updated (by omega)) ?_
  dsimp only
  intro fuel s ge frame lenEq offset upper replay
  have lo : base ≤ RVDestination.address (schedule h) base pos := Nat.le_add_right _ _
  have apart := (layout.table ((pos-dist)/2048) (by omega)).2.1
  obtain ⟨seen, current⟩ := observer.copied (bytes := bytes) updated lo upper layout.outAway apart
  obtain ⟨cursor, _, advanced⟩ := state.advance layout updated
    lo upper someBytes inside (by omega) cap replay
  refine advance_host layout enough cap ge frame lenEq offset someBytes short inside
    cursor seen current advanced.history ?_
  intro j t ram fuelLeft carried distance intact keptBytes
  have safe : Respects h f out base last watch mem ram := by
    intro p outside seen
    exact (keptBytes p seen).trans (outside_step updated lo upper (by omega) outside)
  have mark : last ≠ 0 → ∀ src, src*2048 < h.size →
      readLE ram 2 (last+2*src) =
        if (pos-dist)/2048 = src then pos/2048 else readLE mem 2 (last+2*src) :=
    fun enabled _ bound => table_step layout updated lo upper (by omega) cap intact enabled bound
  have keptBound : kept.sum ≤ len-n := (completed_bounds slot (pos+n) dist (len-n)).1
  have resumed := advanced.after_return intact
  have watching := intact.observe (seen.store_position _)
  by_cases more : n < len
  · rw [if_neg (by omega : ¬len = pieceLength pos dist len)]
    by_cases nextLive : available slot (pos+n) dist
    · obtain ⟨args, next, installed, effect⟩ := next_request ok (by omega) positive window
        (by omega) layout fuelLeft carried distance (by omega) resumed nextLive
      refine run_pieces (len := len-n) ok (by omega) positive window (by omega)
        layout (by omega) resumed watching installed args effect nextLive ?_ ?_
      · intro accepted t m returned fields final table preserved
        rw [show pos+n+(len-n) = pos+len by omega] at final
        exact done accepted t m returned fields final
          (.prepend (n := n) mark rfl someBytes short (Nat.le_refl _) table) (safe.trans preserved)
      · intro failed _ _ t before m returned cursor stale prior changed table
        refine reject failed t before m returned cursor stale prior changed
          (.prepend (n := n) mark rfl someBytes (by omega) (by omega) ?_)
        rw [Nat.add_sub_cancel_left]
        exact table
    · have stale := next_stale ok (by omega) (by omega) layout fuelLeft carried distance
        resumed nextLive
      have empty : kept = [] := completed_stale (len := len-n) (by omega) nextLive
      rw [empty, Pieces]
      rw [empty, List.sum_nil, Nat.add_zero, copyPieces] at reject
      exact reject (failed_head (len := len-n) (by omega) nextLive)
        _ _ _ stale.1 stale.2.1 nextLive resumed stale.2.2
        (.prepend (n := n) mark rfl someBytes (Nat.le_refl _) short (by rw [Nat.add_zero, Nat.sub_self]; exact .empty))
  · have whole : n = len := by omega
    have empty : rest = [] := by
      unfold rest
      rw [pagePieces, dif_neg (by omega)]
    rw [empty, copyPieces, show pos+len = pos+n by omega] at done
    have nil : kept = [] := by unfold kept; rw [empty, completed]
    rw [nil, Pieces, if_pos (show len = pieceLength pos dist len from whole.symm)]
    rw [show len-pieceLength pos dist len = 0 by omega] at carried
    have result := finish_match layout fuelLeft carried resumed
    exact done (by rfl) _ _ result.1 (result.2.symm ▸ watching) (result.2.symm ▸ resumed)
      (.prepend (n := n) mark rfl someBytes short (Nat.le_refl _) (by
        rw [result.2, show len-n = 0 by omega]
        exact .empty)) (result.2.symm ▸ safe)
termination_by len
decreasing_by omega

end RegScript.RVPagedMatch
