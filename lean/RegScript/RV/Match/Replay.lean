import RegScript.RV.Match.Piece
import RegScript.RV.Match.Range

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd
open ZstdMatch (pieceLength piece_bounds)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- Use the checked page owners to discharge the host contract for
every copy in this piece. The whole physical buffer agrees with replay
of the logical copy, including any older bytes in a reused slot. -/
theorem copy_live_piece {r : Registers} {f out len base size pos dist k : Nat}
    {tape : ByteArray} {tr : Trace} {m initial bytes : RAM} {finish : Trace → RAM → Prop}
    (positive : dist ≠ 0) (valid : dist ≤ pos) (matchLen : len ≠ 0)
    (enough : pos+len ≤ size) (room : base+min size 131072 ≤ 2^64)
    (live : available (pageSlot wordRead tape) pos dist)
    (request : CopyRequest r f out len (RVDestination.address tape base pos)
      (RVDestination.address tape base (pos-dist)) dist (pieceLength pos dist len) tr)
    (history : ∀ i < min size 131072, m (base+i) =
      Physical.replay (pageSlot wordRead tape) initial bytes pos i)
    (next :
      let n := pieceLength pos dist len
      let dst := RVDestination.address tape base pos
      let copied := Physical.filled m bytes pos dist dst n
      ∀ fuel t, k+14 ≤ fuel → CopyFrame r f out len t → t 8 = n → t 9 = dist →
        dst+n ≤ base+min size 131072 →
        (∀ i < min size 131072, copied (base+i) = Physical.replay (pageSlot wordRead tape)
          initial (ZstdCopy.copy bytes pos dist n) (pos+n) i) →
        finish (execute rv code fuel 194 t) copied) :
    Copies base (min size 131072) (k+16) finish 12 tr m := by
  have nonempty := Nat.pos_of_ne_zero matchLen
  have d := Nat.pos_of_ne_zero positive
  obtain ⟨someBytes, short, inside, _⟩ := piece_bounds (p := pos) (d := dist) nonempty
  have hi := in_buffer tape (size := size) (by omega) inside
  have upper : RVDestination.address tape base pos + pieceLength pos dist len ≤
      base + min size 131072 := by
    rw [RVDestination.address, Nat.add_assoc]
    exact Nat.add_le_add_left hi base
  have ⟨lo, stop, start, endPtr, apart⟩ :=
    seed_ranges tape base valid nonempty enough live (Nat.le_refl _)
  refine piece_copies (pos := pos) (bytes := bytes) request d someBytes (by omega) upper
    ⟨room, by omega, lo, stop, start, endPtr, apart⟩ ?_ ?_
  · intro i bound
    unfold RVDestination.address at endPtr ⊢
    rw [Nat.add_assoc, history _ (by omega)]
    exact Physical.seed _ _ _ valid live bound
  · intro fuel t ge frame lenEq offset
    exact next fuel t ge frame lenEq offset upper
      (Physical.filled_replay _ _ _ _ d valid inside history)

end RegScript.RVPagedMatch
