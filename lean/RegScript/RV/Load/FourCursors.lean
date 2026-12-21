import RegScript.RV.Load.Backing

namespace RegScript.RVReadLiterals
open RV64 RestrictedC Zstd Zstd.LiteralSource
open RVCopyLiterals (Lane LaneAt Cursors)
open RVEmitLiterals (StableSpan EndStream)

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

private theorem last_cursor {m : RAM} {sp lit out base cap src off n w : Nat}
    {input : ByteArray} {a : ByteArray × Nat} {tree : Huffman}
    (h : Span input off a) (back : Backing m sp lit out base cap src input)
    (cursor : CursorAt m lit 3 (src+off) a.2) (filled : Filled tree)
    (bound : n ≤ w) (checked : 0 < n ∨ a.2 = 0) :
    ∃ ls suffix, Cursors m sp lit base cap w 3 n (min w n) ls ∧
      EndStream (some tree) suffix ∧
      [(lane src off n a).literal tree] = ls.map (Lane.literal tree) ++ suffix ∧
      ∀ l ∈ ls, StableSpan sp out l.base l.input.size := by
  rw [Nat.min_eq_right bound]
  by_cases empty : n = 0
  · subst n
    have zero : a.2 = 0 := checked.resolve_left (by omega)
    refine ⟨[], _, .nil, .checked filled (some a.1), ?_, by simp⟩
    simp only [lane, Lane.literal, zero]
    rfl
  refine ⟨[lane src off n a], [], ?_, .empty, rfl, ?_⟩
  · refine .cons (h.laneAt back cursor (by decide) n (by omega)) (Nat.le_refl _) ?_
    change Cursors _ _ _ _ _ _ _ (n-n) (min w (n-n)) []
    rw [Nat.sub_self, Nat.min_zero]
    exact .nil
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact h.stable back n

/-- Install exactly the live prefix. When the fourth lane carries no
symbols, its checked marker belongs to the parser's suffix. -/
theorem Four.Spans.cursors {v : Four} {input : ByteArray} {count : Nat} {tree : Huffman}
    {m : RAM} {sp lit out base cap src : Nat}
    (spans : v.Spans input count) (back : Backing m sp lit out base cap src input)
    (a : CursorAt m lit 0 (src+6) v.a.2)
    (b : CursorAt m lit 1 (src+(6+v.a.1.size)) v.b.2)
    (c : CursorAt m lit 2 (src+(6+v.a.1.size+v.b.1.size)) v.c.2)
    (d : CursorAt m lit 3 (src+(6+v.a.1.size+v.b.1.size+v.c.1.size)) v.d.2)
    (filled : Filled tree) (enough : 6 ≤ count) :
    let w := zstdLiteralProgram.segment count
    ∃ ls suffix, Cursors m sp lit base cap w 0 count w ls ∧
      EndStream (some tree) suffix ∧
      (v.lanes src count).map (Lane.literal tree) = ls.map (Lane.literal tree) ++ suffix ∧
      ∀ l ∈ ls, StableSpan sp out l.base l.input.size := by
  intro w
  have width : w = (count+3)/4 := rfl
  have third : 3*w ≤ count := (empty_fourth enough).1
  have live : 0 < w := by omega
  have last : 3*w < count ∨ v.d.2 = 0 := spans.last
  obtain ⟨rest, suffix, endCursors, endStream, endEq, endStable⟩ :=
    last_cursor (n := count-3*w) (w := w) spans.d back d filled (by omega) (by omega)
  let x := lane src 6 w v.a
  let y := lane src (6+v.a.1.size) w v.b
  let z := lane src (6+v.a.1.size+v.b.1.size) w v.c
  refine ⟨x::y::z::rest, suffix, ?_, endStream, ?_, ?_⟩
  · refine .cons (spans.a.laneAt back a (by decide) w live) (by change w ≤ count; omega) ?_
    change Cursors _ _ _ _ _ _ _ (count-w) (min w (count-w)) _
    rw [Nat.min_eq_left (by omega : w ≤ count-w)]
    refine .cons (spans.b.laneAt back b (by decide) w live) (by change w ≤ count-w; omega) ?_
    change Cursors _ _ _ _ _ _ _ (count-w-w) (min w (count-w-w)) _
    rw [Nat.min_eq_left (by omega : w ≤ count-w-w)]
    refine .cons (spans.c.laneAt back c (by decide) w live) (by change w ≤ count-w-w; omega) ?_
    change Cursors _ _ _ _ _ _ _ (count-w-w-w) (min w (count-w-w-w)) _
    rw [show count-w-w-w = count-3*w by omega]
    exact endCursors
  · simp only [List.map_cons, List.cons_append, ← endEq, lanes, x, y, z, lane, w, Nat.add_assoc]
    rfl
  · exact List.forall_mem_cons.mpr ⟨spans.a.stable back w, List.forall_mem_cons.mpr
      ⟨spans.b.stable back w, List.forall_mem_cons.mpr ⟨spans.c.stable back w, endStable⟩⟩⟩

end RegScript.RVReadLiterals
