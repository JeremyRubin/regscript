import RegScript.RV.Copy.Streams

namespace RegScript.RVCopyLiterals
open RV64 Zstd

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem drive_empty {r : Registers} {m : RAM} {sp lit kind : Nat} (stack : Stack r sp)
    (ptr : r 11 = lit) (empty : r 13 = 0) (record : lit+92 ≤ 2^64)
    (away : lit+92 ≤ sp ∨ sp+64 ≤ lit)
    (mode : readLE m 4 (lit+8) = kind) (compressed : kind = 2 ∨ kind = 3) :
    let run := (linked copyLiteralsBytes 25 r).drive m
    Returned r 1 run.1 ∧ run.2 = savedRam r sp m := by
  have events := call_empty stack (by omega) compressed empty
  rw [ptr] at events
  have consistentReads : consistent (.read 4 (lit+8) kind :: loads r sp) (savedRam r sp m) := by
    refine ⟨Eq.trans (read_same _ _ ?_) mode, ?_⟩
    · intro p lo hi
      exact saves_outside _ _ _ _ (by omega)
    · exact Spill.restore_fields (span := 64) (fields := spills) (mem := m)
        stack.fits (by decide +kernel) (by decide +kernel) (fun _ _ _ => rfl)
  have result := reaches_drive (mem := m) events
    ((consistent_append ..).mpr ⟨by trivial, consistentReads⟩)
  rw [stores_append] at result
  exact result

/-- The longest single-stream trip needs at most 143 instructions
per group plus 31 for selection, turnover and a possible failure.
Charging this bound per byte also covers one-byte streams. -/
def codedFuel (n : Nat) := if n = 0 then 25 else 9+174*n+22

/-- From linked entry to actual return, including rejection after
tentative writes. Success appends the reference bytes and reestablishes
all stream and table preconditions for a subsequent request. -/
theorem drive_coded {r : Registers} {m : RAM} {tree : Huffman} {ls : List Lane}
    {sp f work lit dst capacity n stream avail segment left kind : Nat} (old : ByteArray)
    (stack : Stack r sp) (header : r 10 = f) (ptr : r 11 = lit)
    (out : r 12 = dst) (len : r 13 = n)
    (layout : Layout sp lit f work dst capacity) (fits : n ≤ capacity)
    (table : TableMemory m tree f work)
    (cursors : Cursors m sp lit dst capacity segment stream left avail ls)
    (needed : n ≤ left) (total : left < 2^31) (width : segment < 2^31)
    (mode : readLE m 4 (lit+8) = kind) (compressed : kind = 2 ∨ kind = 3)
    (streamAt : readLE m 4 (lit+80) = stream) (leftAt : readLE m 4 (lit+12) = left)
    (segmentAt : readLE m 4 (lit+84) = segment) (availAt : readLE m 4 (lit+88) = avail) :
    let run := (linked copyLiteralsBytes (codedFuel n) r).drive m
    let spec := LiteralSource.copy old n (ls.map (Lane.literal tree))
    (∀ p, Readable sp lit dst n p → run.2 p = m p) ∧
    TableMemory run.2 tree f work ∧ readLE run.2 4 (lit+8) = kind ∧
      match spec with
      | none => Returned r 0 run.1
      | some (output, rest) => Returned r 1 run.1 ∧ readLE run.2 4 (lit+12) = left-n ∧
          Appended old output run.2 dst n ∧
          Remainder run.2 tree sp lit (dst+n) (capacity-n) segment (left-n) rest := by
  have sep := layout.stack
  have same {size : Nat} (p : Nat) (hp : Readable sp lit dst size p) : savedRam r sp m p = m p :=
    saves_outside _ _ _ _ hp.1
  have record (p : Nat) (lo : lit ≤ p) (hi : p < lit+92) : savedRam r sp m p = m p :=
    saves_outside _ _ _ _ (by omega)
  have active : Cursors (savedRam r sp m) sp lit dst capacity segment stream left avail ls :=
    cursors.advance 0 (by omega) same (fun p _ _ => record p (by omega) (by omega))
  dsimp only
  by_cases empty : n = 0
  · subst empty
    rw [codedFuel, if_pos rfl, request_zero table.filled old ls cursors.live]
    have result := drive_empty stack ptr len layout.record layout.stack mode compressed
    have empty_post (run : Trace × RAM) (ok : Returned r 1 run.1 ∧ run.2 = savedRam r sp m) :
        (∀ p, Readable sp lit dst 0 p → run.2 p = m p) ∧
        TableMemory run.2 tree f work ∧ readLE run.2 4 (lit+8) = kind ∧
        Returned r 1 run.1 ∧ readLE run.2 4 (lit+12) = left ∧ Appended old old run.2 dst 0 ∧
        Remainder run.2 tree sp lit dst capacity segment left (ls.map (Lane.literal tree)) := by
      rw [ok.2]
      have load (d : Nat) (le : d ≤ 88) :
          readLE (savedRam r sp m) 4 (lit+d) = readLE m 4 (lit+d) :=
        read_same _ _ fun p _ _ => record p (by omega) (by omega)
      exact ⟨same, table.same layout same, (load 8 (by decide)).trans mode, ok.1,
        (load 12 (by decide)).trans leftAt, ⟨rfl, by simp, by simp⟩,
        ls, stream, avail, rfl, active, (load 80 (by decide)).trans streamAt,
        (load 84 (by decide)).trans segmentAt, (load 88 (by decide)).trans availAt⟩
    exact empty_post ((linked copyLiteralsBytes 25 r).drive m) result
  have available : avail < 2^31 := by
    cases cursors with
    | nil => omega
    | cons _ bound _ => omega
  obtain ⟨s, entry, start⟩ := drive_coded_start (9+174*n) stack header ptr out len
    (by omega) layout.record layout.stack mode compressed availAt available
  obtain ⟨j, t, a, slack, frame, steps, kept, answer⟩ :=
    drive_streams (k := 9) (fuel := 9+174*n) old start layout fits (table.same layout same)
      active (by omega) needed total width
      ((read_same _ _ fun p _ _ => record p (by omega) (by omega)).trans segmentAt)
      ((read_same _ _ fun p _ _ => record p (by omega) (by omega)).trans streamAt)
      ((read_same _ _ fun p _ _ => record p (by omega) (by omega)).trans leftAt) (by omega)
  have saved : Saved r sp m a := by
    have := layout.output
    intro p lo hi
    exact kept p (by omega) (by omega)
  rw [codedFuel, if_neg empty, entry, steps, show j = j-9+9 by omega]
  have finish := drive_leave (k := j-9) stack frame rfl saved
  rw [finish.2]
  have stable (p : Nat) (hp : Readable sp lit dst n p) : a p = m p :=
    (kept p hp.2.2 (by have := hp.2.1; omega)).trans (same p hp)
  have tag : readLE a 4 (lit+8) = kind := by
    refine Eq.trans (read_same _ _ ?_) mode
    intro p lo hi
    have := layout.separate
    exact (kept p (by omega) (by omega)).trans (record p (by omega) (by omega))
  refine ⟨stable, table.same (layout.take fits) stable, tag, ?_⟩
  have ret := finish.1
  cases spec : LiteralSource.copy old n (ls.map (Lane.literal tree)) with
  | none =>
    rw [spec] at answer
    change t 10 = 0 at answer
    rw [answer] at ret
    exact ret
  | some pair =>
    obtain ⟨result, rest⟩ := pair
    rw [spec] at answer
    obtain ⟨ok, count, bytes, suffix⟩ := answer
    rw [ok] at ret
    exact ⟨ret, count, bytes, suffix⟩

end RegScript.RVCopyLiterals
