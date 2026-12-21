import RegScript.RV.Load.FourLoaded

namespace RegScript.RVReadLiterals
open RV64 Zstd Zstd.LiteralSource
open RVCopyLiterals (Lane LaneAt PlainAt Cursors TableMemory)
open RVEmitLiterals (Loaded StableSpan EndStream)

set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

theorem Reused.loaded {r : Registers} {m after : RAM} {f src n sp out base cap work : Nat}
    {tree : Huffman} {ss : List Segment} {tail : ByteArray}
    (result : Reused r m after f src n tree ss tail)
    (layout : Layout r f src n) (room : StreamRoom r f src n)
    (area : ReuseArea r f src n sp out base cap work)
    (table : TableMemory m tree (r 10) work) :
    Loaded after sp out (r 13) base cap (r 10) (remaining ss) ss ∧
    readLE after 8 (r 11+8) = tail.size ∧ PlainAt after (readLE after 8 (r 11)) tail 0 tail.size := by
  have preserved := result.writes.table area table
  obtain ⟨payload, count, bits, positive, _, short, small, total, marker, segments, data, memory⟩ := result
  let old := payloadMemory r m f src n 3 3 count payload.size
  have separate := room.source
  have endPtr := layout.endPtr
  have current : CodedInput after (r 11) (r 13) (src+3) 3 count payload tail := by
    rw [memory]
    exact data.preserved (fun _ h => single_outside h) room.reader (by omega)
  refine ⟨?_, current.left, current.unread⟩
  have fields := single_fields (m := old) (lit := r 13) (src := src+3)
    marker small short (by omega)
  dsimp only at fields
  unfold old at fields
  rw [← memory] at fields
  obtain ⟨ptr, left, index, width, balance⟩ := fields
  let lane := Lane.mk payload (src+3) bits count
  have stable := area.source
  have buffer := area.buffer
  unfold StableSpan at stable
  have laneAt : LaneAt after sp (r 13) base cap 0 lane := by
    obtain ⟨backed, fits⟩ := marker_bounds marker small
    unfold lane
    refine ⟨by decide, positive, ?_, backed, fits, ?_, ?_, ?_, ptr, left, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    intro i hi
    have eq := current.compressed.2 i hi
    rw [Nat.zero_add] at eq
    change _ = byteAt payload i
    rw [byteAt, eq]
    rfl
  have cursors : Cursors after sp (r 13) base cap count 0 count count [lane] := by
    refine .cons laneAt (Nat.le_refl _) ?_
    change Cursors _ _ _ _ _ _ _ (count-count) (min count (count-count)) []
    rw [Nat.sub_self, Nat.min_zero]
    exact .nil
  rw [segments]
  refine Loaded.coded (tree := tree) (ls := [lane]) (kind := 3) (segment := count)
    (stream := 0) (avail := count) (work := work)
    ⟨area.emit, preserved, cursors, current.mode, .inr rfl, current.length, index,
      width, short, balance, area.frame, area.table, ?_⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  unfold lane StableSpan
  dsimp only
  exact ⟨by omega, by omega⟩

/-- Any reused table, with one or four streams. The current count
determines the live streams. A checked empty suffix can remain in the
parser result. The sequence reader still points at the unread bytes. -/
theorem drive_reuse_load {r : Registers} {m : RAM} {f src sp out base cap work : Nat}
    (k : Nat) (input : ByteArray) (tree : Huffman)
    (layout : Layout r f src input.size) (room : StreamRoom r f src input.size)
    (area : ReuseArea r f src input.size sp out base cap work)
    (table : TableMemory m tree (r 10) work)
    (length : readLE m 8 (r 11+8) = input.size) (pointer : readLE m 8 (r 11) = src)
    (data : ∀ i < input.size, input[i]? = some (m (src+i)))
    (mode : byteAt input 0 % 4 = 3) :
    let run := (linked readLiteralsBytes (k+285) r).drive m
    match LiteralSource.load input (r 12) (some tree) with
    | none => Returned r 0 run.1
    | some (ss, next, tail) =>
      Returned r 1 run.1 ∧ next = some tree ∧ LoaderWrites r f m run.2 ∧
      readLE run.2 8 (r 11+8) = tail.size ∧
      PlainAt run.2 (readLE run.2 8 (r 11)) tail 0 tail.size ∧
      ∃ active suffix, ss = active ++ suffix ∧ EndStream (some tree) suffix ∧
        Loaded run.2 sp out (r 13) base cap (r 10) (remaining active) active ∧
        0 < remaining active ∧ remaining active ≤ r 12 := by
  intro run
  obtain ⟨_, bits, _, positive, bound, _⟩ := table.filled.2.2 0 (Nat.two_pow_pos _)
  have small := table.filled.1
  unfold run
  by_cases format : byteAt input 0 / 4 % 4 = 0
  · have result := drive_reuse (k+153) input tree layout room (area.prior table)
      (by omega) (by omega) length pointer data mode format
    dsimp only at result
    rw [show k+153+132 = k+285 by omega] at result
    generalize (linked readLiteralsBytes (k+285) r).drive m = execution at result ⊢
    cases parsed : LiteralSource.load input (r 12) (some tree) with
    | none =>
      rw [parsed] at result
      exact result
    | some triple =>
      obtain ⟨ss, next, tail⟩ := triple
      rw [parsed] at result
      obtain ⟨ret, same, reused⟩ := result
      obtain ⟨loaded, left, unread⟩ := reused.loaded layout room area table
      exact ⟨ret, same, reused.writes, left, unread, ss, [], (List.append_nil _).symm,
        .empty, loaded, reused.bounds⟩
  have result := drive_four k input tree layout room (area.prior table) (by omega)
    (by omega) length pointer data mode format
  dsimp only at result
  generalize (linked readLiteralsBytes (k+285) r).drive m = execution at result ⊢
  cases parsed : LiteralSource.load input (r 12) (some tree) with
  | none =>
    rw [parsed] at result
    exact result
  | some triple =>
    obtain ⟨ss, next, tail⟩ := triple
    rw [parsed] at result
    obtain ⟨ret, same, four⟩ := result
    exact ⟨ret, same, four.loaded layout room area table⟩

end RegScript.RVReadLiterals
