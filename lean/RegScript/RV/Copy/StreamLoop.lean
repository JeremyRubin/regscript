import RegScript.RV.Copy.Suffix

namespace RegScript.RVCopyLiterals
open RV64 Zstd

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- A loop reports success or failure by its exit PC, its registers,
or both. An intermediate stream need not set the success flag. -/
structure StreamLoop where
  run : Nat → Nat → Registers → Trace
  loopPC : Nat
  endPC : Bool → Nat
  result : Bool → Registers → Prop
  ready : Registers → Nat → Nat → Nat → Prop
  frame : Registers → Prop
  keep : ∀ {s d n a}, ready s d n a → frame s
  done : ∀ {s d a}, ready s d 0 a → result true s

namespace StreamLoop

/-- One invocation consumes at most the current stream. -/
def Segment (loop : StreamLoop) (lit f : Nat) : Prop :=
  ∀ {s : Registers} {mem : RAM} {tree : Huffman} {input : ByteArray}
    {base work dst stream pending avail segment left bits k fuel : Nat} (old : ByteArray),
    loop.ready s dst pending avail →
    lit+92 ≤ 2^64 → stream < 4 → 0 < pending → 0 < avail →
    pending ≤ left → avail < 2^31 → left < 2^31 →
    segment < 2^31 → readLE mem 4 (lit+84) = segment →
    (dst+min pending avail ≤ lit ∨ lit+92 ≤ dst) →
    readLE mem 4 (lit+80) = stream → readLE mem 4 (lit+12) = left →
    readLE mem 4 (lit+16*stream+24) = bits →
    Window (startMem mem lit avail left (min pending avail)) tree input
      (lit+16*stream) base f work dst (min pending avail) bits →
    k+31+143*(min pending avail) ≤ fuel →
    let count := min pending avail
    let next := nextAvail (avail-count) segment (left-count)
    ∃ j t after, k ≤ j ∧
      (∀ p, Unwritten lit stream dst count p → after p = mem p) ∧
      match segmentRead tree input bits old pending avail with
      | none => (loop.run fuel loop.loopPC s).drive mem =
          (loop.run j (loop.endPC false) t).drive after ∧
        loop.frame t ∧ loop.result false t
      | some (remaining, output) =>
        (loop.run fuel loop.loopPC s).drive mem =
          (loop.run j (if pending = count then loop.endPC true else loop.loopPC) t).drive after ∧
        loop.ready t (dst+count) (pending-count) next ∧
        readLE after 4 (lit+80) = (if avail-count = 0 then stream+1 else stream) ∧
        readLE after 4 (lit+84) = segment ∧ readLE after 4 (lit+88) = next ∧
        readLE after 4 (lit+12) = left-count ∧ readLE after 4 (lit+16*stream+24) = remaining ∧
        Appended old output after dst count

/-- A request may continue across streams. Even a failed request can
have written a prefix of the destination. -/
def Streams (loop : StreamLoop) (sp lit f : Nat) : Prop :=
  ∀ {s : Registers} {m : RAM} {tree : Huffman} {ls : List Lane}
    {work dst capacity n stream avail segment left k fuel : Nat} (old : ByteArray),
    loop.ready s dst n avail → Layout sp lit f work dst capacity →
    n ≤ capacity →
    TableMemory m tree f work →
    Cursors m sp lit dst capacity segment stream left avail ls →
    0 < n → n ≤ left → left < 2^31 → segment < 2^31 →
    readLE m 4 (lit+84) = segment →
    readLE m 4 (lit+80) = stream → readLE m 4 (lit+12) = left →
    k+174*n ≤ fuel →
    ∃ j t after, k ≤ j ∧ loop.frame t ∧
      (loop.run fuel loop.loopPC s).drive m =
        (loop.run j (loop.endPC (LiteralSource.copy old n (ls.map (Lane.literal tree))).isSome) t).drive after ∧
      (∀ p, (p < dst ∨ dst+n ≤ p) → (p < lit+12 ∨ lit+92 ≤ p) → after p = m p) ∧
      match LiteralSource.copy old n (ls.map (Lane.literal tree)) with
      | none => loop.result false t
      | some (output, rest) => loop.result true t ∧ readLE after 4 (lit+12) = left-n ∧
          Appended old output after dst n ∧
          LiveSuffix after tree sp lit (dst+n) (capacity-n) segment (left-n) ls rest

theorem drive {loop : StreamLoop} {sp lit f : Nat} (step : loop.Segment lit f) :
    loop.Streams sp lit f := by
  intro s m tree ls work dst capacity n stream avail segment left k fuel old
    start layout fits table cursors more needed total width segmentAt streamAt leftAt budget
  induction ls generalizing s m dst capacity n stream left avail old fuel with
  | nil => cases cursors; omega
  | cons l ls ih =>
    cases cursors with
    | cons lane bound tail =>
      have sep := layout.separate
      have idx := lane.index
      have live := lane.live
      let count := min n l.avail
      have le : count ≤ n := Nat.min_le_left ..
      obtain ⟨j, t, a, reserve, intact, result⟩ :=
        step (fuel := fuel) (k := k + 174*(n-count)) old start layout.record idx more
          live needed (by omega) total width segmentAt (by omega) streamAt leftAt lane.remaining
          ((lane.take fits).window (layout.take fits) table needed total) (by unfold count; omega)
      have kept (p : Nat) (d : p < dst ∨ dst+n ≤ p) (r : p < lit+12 ∨ lit+92 ≤ p) : a p = m p :=
        segment_outside idx le intact p d r
      rw [request_cons table.filled old n l ls tail.live]
      cases decoded : segmentRead tree l.input l.bits old n l.avail with
      | none =>
        rw [decoded] at result
        obtain ⟨run, frame, bad⟩ := result
        exact ⟨j, t, a, by omega, frame, run, kept, bad⟩
      | some pair =>
        obtain ⟨bits, mid⟩ := pair
        rw [decoded] at result
        obtain ⟨run, ready, cur, seg, availAt, remaining, bitsAt, appended⟩ := result
        simp only [Option.bind_some]
        by_cases stop : n = min n l.avail
        · rw [if_pos stop] at run
          rw [if_pos stop]
          rw [← stop] at remaining appended intact cur availAt ready
          rw [Nat.sub_self] at ready
          have debit : bits ≤ l.bits := segmentRead_le table.filled decoded
          exact ⟨j, t, a, by omega, loop.keep ready, run, kept, loop.done ready, remaining, appended,
            remainder_after layout lane bound tail fits (by omega) debit intact cur seg availAt bitsAt⟩
        · rw [if_neg stop] at run
          rw [if_neg stop]
          have full : min n l.avail = l.avail := by omega
          rw [full, Nat.sub_self, if_pos rfl] at cur
          unfold count at reserve
          rw [full] at ready remaining appended reserve intact
          have same (p : Nat) (hp : Readable sp lit dst capacity p) : a p = m p := by
            obtain ⟨_, rec', out⟩ := hp
            exact kept p (by omega) (by omega)
          have rest := tail.tail_after layout idx (by omega) intact
          have next := layout.rest l.avail (by omega)
          rw [Nat.sub_self, nextAvail, if_pos rfl] at ready
          obtain ⟨j', u, b, enough, frame, ran, outside, model⟩ :=
            ih (fuel := j) mid ready next (by omega) (table.same layout same) rest (by omega)
              (by omega) (by omega) seg cur remaining (by omega)
          rw [full]
          refine ⟨j', u, b, enough, frame, run.trans ran, ?_, ?_⟩
          · intro p d h
            exact (outside p (by omega) h).trans (kept p d h)
          · cases decode : LiteralSource.copy mid (n-l.avail) (ls.map (Lane.literal tree)) with
            | none => rw [decode] at model; exact model
            | some pair =>
              obtain ⟨out, rest'⟩ := pair
              rw [decode] at model
              obtain ⟨ok, final, bytes, suffix⟩ := model
              have joined := appended.join bytes (by
                intro i hi
                exact outside _ (by omega) (by omega))
              rw [Nat.add_sub_of_le (by omega : l.avail ≤ n)] at joined
              rw [show left-l.avail-(n-l.avail) = left-n by omega] at final suffix
              rw [show dst+l.avail+(n-l.avail) = dst+n by omega,
                show capacity-l.avail-(n-l.avail) = capacity-n by omega] at suffix
              exact ⟨ok, final, joined, suffix.cons l⟩

end StreamLoop
end RegScript.RVCopyLiterals
