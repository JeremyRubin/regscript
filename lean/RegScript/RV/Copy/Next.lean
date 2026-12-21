import RegScript.RV.Copy.Dispatch
import RegScript.RV.Copy.Region

/-! A coded literal request may finish mid-stream, exactly at a stream
boundary, or with invalid leftover bits. Only a clean boundary advances
the stream selector and installs the next available count. -/
namespace RegScript.RVCopyLiterals
open RV64

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable (exit : Nat → Nat → Registers → Trace)

private theorem reload_step (m : Alu) (s : Registers) (k : Nat) :
    trailerRegion m exit (k+1) 141 s =
      .read 4 (m.plus (s 9) 88) fun available =>
        trailerRegion m exit k 142 (put s 7 (m.signed 32 available)) := by rfl

private theorem end_step (m : Alu) (s : Registers) (k : Nat) :
    trailerRegion m exit (k+3) 142 s =
      if s 7 ≠ 0 then trailerRegion m exit (k+2) 52 s else
      .read 4 (m.plus (s 5) 24) fun bits =>
        let t := put s 5 (m.signed 32 bits)
        if m.signed 32 bits ≠ 0 then trailerRegion m exit k 153 t
        else trailerRegion m exit k 145 t := by rfl

private def entering (m : Alu) (s : Registers) (stream segment left : Nat) :=
  let t := put (put (put s 6 (m.signed 32 stream)) 7 (m.signed 32 segment)) 5 (m.signed 32 left)
  put t 6 (m.plus (m.signed 32 stream) 1)

private theorem enter_step (m : Alu) (s : Registers) (k : Nat) :
    trailerRegion m exit (k+8) 145 s =
      .read 4 (m.plus (s 9) 80) fun stream =>
      .read 4 (m.plus (s 9) 84) fun segment =>
      .read 4 (m.plus (s 9) 12) fun left =>
        let t := entering m s stream segment left
        .write 4 (m.plus (s 9) 80) (m.low (m.plus (m.signed 32 stream) 1)) <|
        if m.signed 32 segment < m.signed 32 left then trailerRegion m exit (k+2) 51 t
        else trailerRegion m exit k 51 (put t 7 (m.plus (m.signed 32 left) 0)) := by rfl

/-- On a clean boundary the stream advances and the continuation writes
the new availability count before rejoining the request loop. -/
def StoresNext (run : Nat → Nat → Registers → Trace) : Prop :=
  ∀ (s : Registers) (k : Nat), trailerRegion rv run (k+1) 51 s =
    .write 4 (rv.plus (s 9) 88) (rv.low (s 7)) (trailerRegion rv run k 52 s)

private theorem store_step : StoresNext (execute rv code) := by
  intro s k
  rw [trailerRegion_code]
  rfl

private theorem failure_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+1) 153 s = execute m code k 154 (put s 10 (m.plus 0 0)) := by rfl

private theorem finish_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+3) 52 s =
      let pending := m.subWord (s 8) (s 17)
      let t := put (put s 8 pending) 6 (m.plus (s 7) 0)
      if pending = 0 then execute m code k 154 t else execute m code k 55 t := by rfl

/-- Registers and fields after the literal count and bit debits.
Available and left count the bytes that still remain after this piece. -/
structure NextState (s : Registers) (m : RAM)
    (lit stream pending count avail segment left bits : Nat) : Prop where
  ptr : s 9 = lit
  cursor : s 5 = lit+16*stream
  request : s 8 = pending
  taken : s 17 = count
  record : lit+92 ≤ 2^64
  index : stream < 4
  within : count ≤ pending
  small : pending < 2^31
  available : avail < 2^31
  width : segment < 2^31
  remaining : left < 2^31
  streamAt : readLE m 4 (lit+80) = stream
  segmentAt : readLE m 4 (lit+84) = segment
  availAt : readLE m 4 (lit+88) = avail
  leftAt : readLE m 4 (lit+12) = left
  bitsAt : readLE m 4 (lit+16*stream+24) = bits

def nextMem (m : RAM) (lit stream avail segment left : Nat) : RAM :=
  if avail = 0 then storeLE (storeLE m 4 (lit+80) (stream+1)) 4 (lit+88) (min segment left)
  else m

def nextAvail (avail segment left : Nat) := if avail = 0 then min segment left else avail

private def Stable (s t : Registers) : Prop := ∀ i, i ∉ [5,6,7] → t i = s i

private theorem Stable.refl (s : Registers) : Stable s s := fun _ _ => rfl

private theorem Stable.write {s t : Registers} {i v : Nat} (kept : Stable s t)
    (scratch : i ∈ [5,6,7]) : Stable s (put t i v) := by
  intro j live
  rw [put, if_neg (fun h : j = i => live (h.symm ▸ scratch)), kept j live]

variable {s : Registers} {m : RAM} {lit stream pending count avail segment left bits : Nat}

private theorem reload (k : Nat) (state : NextState s m lit stream pending count avail segment left bits) :
    (trailerRegion rv exit (k+1) 141 s).drive m =
      (trailerRegion rv exit k 142 (put s 7 avail)).drive m ∧
    NextState (put s 7 avail) m lit stream pending count avail segment left bits := by
  have record := state.record
  have signed : rv.signed 32 avail = avail := if_pos state.available
  refine ⟨?_, ⟨state.ptr, state.cursor, state.request, state.taken, state.record,
    state.index, state.within, state.small, state.available, state.width, state.remaining,
    state.streamAt, state.segmentAt, state.availAt, state.leftAt, state.bitsAt⟩⟩
  rw [reload_step, state.ptr, plus_fits (by omega), Trace.drive, state.availAt, signed]

private theorem finish_next {t : Registers} {after : RAM} {available : Nat} (k : Nat)
    (state : NextState s m lit stream pending count avail segment left bits)
    (kept : Stable s t) (ready : t 7 = available) (small : available < 2^31) :
    ∃ u, (execute rv code (k+3) 52 t).drive after =
        (execute rv code k (if pending = count then 154 else 55) u).drive after ∧
      u 8 = pending-count ∧ u 6 = available ∧ u 10 = s 10 ∧
      ∀ i, i ∉ [5,6,7,8,10] → u i = s i := by
  have fit := state.within
  have enough := state.small
  have sub : rv.subWord (t 8) (t 17) = pending-count := by
    rw [kept 8 (by decide), state.request, kept 17 (by decide), state.taken]
    change subw pending count = _
    unfold subw sx
    split <;> omega
  refine ⟨put (put t 8 (pending-count)) 6 available, ?_, rfl, rfl,
    kept 10 (by decide), ?_⟩
  · rw [finish_step, sub, ready, move (by omega)]
    dsimp only
    by_cases done : pending = count
    · rw [if_pos (by omega : pending-count = 0), if_pos done]
    · rw [if_neg (by omega : ¬pending-count = 0), if_neg done]
  · intro i live
    simp at live
    rw [put, if_neg (by omega), put, if_neg (by omega), kept i (by simp; omega)]

private theorem enter_drive (store : StoresNext exit) {u : Registers} (k : Nat)
    (state : NextState s m lit stream pending count avail segment left bits)
    (prior : Stable s u) (empty : avail = 0) :
    ∃ j t, k ≤ j ∧ (trailerRegion rv exit (k+9) 145 u).drive m =
        (trailerRegion rv exit j 52 t).drive (nextMem m lit stream avail segment left) ∧
      t 7 = nextAvail avail segment left ∧ Stable s t := by
  have record := state.record
  have index := state.index
  have width := state.width
  have remaining := state.remaining
  have addr (i : Nat) (h : i ≤ 88) : rv.plus (u 9) i = lit+i := by
    rw [prior 9 (by decide), state.ptr, plus_fits (by omega)]
  have inc : rv.low (rv.plus (rv.signed 32 stream) 1) = stream+1 := by
    rw [show rv.signed 32 stream = stream from if_pos (by omega), plus_fits (by omega)]
    exact Nat.mod_eq_of_lt (by omega : stream+1 < 2^32)
  have seg : rv.signed 32 segment = segment := if_pos width
  have rem : rv.signed 32 left = left := if_pos remaining
  let v := entering rv u stream segment left
  have kept : Stable s v := by
    unfold v entering
    repeat first | exact prior | refine Stable.write ?_ (by decide)
  rw [enter_step exit rv u (k+1), addr 80 (by decide), addr 84 (by decide), addr 12 (by decide),
    Trace.drive, state.streamAt, Trace.drive, state.segmentAt, Trace.drive, state.leftAt]
  dsimp only
  rw [inc, Trace.drive, seg, rem, nextMem, if_pos empty, nextAvail, if_pos empty]
  have atAvail : rv.plus (v 9) 88 = lit+88 := addr 88 (by decide)
  by_cases shorter : segment < left
  · refine ⟨k+2, v, by omega, ?_, ?_, kept⟩
    · have n : rv.low (v 7) = segment := by
        change rv.low (rv.signed 32 segment) = _
        rw [seg]
        exact Nat.mod_eq_of_lt (by omega : segment < 2^32)
      rw [if_pos shorter, store v (k+2), atAvail, n, Trace.drive,
        Nat.min_eq_left (by omega)]
    · rw [Nat.min_eq_left (by omega)]
      exact seg
  · let w := put v 7 left
    refine ⟨k, w, by omega, ?_, ?_, kept.write (by decide)⟩
    · have a : rv.plus (w 9) 88 = lit+88 := atAvail
      have n : rv.low (w 7) = left := Nat.mod_eq_of_lt (by omega : left < 2^32)
      rw [if_neg shorter, move (by omega), store w k, a, n, Trace.drive,
        Nat.min_eq_right (by omega)]
    · rw [Nat.min_eq_right (by omega)]
      rfl

private theorem reach_latch (store : StoresNext exit) (k : Nat)
    (state : NextState s m lit stream pending count avail segment left bits)
    (loaded : s 7 = avail) (ok : avail ≠ 0 ∨ bits = 0) :
    ∃ j t, k ≤ j ∧ (trailerRegion rv exit (k+12) 142 s).drive m =
        (trailerRegion rv exit j 52 t).drive (nextMem m lit stream avail segment left) ∧
      t 7 = nextAvail avail segment left ∧ Stable s t := by
  rw [end_step exit rv s (k+9), loaded]
  by_cases empty : avail = 0
  case neg =>
    rw [if_pos empty, nextMem, if_neg empty, nextAvail, if_neg empty]
    exact ⟨k+11, s, by omega, rfl, loaded, .refl _⟩
  have record := state.record
  have index := state.index
  have zero : bits = 0 := ok.resolve_left (fun h => h empty)
  have pos : rv.plus (s 5) 24 = lit+16*stream+24 := by
    rw [state.cursor, plus_fits (by omega)]
  rw [if_neg (fun h => h empty), pos, Trace.drive, state.bitsAt, zero]
  dsimp only
  rw [if_neg (by decide : ¬rv.signed 32 0 ≠ 0)]
  exact enter_drive exit store k state ((Stable.refl s).write (by decide)) empty

/-- Advance to the latch, reusing the current stream if it still has
literals. The returned register contains the next available count. -/
theorem drive_latch (store : StoresNext exit) (k : Nat)
    (state : NextState s m lit stream pending count avail segment left bits)
    (ok : avail ≠ 0 ∨ bits = 0) :
    ∃ j t, k ≤ j ∧ (trailerRegion rv exit (k+13) 141 s).drive m =
        (trailerRegion rv exit j 52 t).drive (nextMem m lit stream avail segment left) ∧
      t 7 = nextAvail avail segment left ∧ ∀ i, i ∉ [5,6,7] → t i = s i := by
  obtain ⟨step, fresh⟩ := reload exit (k+12) state
  obtain ⟨j, t, fuel, run, ready, keep⟩ := reach_latch exit store k fresh rfl ok
  refine ⟨j, t, fuel, step.trans run, ready, ?_⟩
  intro i stable
  rw [keep i stable, put, if_neg (by simp at stable; omega)]

/-- Entry at word 142 also covers an empty stream that bypasses
the Huffman loop entirely. -/
theorem drive_next_loaded (k : Nat)
    (state : NextState s m lit stream pending count avail segment left bits)
    (loaded : s 7 = avail) (ok : avail ≠ 0 ∨ bits = 0) :
    ∃ j t, k ≤ j ∧ (execute rv code (k+15) 142 s).drive m =
        (execute rv code j (if pending = count then 154 else 55) t).drive
          (nextMem m lit stream avail segment left) ∧
      t 8 = pending-count ∧ t 6 = nextAvail avail segment left ∧ t 10 = s 10 ∧
      ∀ i, i ∉ [5,6,7,8,10] → t i = s i := by
  obtain ⟨j, t, ge, run, ready, kept⟩ :=
    reach_latch (execute rv code) store_step (k+3) state loaded ok
  rw [trailerRegion_code] at run
  obtain ⟨fuel, rfl⟩ : ∃ b, j = b+3 := ⟨j-3, by omega⟩
  have small : nextAvail avail segment left < 2^31 := by
    unfold nextAvail
    have := state.width
    split <;> first | exact state.available | omega
  obtain ⟨u, step, done⟩ := finish_next (after := nextMem m lit stream avail segment left)
    fuel state kept ready small
  exact ⟨fuel, u, by omega, run.trans step, done⟩

theorem drive_next (k : Nat)
    (state : NextState s m lit stream pending count avail segment left bits)
    (ok : avail ≠ 0 ∨ bits = 0) :
    ∃ j t, k ≤ j ∧ (execute rv code (k+16) 141 s).drive m =
        (execute rv code j (if pending = count then 154 else 55) t).drive
          (nextMem m lit stream avail segment left) ∧
      t 8 = pending-count ∧ t 6 = nextAvail avail segment left ∧ t 10 = s 10 ∧
      ∀ i, i ∉ [5,6,7,8,10] → t i = s i := by
  obtain ⟨step, fresh⟩ := reload (execute rv code) (k+15) state
  rw [trailerRegion_code] at step
  obtain ⟨j, t, fuel, run, request, ready, flag, keep⟩ := drive_next_loaded k fresh rfl ok
  refine ⟨j, t, fuel, step.trans run, request, ready, flag, ?_⟩
  intro i stable
  rw [keep i stable, put, if_neg (by simp at stable; omega)]

/-- A spent stream with leftover bits reaches the failure branch before
the stream selector or any other byte of RAM can change. -/
theorem drive_overrun (k : Nat)
    (state : NextState s m lit stream pending count avail segment left bits)
    (empty : avail = 0) (extra : bits ≠ 0) :
    ∃ t, (trailerRegion rv exit (k+4) 141 s).drive m =
        (trailerRegion rv exit k 153 t).drive m ∧
      ∀ i, i ∉ [5,7] → t i = s i := by
  obtain ⟨step, fresh⟩ := reload exit (k+3) state
  let t := put s 7 avail
  have record := state.record
  have index := state.index
  have pos : rv.plus (t 5) 24 = lit+16*stream+24 := by
    unfold t
    rw [fresh.cursor, plus_fits (by omega)]
  have bad : rv.signed 32 bits ≠ 0 := by
    change sx 32 bits ≠ 0
    unfold sx
    split <;> omega
  refine ⟨put t 5 (rv.signed 32 bits), ?_, ?_⟩
  · rw [step, end_step exit rv t k, if_neg (show ¬ t 7 ≠ 0 from fun h => h empty),
      pos, Trace.drive, state.bitsAt]
    dsimp only
    rw [if_pos bad]
  · intro i stable
    simp at stable
    simp [t, put, stable]

theorem drive_leftover (k : Nat)
    (state : NextState s m lit stream pending count avail segment left bits)
    (empty : avail = 0) (extra : bits ≠ 0) :
    ∃ t, (execute rv code (k+5) 141 s).drive m = (execute rv code k 154 t).drive m ∧
      t 10 = 0 ∧ ∀ i, i ∉ [5,7,10] → t i = s i := by
  obtain ⟨t, run, keep⟩ := drive_overrun (execute rv code) (k+1) state empty extra
  rw [trailerRegion_code, failure_step] at run
  refine ⟨put t 10 0, run, rfl, ?_⟩
  intro i stable
  simp at stable
  rw [put, if_neg (by omega), keep i (by simp; omega)]

end RegScript.RVCopyLiterals
