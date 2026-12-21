import RegScript.RV.Emit.Frame
import RegScript.RV.Copy.Dispatch

namespace RegScript.RVEmitLiterals
open RV64 RV64.FullFrame
open RVCopyLiterals (move plus_fits)

set_option maxRecDepth 16384
set_option maxHeartbeats 600000

def savedRam (r : Registers) (f : Nat) (m : RAM) := applyStores (saves r f) m

structure Entry (r : Registers) (m : RAM) (f out lit n tape : Nat) : Prop where
  stack : Stack r f
  output : r 11 = out
  literals : r 12 = lit
  length : r 13 = n
  positive : 0 < n
  record : out+24 ≤ 2^64
  separate : out+24 ≤ f ∨ f+112 ≤ out
  schedule : readLE m 8 (out+16) = tape

structure Cursor (r : Registers) (f lit n : Nat) (s : Registers) : Prop where
  frame : Frame r f s
  count : s 8 = n
  ptr : s 9 = lit
  success : s 20 = 1

theorem Cursor.host {r s t : Registers} {f lit n : Nat} (cursor : Cursor r f lit n s)
    (safe : Restores s t) : Cursor r f lit n t :=
  ⟨cursor.frame.host safe, (safe 8 (by decide) rfl).trans cursor.count,
    (safe 9 (by decide) rfl).trans cursor.ptr, (safe 20 (by decide) rfl).trans cursor.success⟩

private def prepared (m : Alu) (s : Registers) (tape : Nat) :=
  let t := put (put s 8 (m.plus (s 13) 0)) 9 (m.plus (s 12) 0)
  put (put (put t 19 (m.plus (s 11) 0)) 18 (m.plus (s 10) 0)) 10 tape

private theorem select_output (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+6) 16 s =
      .read 8 (m.plus (s 11) 16) fun tape =>
        execute m code k (if tape = 0 then 216 else 22) (prepared m s tape) := by
  suffices execute m code (k+6) 16 s =
      .read 8 (m.plus (s 11) 16) fun tape =>
        if tape = 0 then execute m code k 216 (prepared m s tape)
        else execute m code k 22 (prepared m s tape) by
    rw [this]
    congr 1
    funext tape
    split <;> rfl
  rfl

variable {r : Registers} {m : RAM} {f out lit n tape : Nat}

theorem Entry.same (h : Entry r m f out lit n tape) (a w : Nat)
    (lo : out ≤ a) (hi : a+w ≤ out+24) :
    readLE (savedRam r f m) w a = readLE m w a := by
  apply read_same
  intro p low high
  have := h.separate
  exact saves_outside _ _ _ _ (by omega)

theorem Entry.start (h : Entry r m f out lit n tape) (k : Nat) :
    ∃ s, (linked emitLiteralsBytes (k+22) r).drive m =
      (execute rv code k (if tape = 0 then 216 else 22) s).drive (savedRam r f m) ∧
      Cursor r f lit n s ∧ s 18 = r 10 ∧ s 19 = out := by
  let t := put (put r 2 f) 20 (rv.plus 0 1)
  refine ⟨prepared rv t tape, ?_, ⟨?_, (move (h.stack.fits 13)).trans h.length,
    (move (h.stack.fits 12)).trans h.literals, rfl⟩, move (h.stack.fits 10),
    (move (h.stack.fits 11)).trans h.output⟩
  · have addr : rv.plus (t 11) 16 = out+16 := by
      change rv.plus (r 11) 16 = _
      rw [h.output, plus_fits (by have := h.record; omega)]
    have ptr := (h.same (out+16) 8 (by omega) (by omega)).trans h.schedule
    unfold savedRam at ptr
    have nonzero : put r 2 f 13 ≠ 0 := by
      change r 13 ≠ 0
      rw [h.length]
      exact Nat.ne_of_gt h.positive
    rw [enter h.stack (k+6+2), begin_emit rv _ (k+6)]
    dsimp only
    rw [if_neg nonzero, select_output rv _ k, addr, Trace.drive, ptr]
    rfl
  · unfold prepared t
    repeat first | exact Frame.enter _ _ | refine Frame.write ?_ (by decide)

/-- The contiguous branch loads kind and writes the full new position
before entering even the first Huffman group. -/
structure Contiguous (r : Registers) (m : RAM) (f out lit base pos n kind : Nat)
    : Prop extends Entry r m f out lit n 0 where
  startPtr : readLE m 8 out = base
  position : readLE m 4 (out+8) = pos
  limit : pos+n < 2^32
  room : base+pos+n ≤ 2^64
  valid : lit+16 ≤ 2^64
  away : lit+16 ≤ f ∨ f+112 ≤ lit
  separateLit : lit+16 ≤ out ∨ out+24 ≤ lit
  mode : readLE m 4 (lit+8) = kind

def advanced (r : Registers) (f : Nat) (m : RAM) (out pos n : Nat) :=
  storeLE (savedRam r f m) 4 (out+8) (pos+n)

private def ready (m : Alu) (s : Registers) (base pos kind : Nat) :=
  let t := put (put (put s 10 pos) 12 base) 11 (m.signed 32 kind)
  put (put t 13 (m.plus pos (s 8))) 10 (m.plus base pos)

private theorem contiguous (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+7) 216 s =
      .read 4 (m.plus (s 19) 8) fun pos =>
      .read 8 (m.plus (s 19) 0) fun base =>
      .read 4 (m.plus (s 9) 8) fun kind =>
      .write 4 (m.plus (s 19) 8) (m.low (m.plus pos (s 8)))
        (if m.signed 32 kind = 0 then execute m code k 232 (ready m s base pos kind)
         else execute m code k 223 (ready m s base pos kind)) := by rfl

variable {base pos kind : Nat}

theorem Contiguous.chosen (h : Contiguous r m f out lit base pos n kind) (k : Nat) :
    ∃ s, (linked emitLiteralsBytes (k+29) r).drive m =
      (execute rv code k (if rv.signed 32 kind = 0 then 232 else 223) s).drive
        (advanced r f m out pos n) ∧
      Cursor r f lit n s ∧ s 10 = base+pos ∧ s 11 = rv.signed 32 kind ∧ s 18 = r 10 := by
  obtain ⟨s, start, cursor, frame, output⟩ := h.start (k+7)
  have bound := h.record
  have valid := h.valid
  have addr := h.room
  have positive := h.positive
  have newPos : rv.low (pos+n) = pos+n := Nat.mod_eq_of_lt h.limit
  have tag : readLE (savedRam r f m) 4 (lit+8) = kind := by
    refine Eq.trans (read_same _ _ ?_) h.mode
    intro p low high
    have := h.away
    exact saves_outside _ _ _ _ (by omega)
  refine ⟨ready rv s base pos kind, ?_, ⟨?_, cursor.count, cursor.ptr, cursor.success⟩,
    plus_fits (by omega : base+pos < 2^64), rfl, frame⟩
  · rw [if_pos rfl] at start
    rw [start, contiguous rv _ k, output, cursor.ptr, plus_fits (by omega),
      move (by omega), plus_fits (by omega), Trace.drive,
      (h.same (out+8) 4 (by omega) (by omega)).trans h.position,
      Trace.drive, (h.same out 8 (by omega) (by omega)).trans h.startPtr,
      Trace.drive, tag, cursor.count, plus_fits (by have := h.limit; omega : pos+n < 2^64), newPos, Trace.drive]
    split <;> rfl
  · unfold ready
    repeat first | exact cursor.frame | refine Frame.write ?_ (by decide)

end RegScript.RVEmitLiterals
