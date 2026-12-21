import RegScript.RV.Emit.Start

namespace RegScript.RVEmitLiterals
open RV64

set_option maxRecDepth 16384

/-- Registers carried across literal pages. The piece length in x20
is selected anew for each page and must survive that page's calls. -/
structure Loop (r : Registers) (f out lit remaining : Nat) (s : Registers) : Prop where
  frame : Frame r f s
  count : s 8 = remaining
  ptr : s 9 = lit
  source : s 18 = r 10
  output : s 19 = out
  one : s 21 = 1
  threshold : s 22 = 3
  small : s 23 = 63
  bits : s 24 = 64
  offset : s 25 = 4096
  page : s 26 = 2048
  width : s 27 = 8

variable {r s t : Registers} {m after : RAM} {f out lit remaining tape n : Nat}

theorem Loop.keep (loop : Loop r f out lit remaining s)
    (same : ∀ i, i ≠ 1 → volatile i = false → i ≠ 20 → t i = s i) :
    Loop r f out lit remaining t := by
  refine ⟨⟨(same 2 (by decide) rfl (by decide)).trans loop.frame.sp, ?_⟩,
    (same 8 (by decide) rfl (by decide)).trans loop.count,
    (same 9 (by decide) rfl (by decide)).trans loop.ptr,
    (same 18 (by decide) rfl (by decide)).trans loop.source,
    (same 19 (by decide) rfl (by decide)).trans loop.output,
    (same 21 (by decide) rfl (by decide)).trans loop.one,
    (same 22 (by decide) rfl (by decide)).trans loop.threshold,
    (same 23 (by decide) rfl (by decide)).trans loop.small,
    (same 24 (by decide) rfl (by decide)).trans loop.bits,
    (same 25 (by decide) rfl (by decide)).trans loop.offset,
    (same 26 (by decide) rfl (by decide)).trans loop.page,
    (same 27 (by decide) rfl (by decide)).trans loop.width⟩
  intro i hi
  unfold fixed at hi
  exact (same i (by omega) (by simp [volatile]; omega) (by omega)).trans (loop.frame.same _ hi)

theorem Loop.host (loop : Loop r f out lit remaining s) (safe : Restores s t) :
    Loop r f out lit remaining t :=
  loop.keep fun i ne stable _ => safe i ne stable

private def constants (a : Alu) (s : Registers) :=
  let one := a.plus 0 1
  let t := put (put s 21 one) 22 (a.plus 0 3)
  let t := put (put t 23 (a.plus 0 63)) 24 (a.plus 0 64)
  put (put (put t 25 4096) 26 (a.left one 11)) 27 (a.plus 0 8)

private theorem setup_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+8) 22 s = execute a code k 41 (constants a s) := by rfl

/-- A non-null tape selects the paged branch and initializes the
constants shared by destination lookup and Huffman symbol groups. -/
theorem Entry.paged (entry : Entry r m f out lit remaining tape) (k : Nat)
    (paged : tape ≠ 0) :
    ∃ s, (linked emitLiteralsBytes (k+30) r).drive m =
      (execute rv code k 41 s).drive (savedRam r f m) ∧ Loop r f out lit remaining s := by
  obtain ⟨s, run, cursor, source, output⟩ := entry.start (k+8)
  rw [if_neg paged, setup_step] at run
  refine ⟨constants rv s, run, ?_, cursor.count, cursor.ptr, source, output,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold constants
  repeat first | exact cursor.frame | refine Frame.write ?_ (by decide)

private theorem latch (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 39 s =
      let left := a.subWord (s 8) (s 20)
      let t := put s 8 left
      if left = 0 then execute a code k 376 t else execute a code k 41 t := by rfl

private theorem success_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 376 s = execute a code k 360 (put s 20 (a.plus 0 1)) := by rfl

theorem Loop.more (loop : Loop r f out lit remaining s) (k : Nat)
    (piece : s 20 = n) (less : n < remaining) (bound : remaining < 2^31) :
    ∃ t, execute rv code (k+2) 39 s = execute rv code k 41 t ∧
      Loop r f out lit (remaining-n) t := by
  have sub : rv.subWord remaining n = remaining-n := by
    change subw remaining n = _
    rw [subw, sx, if_pos (by omega)]
    omega
  rw [latch, loop.count, piece, sub]
  dsimp only
  rw [if_neg (by omega)]
  exact ⟨put s 8 (remaining-n), rfl, loop.frame.write (by decide), rfl, loop.ptr, loop.source,
    loop.output, loop.one, loop.threshold, loop.small, loop.bits, loop.offset, loop.page, loop.width⟩

/-- The final page takes the success branch at word 376 and reloads
the caller's registers from the original save area. -/
theorem Loop.done (loop : Loop r f out lit remaining s) (k : Nat) (stack : Stack r f)
    (last : s 20 = remaining) (saved : Saved r f m after) :
    let run := (execute rv code (k+20) 39 s).drive after
    Returned r 1 run.1 ∧ run.2 = after := by
  have sub : rv.subWord remaining remaining = 0 := by
    change subw remaining remaining = _
    rw [subw, Nat.add_sub_cancel_left]
    rfl
  rw [latch rv s (k+16+2), loop.count, last, sub]
  dsimp only
  rw [if_pos rfl, success_step rv _ (k+16)]
  exact drive_leave (k := k) (s := put (put s 8 0) 20 (rv.plus 0 1)) stack
    ((loop.frame.write (by decide)).write (by decide)) rfl (by decide) saved

end RegScript.RVEmitLiterals
