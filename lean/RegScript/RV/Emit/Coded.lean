import RegScript.RV.Emit.Repeat

namespace RegScript.RVEmitLiterals
open RV64 RV64.FullFrame
open RVCopyLiterals (plus_fits)

set_option maxRecDepth 16384
set_option maxHeartbeats 600000

/-- Contiguous Huffman loop at word 249. The wide load uses x19 and
x20 as scratch. Success is reinstalled at the end of each stream. -/
structure Ready (r s : Registers) (sp lit dst pending avail : Nat) : Prop where
  frame : Frame r sp s
  count : s 8 = pending
  ptr : s 9 = lit
  header : s 18 = r 10
  out : s 10 = dst
  small : s 11 = 63
  bits : s 12 = 64
  offset : s 13 = 4096
  width : s 14 = 8
  available : s 17 = avail
  done : pending = 0 → s 20 = 1

private def initRegs (m : Alu) (s : Registers) (avail : Nat) :=
  let t := put (put s 17 (m.signed 32 avail)) 11 (m.plus 0 63)
  put (put (put t 12 (m.plus 0 64)) 13 4096) 14 (m.plus 0 8)

private theorem init_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+6) 238 s =
      .read 4 (m.plus (s 9) 88) fun avail =>
        execute m code k 249 (initRegs m s avail) := by rfl

theorem drive_coded_start {r : Registers} {m : RAM}
    {sp out lit base pos n kind avail : Nat} (k : Nat)
    (h : Contiguous r m sp out lit base pos n kind)
    (record : lit+92 ≤ 2^64) (away : lit+92 ≤ sp ∨ sp+112 ≤ lit)
    (separate : lit+92 ≤ out ∨ out+24 ≤ lit) (compressed : kind = 2 ∨ kind = 3)
    (atStream : readLE m 4 (lit+88) = avail) (small : avail < 2^31) :
    ∃ s, (linked emitLiteralsBytes (k+37) r).drive m =
        (execute rv code k 249 s).drive (advanced r sp m out pos n) ∧
      Ready r s sp lit (base+pos) n avail := by
  obtain ⟨s, start, cursor, dest, mode, header⟩ := h.chosen (k+6+2)
  have tag : rv.signed 32 kind ≠ 0 ∧ rv.signed 32 kind ≠ rv.plus 0 1 := by
    rcases compressed with rfl | rfl <;> decide
  rw [if_neg tag.1] at start
  let t := put s 12 (rv.plus 0 1)
  have addr : rv.plus (t 9) 88 = lit+88 := by
    change rv.plus (s 9) 88 = _
    rw [cursor.ptr, plus_fits (by omega)]
  have loaded : readLE (advanced r sp m out pos n) 4 (lit+88) = avail := by
    refine Eq.trans (read_same _ _ ?_) atStream
    intro p lo hi
    rw [advanced, store_outside _ _ _ _ _ (by omega)]
    exact saves_outside _ _ _ _ (by omega)
  refine ⟨initRegs rv t avail, ?_, ?_, cursor.count, cursor.ptr, header, dest,
    rfl, rfl, rfl, rfl, if_pos small, fun _ => cursor.success⟩
  · rw [start, select_kind rv _ (k+6)]
    dsimp only
    rw [mode, if_pos tag.2, init_step rv _ k, addr, Trace.drive, loaded]
  · unfold initRegs t
    repeat first | exact cursor.frame | refine Frame.write ?_ (by decide)

/-- Bit overdraw and leftover stream bits share this failure branch.
Any position and output writes already made remain observable. -/
theorem drive_reject {r s : Registers} {sp : Nat} {m after : RAM}
    (k : Nat) (stack : Stack r sp) (frame : Frame r sp s) (saved : Saved r sp m after) :
    let run := (execute rv code (k+18) 347 s).drive after
    Returned r 0 run.1 ∧ run.2 = after := by
  have fail (a : Alu) (u : Registers) (j : Nat) :
      execute a code (j+2) 347 u = execute a code j 360 (put u 20 (a.plus 0 0)) := by rfl
  rw [fail rv _ (k+16)]
  exact drive_leave (k := k) (s := put s 20 (rv.plus 0 0))
    stack (frame.write (by decide)) rfl (by decide) saved

end RegScript.RVEmitLiterals
