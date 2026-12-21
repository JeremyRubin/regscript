import RegScript.RV.Copy.Layout

namespace RegScript.RVCopyLiterals
open RV64

set_option maxRecDepth 8192

/-- Invariant at the head of the outer loop, before selecting the
number of bytes to consume from the current Huffman stream. -/
structure Ready (r s : Registers) (sp f lit dst n avail : Nat) : Prop where
  cursor : Cursor r sp lit n s
  count : s 6 = avail
  flag : s 10 = 1
  header : s 11 = f
  out : s 12 = dst
  small : s 13 = 63
  bits : s 14 = 64
  offset : s 15 = 4096
  width : s 16 = 8

private def initRegs (m : Alu) (s : Registers) (avail : Nat) :=
  let t := put (put s 6 (m.signed 32 avail)) 13 (m.plus 0 63)
  put (put (put t 14 (m.plus 0 64)) 15 4096) 16 (m.plus 0 8)

private theorem init_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+6) 31 s =
      .read 4 (m.plus (s 9) 88) fun avail =>
        execute m code k 55 (initRegs m s avail) := by rfl

theorem drive_coded_start {r : Registers} {mem : RAM} {sp f lit dst n avail kind : Nat}
    (k : Nat) (stack : Stack r sp) (header : r 10 = f) (ptr : r 11 = lit)
    (out : r 12 = dst) (len : r 13 = n) (pos : 0 < n)
    (record : lit+92 ≤ 2^64) (away : lit+92 ≤ sp ∨ sp+64 ≤ lit)
    (mode : readLE mem 4 (lit+8) = kind) (compressed : kind = 2 ∨ kind = 3)
    (atStream : readLE mem 4 (lit+88) = avail) (small : avail < 2^31) :
    ∃ s, (linked copyLiteralsBytes (k+22) r).drive mem =
        (execute rv code k 55 s).drive (savedRam r sp mem) ∧
      Ready r s sp f lit dst n avail := by
  let t := args rv (put r 2 sp) kind
  let u := nonraw rv t
  have same (p : Nat) (hp : p < sp ∨ sp+64 ≤ p) : savedRam r sp mem p = mem p :=
    saves_outside _ _ _ _ hp
  have first : readLE (savedRam r sp mem) 4 (lit+8) = kind :=
    (read_same _ _ fun p _ _ => same p (by omega)).trans mode
  have loaded : readLE (savedRam r sp mem) 4 (lit+88) = avail :=
    (read_same _ _ fun p _ _ => same p (by omega)).trans atStream
  have addr : rv.plus (put r 2 sp 11) 8 = lit+8 := by
    change rv.plus (r 11) 8 = _
    rw [ptr, plus_fits (by omega)]
  have litPtr : u 9 = lit := (move (stack.fits 11)).trans ptr
  have count : u 8 = n := (move (stack.fits 13)).trans len
  have loadedKind : t 13 ≠ rv.plus 0 1 := by
    change rv.signed 32 kind ≠ rv.plus 0 1
    rcases compressed with rfl | rfl <;> decide
  refine ⟨initRegs rv u avail, ?_, ⟨⟨?_, count, litPtr⟩, ?_, rfl,
    (move (stack.fits 10)).trans header, out, rfl, rfl, rfl, rfl⟩⟩
  · unfold savedRam at first loaded
    unfold u t at count litPtr
    rw [enter stack (k+14), choose rv _ (k+10), addr, Trace.drive, first]
    rw [if_neg (by rcases compressed with rfl | rfl <;> decide),
      select_kind rv _ (k+7), if_pos loadedKind, coded rv _ (k+6), count, if_neg (by omega),
      init_step rv _ k, litPtr, plus_fits (by omega), Trace.drive, loaded]
    rfl
  · have frame : Frame r sp u := ((Frame.enter r sp).args kind).nonraw
    unfold initRegs
    repeat first | exact frame | refine Frame.write ?_ (by decide)
  · exact if_pos small

theorem reject (s : Registers) (k : Nat) :
    execute rv code (k+1) 153 s = execute rv code k 154 (put s 10 0) := by rfl

end RegScript.RVCopyLiterals
