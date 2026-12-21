import RegScript.RV.Emit.PagedRaw

namespace RegScript.RVEmitLiterals
open RV64
open RVCopyLiterals (Host byte_read fill move)

set_option maxRecDepth 16384

private def fillArgs (a : Alu) (s : Registers) (src byte : Nat) :=
  let t := put (put s 11 src) 11 byte
  let t := put t 12 (a.plus (s 20) 0)
  put (put t 1 (auipc (address 83) 8192)) 1 (address 85)

private theorem fill_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+5) 80 s =
      .read 8 (a.plus (s 9) 0) fun src =>
      .read 1 (a.plus src 0) fun byte =>
      dispatch code.length (jalrTarget (auipc (address 83) 8192) (2^64-328))
        (fillArgs a s src byte) (execute a code k) := by rfl

private theorem transfer (a : Registers) (next : Nat → Registers → Trace) :
    dispatch code.length (jalrTarget (auipc (address 83) 8192) (2^64-328)) a next =
      .tail 0x12004 a := by
  rw [code_length, show jalrTarget (auipc (address 83) 8192) (2^64-328) = 0x12004 by decide +kernel]
  rfl

private theorem debit_jump (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 85 s = execute a code k 203 s := by rfl

/-- A repeated piece reads its one source byte before the host fill.
The destination can therefore overlap the source. The return at word
85 debits the literal count without advancing the source pointer. -/
theorem drive_repeat {host : Host} {r s : Registers} {m : RAM}
    {f out lit remaining n left src dst : Nat} (k : Nat) (valid : host.Valid (r 1))
    (loop : Loop r f out lit remaining s) (piece : s 20 = n) (target : s 10 = dst)
    (enough : n ≤ left) (small : left < 2^31) (record : lit+16 ≤ 2^64)
    (room : dst+n ≤ 2^64) (separate : dst+n ≤ lit ∨ lit+16 ≤ dst)
    (source : readLE m 8 lit = src) (count : readLE m 4 (lit+12) = left) :
    ∃ t, serve host (k+4) ((execute rv code (k+9) 80 s).drive m) =
        (execute rv code k 206 t).drive (storeLE (fill m src dst n) 4 (lit+12) (left-n)) ∧
      Loop r f out lit remaining t ∧ t 20 = n := by
  have fits : src < 2^64 := source ▸ read_fits m 8 lit
  let a := fillArgs rv s src (m src).toNat
  have args : Loop r f out lit remaining a := by
    unfold a fillArgs
    repeat first | exact loop | refine Loop.scratch ?_ (by decide)
  have len : a 12 = n := by
    change rv.plus (s 20) 0 = _
    rw [piece, move (by omega)]
  let after := fill m src dst n
  have leftAt : readLE after 4 (lit+12) = left := by
    refine Eq.trans (read_same _ _ ?_) count
    intro i lo hi
    exact if_neg (by omega)
  rw [fill_step rv s (k+4), loop.ptr, move (by omega), Trace.drive, source]
  simp only [move fits, transfer, Trace.drive, byte_read]
  rw [serve_fill (a := a) (pc := 85) (src := src) (k+4) m rfl (by decide)
    target rfl len room, debit_jump rv _ (k+3)]
  have restore := valid.safe a after
  exact drive_debit k (args.host restore) ((restore 20 (by decide) rfl).trans piece)
    enough small record leftAt

/-- The visitor and memory-call dispatcher can use a fixed budget
on reentry, regardless of unused instructions before the fill. -/
theorem repeat_call {r s : Registers} {m : RAM} {f out lit remaining src : Nat}
    (loop : Loop r f out lit remaining s) (record : lit+16 ≤ 2^64)
    (source : readLE m 8 lit = src) :
    ∃ a, ∀ k, (execute rv code (k+5) 80 s).drive m = (.tail 0x12004 a, m) := by
  have fits : src < 2^64 := source ▸ read_fits m 8 lit
  refine ⟨fillArgs rv s src (m src).toNat, ?_⟩
  intro k
  rw [fill_step rv s k, loop.ptr, move (by omega), Trace.drive, source]
  simp only [move fits, transfer, Trace.drive, byte_read]

end RegScript.RVEmitLiterals
