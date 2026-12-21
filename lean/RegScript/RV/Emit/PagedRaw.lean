import RegScript.RV.Emit.Host
import RegScript.RV.Emit.Loop
import RegScript.RV.Copy.Plain

namespace RegScript.RVEmitLiterals
open RV64 FourHNative
open RVCopyLiterals (Host byte_copy byte_read move plus_fits)

set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {r s : Registers} {m : RAM} {f out lit remaining n left src dst : Nat}

theorem Loop.scratch (loop : Loop r f out lit remaining s) {i v : Nat}
    (scratch : i = 1 ∨ volatile i = true) :
    Loop r f out lit remaining (put s i v) := by
  apply loop.keep
  intro j link stable _
  rw [put, if_neg (by intro eq; subst i; simp [link, stable] at scratch)]

private theorem debit_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 203 s =
      .read 4 (a.plus (s 9) 12) fun left =>
        let next := a.subWord (a.signed 32 left) (s 20)
        .write 4 (a.plus (s 9) 12) (a.low next)
          (execute a code k 206 (put (put s 10 (a.signed 32 left)) 10 next)) := by rfl

/-- Both raw and repeated literals debit exactly the emitted piece.
The page visitor still needs its length in x20. -/
theorem drive_debit (k : Nat) (loop : Loop r f out lit remaining s) (piece : s 20 = n)
    (enough : n ≤ left) (small : left < 2^31) (record : lit+16 ≤ 2^64)
    (count : readLE m 4 (lit+12) = left) :
    ∃ t, (execute rv code (k+3) 203 s).drive m =
        (execute rv code k 206 t).drive (storeLE m 4 (lit+12) (left-n)) ∧
      Loop r f out lit remaining t ∧ t 20 = n := by
  have sub : rv.subWord (rv.signed 32 left) n = left-n := by
    change subw (sx 32 left) n = _
    rw [sx, if_pos (by omega), subw, sx, if_pos (by omega)]
    omega
  have low : rv.low (left-n) = left-n := Nat.mod_eq_of_lt (by omega)
  refine ⟨put (put s 10 (rv.signed 32 left)) 10 (left-n), ?_,
    (loop.scratch (by decide)).scratch (by decide), piece⟩
  rw [debit_step, loop.ptr, plus_fits (by omega), Trace.drive, count]
  dsimp only
  rw [piece, sub, low, Trace.drive]

private theorem pointer_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 200 s =
      .read 8 (a.plus (s 9) 0) fun src =>
        let next := a.plus src (s 10)
        .write 8 (a.plus (s 9) 0) next
          (execute a code k 203 (put (put s 11 src) 10 next)) := by rfl

private theorem drive_pointer (k : Nat) (loop : Loop r f out lit remaining s)
    (piece : s 20 = n) (step : s 10 = n) (enough : n ≤ left) (small : left < 2^31)
    (record : lit+16 ≤ 2^64) (input : src+n < 2^64)
    (source : readLE m 8 lit = src) (count : readLE m 4 (lit+12) = left) :
    ∃ t, (execute rv code (k+6) 200 s).drive m =
        (execute rv code k 206 t).drive (storeLE (storeLE m 8 lit (src+n)) 4 (lit+12) (left-n)) ∧
      Loop r f out lit remaining t ∧ t 20 = n := by
  have next : readLE (storeLE m 8 lit (src+n)) 4 (lit+12) = left :=
    (read_same _ _ fun i _ _ => store_outside _ _ _ _ i (by omega)).trans count
  rw [pointer_step rv s (k+3), loop.ptr, move (by omega), Trace.drive, source]
  dsimp only
  rw [step, plus_fits input, Trace.drive]
  exact drive_debit k (s := put (put s 11 src) 10 (src+n))
    ((loop.scratch (by decide)).scratch (by decide)) piece enough small record next

private theorem raw_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 86 s =
      .read 8 (a.plus (s 9) 0) fun src =>
        if s 20 ≠ s 21 then execute a code k 196 (put s 11 src)
        else execute a code k 88 (put s 11 src) := by rfl

private theorem single_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 88 s =
      .read 1 (a.plus (s 11) 0) fun byte =>
        .write 1 (a.plus (s 10) 0) (a.byte byte)
          (execute a code k 200 (put (put s 11 byte) 10 (a.plus 0 1))) := by rfl

private def copyArgs (a : Alu) (s : Registers) :=
  let t := put s 12 (a.plus (s 20) 0)
  put (put t 1 (auipc (address 197) 8192)) 1 (address 199)

private theorem call_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 196 s =
      dispatch code.length (jalrTarget (auipc (address 197) 8192) (2^64-788))
        (copyArgs a s) (execute a code k) := by rfl

private theorem transfer (s : Registers) (k : Nat) :
    execute rv code (k+3) 196 s = .tail 0x12000 (copyArgs rv s) := by
  rw [call_step, code_length,
    show jalrTarget (auipc (address 197) 8192) (2^64-788) = 0x12000 by decide +kernel]
  rfl

private theorem return_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 199 s = execute a code k 200 (put s 10 (a.plus (s 20) 0)) := by rfl

/-- A one-byte piece uses a load and a store, so its source may alias
the destination. Larger pieces transfer through the linked memcpy
target and reload the source pointer after the host returns. -/
theorem drive_raw {host : Host} (k : Nat) (valid : host.Valid (r 1))
    (loop : Loop r f out lit remaining s) (piece : s 20 = n) (target : s 10 = dst)
    (enough : n ≤ left) (small : left < 2^31) (record : lit+16 ≤ 2^64)
    (room : dst+n ≤ 2^64) (input : src+n < 2^64)
    (apart : n ≠ 1 → dst+n ≤ src ∨ src+n ≤ dst)
    (separate : dst+n ≤ lit ∨ lit+16 ≤ dst)
    (source : readLE m 8 lit = src) (count : readLE m 4 (lit+12) = left) :
    let start := (execute rv code (k+12) 86 s).drive m
    ∃ t, (if n = 1 then start else serve host (k+7) start) =
        (execute rv code k 206 t).drive
          (storeLE (storeLE (copyBytes m src dst n) 8 lit (src+n)) 4 (lit+12) (left-n)) ∧
      Loop r f out lit remaining t ∧ t 20 = n := by
  let after := copyBytes m src dst n
  have same (i : Nat) (lo : lit ≤ i) (hi : i < lit+16) : after i = m i :=
    if_neg (by omega)
  have ptr : readLE after 8 lit = src :=
    (read_same _ _ fun i _ _ => same i (by omega) (by omega)).trans source
  have leftAt : readLE after 4 (lit+12) = left :=
    (read_same _ _ fun i _ _ => same i (by omega) (by omega)).trans count
  let u := put s 11 src
  have fresh : Loop r f out lit remaining u := loop.scratch (by decide)
  dsimp only
  rw [raw_step rv s (k+10), loop.ptr, move (by omega), Trace.drive, source, piece, loop.one]
  by_cases one : n = 1
  · subst one
    have fromPtr : rv.plus (u 11) 0 = src := move (x := src) (by omega)
    have toPtr : rv.plus (u 10) 0 = dst :=
      (move (x := s 10) (by omega)).trans target
    rw [if_pos rfl, if_neg (by decide), single_step rv u (k+6), fromPtr, toPtr,
      Trace.drive, byte_read, Trace.drive, byte_copy]
    exact drive_pointer k (s := put (put u 11 (m src).toNat) 10 (rv.plus 0 1))
      ((fresh.scratch (by decide)).scratch (by decide)) piece rfl enough small record input ptr leftAt
  · rw [if_neg one, if_pos one, transfer u (k+7)]
    simp only [Trace.drive]
    let a := copyArgs rv u
    have args : Loop r f out lit remaining a := by
      unfold a copyArgs
      repeat first | exact fresh | refine Loop.scratch ?_ (by decide)
    have len : a 12 = n := by
      change rv.plus (s 20) 0 = _
      rw [piece, move (by omega)]
    rw [serve_copy (a := a) (pc := 199) (src := src) (k+7) m rfl (by decide)
      target rfl len room input (apart one), return_step rv _ (k+6)]
    have restore := valid.safe a after
    have size : host a after 20 = n := (restore 20 (by decide) rfl).trans piece
    rw [size, move (by omega)]
    exact drive_pointer k (s := put (host a after) 10 n) ((args.host restore).scratch (by decide))
      size rfl enough small record input ptr leftAt

/-- Extra fuel before a host call cannot change its target or arguments.
The outer page loop and the local copy proof may enter with different
remaining budgets. -/
theorem raw_call (loop : Loop r f out lit remaining s) (piece : s 20 = n)
    (many : n ≠ 1) (record : lit+16 ≤ 2^64) (source : readLE m 8 lit = src) :
    ∃ a, ∀ k, (execute rv code (k+5) 86 s).drive m = (.tail 0x12000 a, m) := by
  refine ⟨copyArgs rv (put s 11 src), ?_⟩
  intro k
  rw [raw_step rv s (k+3), loop.ptr, move (by omega), Trace.drive, source,
    piece, loop.one, if_pos many, transfer]
  rfl

end RegScript.RVEmitLiterals
