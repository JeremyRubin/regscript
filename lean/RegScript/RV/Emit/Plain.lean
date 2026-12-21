import RegScript.RV.Emit.Layout
import RegScript.RV.Copy.Plain

namespace RegScript.RVEmitLiterals
open RV64 FourHNative
open RVCopyLiterals (Host byte_copy byte_read extend_count move)

set_option maxRecDepth 16384
set_option maxHeartbeats 600000

private theorem plain (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+3) 232 s =
      .read 8 (m.plus (s 9) 0) fun src =>
        let t := put (put s 11 src) 18 (m.plus 0 1)
        if s 8 ≠ m.plus 0 1 then execute m code k 349 t else execute m code k 235 t := by rfl

private theorem single (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+3) 235 s =
      .read 1 (m.plus (s 11) 0) fun byte =>
      .write 1 (m.plus (s 10) 0) (m.byte byte)
        (execute m code k 354 (put s 11 byte)) := by rfl

private def copyArgs (m : Alu) (s : Registers) :=
  let shifted := m.left (s 8) 32
  let count := m.right shifted 32
  let a := put (put (put s 12 shifted) 18 count) 12 (m.plus count 0)
  put (put a 1 (auipc (address 352) 8192)) 1 (address 354)

private theorem memcpy (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+5) 349 s =
      dispatch code.length (jalrTarget (auipc (address 352) 8192) (2^64-1408))
        (copyArgs m s) (execute m code k) := by rfl

private theorem transfer (s : Registers) :
    execute rv code 25 349 s = .tail 0x12000 (copyArgs rv s) := by
  rw [memcpy rv _ 20, code_length,
    show jalrTarget (auipc (address 352) 8192) (2^64-1408) = 0x12000 by decide +kernel]
  rfl

/-- One byte uses the inline load/store path. Larger requests use
the host copy with the link to word 354. -/
theorem drive_copy {host : Host} {r : Registers} {m : RAM}
    {f out lit base pos n left src : Nat} (valid : host.Valid (r 1))
    (h : Input r m f out lit base pos n left src 0)
    (fits : src+n < 2^64) (apart : n ≠ 1 → base+pos+n ≤ src ∨ src+n ≤ base+pos) :
    let run := serve host 22 ((linked emitLiteralsBytes 57 r).drive m)
    Returned r 1 run.1 ∧
      run.2 = storeLE (storeLE (copyBytes (advanced r f m out pos n) src (base+pos) n)
        8 lit (src+n)) 4 (lit+12) (left-n) := by
  obtain ⟨s, start, cursor, dest, _, _⟩ := h.chosen 28
  rw [if_pos (by decide)] at start
  let t := put (put s 11 src) 18 1
  have next : Cursor r f lit n t :=
    ⟨(cursor.frame.write (by decide)).write (by decide), cursor.count, cursor.ptr, cursor.success⟩
  let mem := advanced r f m out pos n
  have intact := h.intact (after := copyBytes mem src (base+pos) n) (by
    intro p away
    exact if_neg (by omega))
  have space := h.valid
  dsimp only
  rw [start, plain rv _ 25, cursor.ptr, move (by omega), Trace.drive, h.source_saved]
  dsimp only
  rw [cursor.count, show rv.plus 0 1 = 1 by rfl]
  by_cases one : n = 1
  · subst n
    rw [if_neg (by decide), single rv _ 22]
    have toPtr : rv.plus (t 10) 0 = base+pos := by
      change rv.plus (s 10) 0 = _
      rw [dest, move (by have := h.room; omega)]
    have fromPtr : rv.plus (t 11) 0 = src := move (x := src) (by omega)
    rw [fromPtr, toPtr, Trace.drive, byte_read]
    simp only [Trace.drive, byte_copy]
    have result := finish_raw h.stack
      (s := put t 11 (mem src).toNat)
      ⟨next.frame.write (by decide), next.count, next.ptr, next.success⟩ h.bounds
      intact.1 intact.2.1 intact.2.2 rfl fits
    rw [serve_done 22 valid result.1]
    exact result
  · rw [if_pos one, transfer]
    simp only [Trace.drive]
    let a := copyArgs rv t
    have args : Cursor r f lit n a := by
      refine ⟨?_, next.count, next.ptr, next.success⟩
      unfold a copyArgs
      repeat first | exact next.frame | refine Frame.write ?_ (by decide)
    have step : a 18 = n := by
      change rv.right (rv.left (t 8) 32) 32 = _
      rw [next.count, extend_count h.short]
    have count : a 12 = n := by
      change rv.plus (a 18) 0 = n
      rw [step, move (by have := h.short; omega)]
    rw [serve_copy (a := a) (pc := 354) 22 mem rfl (by decide) dest rfl count
      h.room fits (apart one)]
    let after := copyBytes mem src (base+pos) n
    have restore := valid.safe a after
    exact finish_raw h.stack (args.host restore) h.bounds intact.1 intact.2.1 intact.2.2
      ((restore 18 (by decide) rfl).trans step) fits

end RegScript.RVEmitLiterals
