import RegScript.RV.Copy.Layout

namespace RegScript.RVCopyLiterals
open RV64 FourHNative

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

private theorem plain (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+3) 24 s =
      .read 8 (m.plus (s 9) 0) fun src =>
        let t := put (put s 11 src) 18 (m.plus 0 1)
        if s 8 ≠ m.plus 0 1 then execute m code k 37 t else execute m code k 27 t := by rfl

private theorem single (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+3) 27 s =
      .read 1 (m.plus (s 11) 0) fun byte =>
      .write 1 (m.plus (s 12) 0) (m.byte byte) (execute m code k 43 (put s 10 byte)) := by rfl

private def copyArgs (m : Alu) (s : Registers) :=
  let shifted := m.left (s 8) 32
  let count := m.right shifted 32
  let a := put (put s 10 shifted) 18 count
  let a := put (put a 10 (m.plus (s 12) 0)) 12 (m.plus count 0)
  put (put a 1 (auipc (address 41) 8192)) 1 (address 43)

private theorem memcpy (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+6) 37 s =
      dispatch code.length (jalrTarget (auipc (address 41) 8192) (2^64-164))
        (copyArgs m s) (execute m code k) := by rfl

private theorem transfer (s : Registers) :
    execute rv code 20 37 s = .tail 0x12000 (copyArgs rv s) := by
  rw [memcpy rv _ 14, code_length,
    show jalrTarget (auipc (address 41) 8192) (2^64-164) = 0x12000 by decide +kernel]
  rfl

theorem byte_copy (mem : RAM) (src dst : Nat) :
    storeLE mem 1 dst (rv.byte (mem src).toNat) = copyBytes mem src dst 1 := by
  funext p
  have fits := (mem src).toNat_lt
  have byte : rv.byte (mem src).toNat = (mem src).toNat := Nat.mod_eq_of_lt fits
  by_cases hit : p = dst
  · simp [hit, storeLE, byte, copyBytes]
  · rw [store_outside _ _ _ _ _ (by omega), copyBytes, if_neg (by omega)]

theorem drive_copy {host : Host} {r : Registers} {m : RAM} {f lit dst n left src : Nat}
    (valid : host.Valid (r 1)) (h : Input r m f lit dst n left src 0)
    (fits : src+n < 2^64) (apart : n ≠ 1 → dst+n ≤ src ∨ src+n ≤ dst) :
    let run := serve host (r 1) ((linked copyLiteralsBytes 35 r).drive m)
    Returned r 1 run.1 ∧
      run.2 = storeLE (storeLE (copyBytes (savedRam r f m) src dst n) 8 lit (src+n))
        4 (lit+12) (left-n) := by
  obtain ⟨s, start, cursor, dest, _, _⟩ := h.chosen 23
  rw [if_pos (by decide)] at start
  let t := put (put s 11 src) 18 1
  have next : Cursor r f lit n t :=
    ⟨(cursor.frame.write (by decide)).write (by decide), cursor.count, cursor.ptr⟩
  let mem := savedRam r f m
  have intact := h.intact (after := copyBytes mem src dst n) (by
    intro p away
    exact if_neg (by omega))
  have space := h.bounds.valid
  dsimp only
  rw [start, plain rv _ 20, cursor.ptr, move (by omega), Trace.drive, h.source_saved]
  dsimp only
  rw [cursor.count, show rv.plus 0 1 = 1 by rfl]
  by_cases one : n = 1
  · subst n
    rw [if_neg (by decide), single rv _ 17]
    have toPtr : rv.plus (t 12) 0 = dst := (move (x := s 12) (dest.symm ▸ h.dstFits)).trans dest
    have fromPtr : rv.plus (t 11) 0 = src := move (x := src) (by omega)
    rw [fromPtr, toPtr, Trace.drive, byte_read]
    simp only [Trace.drive, byte_copy]
    have result := finish_raw h.stack
      (s := put t 10 (mem src).toNat)
      ⟨next.frame.write (by decide), next.count, next.ptr⟩ h.bounds
      intact.1 intact.2.1 intact.2.2 rfl fits
    rw [serve_done host result.1]
    exact result
  · rw [if_pos one, transfer]
    simp only [Trace.drive]
    let a := copyArgs rv t
    have args : Cursor r f lit n a := by
      refine ⟨?_, next.count, next.ptr⟩
      unfold a copyArgs
      repeat first | exact next.frame | refine Frame.write ?_ (by decide)
    have step : a 18 = n := by
      change rv.right (rv.left (t 8) 32) 32 = _
      rw [next.count, extend_count h.small]
    have count : a 12 = n := by
      change rv.plus (a 18) 0 = n
      rw [step, move (by have := h.small; omega)]
    have toPtr : a 10 = dst := by
      change rv.plus (s 12) 0 = dst
      rw [dest, move h.dstFits]
    rw [serve_copy (a := a) mem valid rfl toPtr rfl count h.room fits (apart one)]
    let after := copyBytes mem src dst n
    have restore := valid.safe a after
    exact finish_raw h.stack (args.host restore) h.bounds intact.1 intact.2.1 intact.2.2
      ((restore 18 (by decide) rfl).trans step) fits

end RegScript.RVCopyLiterals
