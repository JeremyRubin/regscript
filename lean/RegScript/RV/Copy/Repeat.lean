import RegScript.RV.Copy.Layout

namespace RegScript.RVCopyLiterals
open RV64

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

private def fillArgs (m : Alu) (s : Registers) (src byte : Nat) :=
  let a := put (put s 10 src) 11 byte
  let shifted := m.left (s 8) 32
  let count := m.right shifted 32
  let a := put (put a 13 shifted) 13 count
  let a := put (put a 10 (m.plus (s 12) 0)) 12 (m.plus count 0)
  put (put a 1 (auipc (address 21) 8192)) 1 (address 23)

private theorem memset (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+8) 15 s =
      .read 8 (m.plus (s 9) 0) fun src =>
      .read 1 (m.plus src 0) fun byte =>
      dispatch code.length (jalrTarget (auipc (address 21) 8192) (2^64-80))
        (fillArgs m s src byte) (execute m code k) := by rfl

private theorem transfer (a : Registers) (next : Nat → Registers → Trace) :
    dispatch code.length (jalrTarget (auipc (address 21) 8192) (2^64-80)) a next =
      .tail 0x12004 a := by
  rw [code_length, show jalrTarget (auipc (address 21) 8192) (2^64-80) = 0x12004 by decide +kernel]
  rfl

private theorem repeat_args {r s : Registers} {f lit n src dst left : Nat}
    (cursor : Cursor r f lit n s) (dest : s 12 = dst) (bounds : Bounds lit f n left)
    (fits : dst < 2^64) (byte : Nat) :
    let a := fillArgs rv s src byte
    Cursor r f lit n a ∧ a 10 = dst ∧ a 12 = n := by
  have small := Nat.lt_of_le_of_lt bounds.enough bounds.small
  refine ⟨⟨?_, cursor.count, cursor.ptr⟩, ?_, ?_⟩
  · unfold fillArgs
    repeat first | exact cursor.frame | refine Frame.write ?_ (by decide)
  · change rv.plus (s 12) 0 = _
    rw [dest, move fits]
  · change rv.plus (rv.right (rv.left (s 8) 32) 32) 0 = _
    rw [cursor.count, extend_count small, move (by omega)]

theorem drive_fill {host : Host} {r : Registers} {m : RAM} {f lit dst n left src : Nat}
    (valid : host.Valid (r 1)) (h : Input r m f lit dst n left src 1) :
    let run := serve host (r 1) ((linked copyLiteralsBytes 23 r).drive m)
    Returned r 1 run.1 ∧
      run.2 = storeLE (fill (savedRam r f m) src dst n) 4 (lit+12) (left-n) := by
  obtain ⟨s, start, cursor, dest, mode, _⟩ := h.chosen 11
  rw [if_neg (by decide)] at start
  let t := nonraw rv s
  have next : Cursor r f lit n t := ⟨cursor.frame.nonraw, cursor.count, cursor.ptr⟩
  have space := h.bounds.valid
  have fits : src < 2^64 := h.source ▸ read_fits m 8 lit
  let mem := savedRam r f m
  let a := fillArgs rv t src (mem src).toNat
  have args : Cursor r f lit n a ∧ a 10 = dst ∧ a 12 = n :=
    repeat_args next dest h.bounds h.dstFits _
  dsimp only
  rw [start, select_kind rv _ 8, mode, if_neg (by decide), memset rv _ 0]
  have addr : rv.plus (nonraw rv s 9) 0 = lit := by
    change rv.plus (s 9) 0 = lit
    rw [cursor.ptr, move (by omega)]
  rw [addr, Trace.drive, h.source_saved]
  simp only [move fits, transfer, Trace.drive, byte_read]
  rw [serve_fill (a := a) (src := src) mem valid rfl args.2.1 rfl args.2.2 h.room]
  have intact := h.intact (after := fill mem src dst n) (by
    intro p away
    exact if_neg (by omega))
  exact finish_count h.stack (args.1.host (valid.safe a _)) h.bounds intact.1 intact.2.1

end RegScript.RVCopyLiterals
