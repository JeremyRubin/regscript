import RegScript.RV.Emit.Layout
import RegScript.RV.Copy.Layout

namespace RegScript.RVEmitLiterals
open RV64
open RVCopyLiterals (Host byte_read extend_count fill move)

set_option maxRecDepth 16384
set_option maxHeartbeats 600000

theorem select_kind (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+2) 223 s =
      let t := put s 12 (m.plus 0 1)
      if s 11 ≠ m.plus 0 1 then execute m code k 238 t else execute m code k 225 t := by rfl

private def fillArgs (m : Alu) (s : Registers) (src byte : Nat) :=
  let a := put (put s 11 src) 11 byte
  let shifted := m.left (s 8) 32
  let a := put (put a 12 shifted) 12 (m.right shifted 32)
  put (put a 1 (auipc (address 229) 8192)) 1 (address 231)

private theorem memset (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+6) 225 s =
      .read 8 (m.plus (s 9) 0) fun src =>
      .read 1 (m.plus src 0) fun byte =>
      dispatch code.length (jalrTarget (auipc (address 229) 8192) (2^64-912))
        (fillArgs m s src byte) (execute m code k) := by rfl

private theorem transfer (a : Registers) (next : Nat → Registers → Trace) :
    dispatch code.length (jalrTarget (auipc (address 229) 8192) (2^64-912)) a next =
      .tail 0x12004 a := by
  rw [code_length, show jalrTarget (auipc (address 229) 8192) (2^64-912) = 0x12004
    by decide +kernel]
  rfl

private theorem rejoin (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+1) 231 s = execute m code k 357 s := by rfl

theorem drive_fill {host : Host} {r : Registers} {m : RAM}
    {f out lit base pos n left src : Nat} (valid : host.Valid (r 1))
    (h : Input r m f out lit base pos n left src 1) :
    let run := serve host 20 ((linked emitLiteralsBytes 37 r).drive m)
    Returned r 1 run.1 ∧
      run.2 = storeLE (fill (advanced r f m out pos n) src (base+pos) n)
        4 (lit+12) (left-n) := by
  obtain ⟨s, start, cursor, dest, mode, _⟩ := h.chosen 8
  rw [if_neg (by decide)] at start
  let t := put s 12 (rv.plus 0 1)
  have space := h.valid
  have fits : src < 2^64 := h.source ▸ read_fits m 8 lit
  let mem := advanced r f m out pos n
  let a := fillArgs rv t src (mem src).toNat
  have args : Cursor r f lit n a := by
    refine ⟨?_, cursor.count, cursor.ptr, cursor.success⟩
    unfold a fillArgs t
    repeat first | exact cursor.frame | refine Frame.write ?_ (by decide)
  have count : a 12 = n := by
    change rv.right (rv.left (s 8) 32) 32 = _
    rw [cursor.count, extend_count h.short]
  have addr : rv.plus (t 9) 0 = lit := by
    change rv.plus (s 9) 0 = lit
    rw [cursor.ptr, move (by omega)]
  dsimp only
  rw [start, select_kind rv _ 6]
  dsimp only
  rw [mode, if_neg (by decide), memset rv _ 0, addr, Trace.drive, h.source_saved]
  simp only [move fits, transfer, Trace.drive, byte_read]
  rw [serve_fill (a := a) (src := src) (pc := 231) 20 mem rfl (by decide)
    dest rfl count h.room, rejoin rv _ 19]
  let after := fill mem src (base+pos) n
  have intact := h.intact (after := after) (by
    intro p away
    exact if_neg (by omega))
  exact finish_count h.stack (args.host (valid.safe a after)) h.bounds intact.1 intact.2.1

end RegScript.RVEmitLiterals
