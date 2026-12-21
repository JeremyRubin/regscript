import RegScript.RV.Load.Parts
import RegScript.RV.Load.Jump

namespace RegScript.RVReadLiterals
open RV64 RestrictedC Zstd

set_option maxRecDepth 16384
set_option maxHeartbeats 1100000

/-- From format dispatch through return, including the cases that
fail before the first 16-bit jump can be read. -/
theorem drive_four_setup {r s : Registers} {initial m : RAM} {f src count : Nat}
    {input : ByteArray} (k : Nat)
    (area : FourArea r f src input) (live : Live r initial f src input s m)
    (small : count < 2^31) (stored : readLE m 4 (r 13+12) = count)
    (format : s 8 ≠ 0) (record : s 13 = r 13) (base : s 14 = src) (size : s 20 = input.size) :
    let width := zstdLiteralProgram.segment count
    Complete r (segmentMemory m (r 13) width) src
      ((execute rv code (k+214) 156 s).drive m) (readFour input count) := by
  intro width
  obtain ⟨j, t, budget, same, path⟩ := drive_jump (k+204) format record size stored small area.room
  have kept : Jump.Kept s t := by
    intro i hi
    unfold fixed at hi
    exact same i (by omega) (by omega)
  by_cases ok : 6 ≤ input.size ∧ 6 ≤ count
  · rw [if_pos ok] at path
    obtain ⟨step, length, segment⟩ := path
    have now := live.advance area kept (after := segmentMemory m (r 13) width)
      (fun p hp => segment_outside (by omega))
    exact drive_parts area now small ok.2 ok.1 length segment
      ((same 13 (by decide) (by decide)).trans record)
      ((same 14 (by decide) (by decide)).trans base)
      ((same 20 (by decide) (by decide)).trans size) (by omega) step
  rw [if_neg ok] at path
  rw [readFour_short ok, Complete]
  have start := live.advance area (show Jump.Kept s s from fun _ _ => rfl)
    (after := storeLE m 4 (r 13+80) 0) (fun _ _ => store_outside _ _ _ _ _ (by omega))
  exact start.reject area (Nat.le_refl 15) ⟨j, t, by omega, path, kept⟩

theorem drive_four_return {r s : Registers} {m : RAM} {f src n bytes count size log : Nat}
    {payload tail : ByteArray} (k : Nat) (layout : Layout r f src n)
    (room : StreamRoom r f src n) (prior : FrameLog r m f log)
    (live : 0 < log) (small : log < 2^31) (short : count < 2^31)
    (fits : bytes+size ≤ n) (limit : size ≤ 4000000) (len : payload.size = size)
    (sp : s 2 = f) (fmt : s 8 ≠ 0) (frame : s 10 = r 10) (record : s 13 = r 13)
    (base : s 14 = src+bytes) (extent : s 20 = size) (fixedRegs : ∀ i, fixed i → s i = r i)
    (data : CodedInput (payloadMemory r m f src n 3 bytes count size)
      (r 11) (r 13) (src+bytes) 3 count payload tail) :
    let after := payloadMemory r m f src n 3 bytes count size
    let width := zstdLiteralProgram.segment count
    Complete r (segmentMemory after (r 13) width) (src+bytes)
      ((execute rv code (k+216) 154 s).drive after) (readFour payload count) := by
  intro after width
  have endPtr := layout.endPtr
  have separate := room.source
  have area : FourArea r f (src+bytes) payload :=
    ⟨room.room, room.stack, by omega, by omega, by omega, layout.room, layout.stack,
      layout.ret, layout.fits⟩
  have start : Live r m f (src+bytes) payload (put s 10 log) after := by
    refine ⟨sp, ?_, layout.saved _ _ _ _ _, data.compressed⟩
    intro i hi
    exact (if_neg (by unfold fixed at hi; omega : i ≠ 10)).trans (fixedRegs i hi)
  have first := drive_prior (k+214) frame prior.room (prior.preserved src n 3 bytes count size)
    live small
  unfold after
  rw [first]
  exact drive_four_setup k area start short data.length fmt record base (extent.trans len.symm)

end RegScript.RVReadLiterals
